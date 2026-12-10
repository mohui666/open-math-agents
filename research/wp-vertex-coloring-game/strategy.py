"""Recreate the verified 274-node Lean strategy certificate from the graph in recompute.py."""
from pathlib import Path
from functools import cache
from recompute import CASES
D=Path(__file__).parent
edges=CASES[3][0]+CASES[3][1]+[(0,10),(2,10),(9,10)]
nb=[set() for _ in range(11)]
for u,v in edges:nb[u].add(v);nb[v].add(u)

def build(k,s0,first,expected):
    name='old' if expected else 'new'
    @cache
    def solve(s,alice):
        if -1 not in s:return True,1,None,[]
        moves=[]
        for i,a in enumerate(s):
            if a!=-1: continue
            cols=set(range(k))-{s[j] for j in nb[i]}
            if not cols:return False,1,i,[]
            moves += [(i,c) for c in sorted(cols)]
        children=[]
        for i,c in moves:
            t=s[:i]+(c,)+s[i+1:]
            val,size,_,_=solve(t,not alice)
            children.append((val,size,i,c,t))
        opts=[q for q in children if q[0]==alice]
        if opts:
            best=min(opts,key=lambda row:row[1])
            return alice,best[1]+1,None,[best[2:]]
        return not alice,1+sum(row[1] for row in children),None,[row[2:] for row in children]
    memo={};out=[]
    def emit(s,alice):
        key=(s,alice)
        if key in memo:return memo[key]
        value,size,blocked,moves=solve(s,alice)
        assert value==expected
        kids=[(i,c,emit(t,not alice)) for i,c,t in moves]
        l=len(memo);memo[key]=l
        uname=name+'Board'+str(l)
        thm=name+'Proof'+str(l)
        ss=','.join('none' if c<0 else 'some '+str(c) for c in s)
        out.append(f'private def {uname} : Fin 11 → Option (Fin {k}) := ![{ss}]')
        goal=('' if expected else '¬ ') + f'AliceWinsFrom exampleGraph {k} .'+('alice' if alice else 'bob')+' '+uname
        out.append(f'private theorem {thm} : {goal} := by')
        if -1 not in s:out.append('  exact .complete _ _ (by decide +kernel)')
        elif blocked is not None:
            out.append(f'  exact blocked_loss {blocked} (by decide +kernel) (by decide +kernel)')
        else:
            q=(' AliceWinsFrom.alice _ (by decide +kernel) ' if expected else ' badBob ')
            def connect(i,c,child,indent):
                childBoard=name+'Board'+str(child)
                childProof=name+'Proof'+str(child)
                out.append(indent+f'rw [show update {uname} ({i} : Fin 11) (some ({c} : Fin {k})) = {childBoard} from funext (by decide +kernel)]')
                out.append(indent+'exact '+childProof)
            if alice==expected:
                i,c,child=kids[0]
                out.append('  apply'+q+f'{i} {c} (by decide +kernel)')
                connect(i,c,child,'  ')
            else:
                if expected: out.append('  apply AliceWinsFrom.bob _ (by decide +kernel)')
                else:out.append(f'  apply badAlice {s.index(-1)} (by decide +kernel)')
                out.append('  intro v c legal')
                cases=' ∨ '.join([f'(v=({i} : Fin 11) ∧ c=({c} : Fin {k}))' for i,c,child in kids])
                out.append(f'  have classify : ∀ (v : Fin 11) (c : Fin {k}), LegalMove exampleGraph {uname} v c → {cases} := by decide +kernel')
                out.append('  rcases classify v c legal with '+' | '.join(['⟨rfl,rfl⟩']*len(kids)))
                for i,c,child in kids:
                    indent='  ' if len(kids)==1 else '    '
                    if len(kids)>1:out.append('  ·')
                    connect(i,c,child,indent)
        out.append('')
        return l
    root=emit(s0,first)
    return '\n'.join(out),name+'Board'+str(root),name+'Proof'+str(root),len(memo)
header='''import OMAStatements.S_wp_vertex_coloring_game
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace VertexColoringSearch

open OMA.S_wp_vertex_coloring_game Function

private def edgeMasks : Fin 11 → Nat :=
  ![1648,624,1568,704,579,583,443,72,64,1087,517]
private def linked (x y : Fin 11) : Prop := (edgeMasks x).testBit y.val = true
private instance : DecidableRel linked := fun x y => inferInstanceAs (Decidable ((edgeMasks x).testBit y.val = true))
private def exampleGraph : SimpleGraph (Fin 11) where
  Adj := linked
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
private instance : DecidableRel exampleGraph.Adj := inferInstanceAs (DecidableRel linked)

'''
head2='''
private instance decidableLegal {k : ℕ} (s : Fin 11 → Option (Fin k)) (v : Fin 11) (c : Fin k) :
    Decidable (LegalMove exampleGraph s v c) := by unfold LegalMove; infer_instance
private instance decidableReady {k : ℕ} (s : Fin 11 → Option (Fin k)) :
    Decidable (NoBlockedVertex exampleGraph s) := by unfold NoBlockedVertex; infer_instance
private theorem blocked_loss {k : ℕ} {s : Fin 11 → Option (Fin k)} {p : Player}
    (x : Fin 11) (hx : s x = none) (no : ∀ c, ¬ LegalMove exampleGraph s x c) :
    ¬ AliceWinsFrom exampleGraph k p s := by
  intro win
  cases win with
  | complete _ _ full => obtain ⟨c,h⟩ := full x; simp [hx] at h
  | alice _ ready _ _ _ _ => obtain ⟨c,h⟩ := ready x hx; exact no c h
  | bob _ ready _ => obtain ⟨c,h⟩ := ready x hx; exact no c h
private theorem badBob {k : ℕ} {s : Fin 11 → Option (Fin k)} (v : Fin 11) (c : Fin k)
    (leg : LegalMove exampleGraph s v c)
    (bad : ¬ AliceWinsFrom exampleGraph k .alice (update s v (some c))) :
    ¬ AliceWinsFrom exampleGraph k .bob s := by
  intro win
  cases win with
  | complete _ _ full => obtain ⟨cc,h⟩ := full v; simp [leg.1] at h
  | bob _ _ all => exact bad (all v c leg)
private theorem badAlice {k : ℕ} {s : Fin 11 → Option (Fin k)} (x : Fin 11) (hx : s x = none)
    (bad : ∀ v c, LegalMove exampleGraph s v c →
      ¬ AliceWinsFrom exampleGraph k .bob (update s v (some c))) :
    ¬ AliceWinsFrom exampleGraph k .alice s := by
  intro win
  cases win with
  | complete _ _ full => obtain ⟨c,h⟩ := full x; simp [hx] at h
  | alice _ _ v c h win => exact bad v c h win

'''
s0=(-1,)*7+(0,1,2,-1)
out,os,op,oc=build(3,s0,False,True)
fresh=s0[:6]+(3,)+s0[7:]
ou2,ns,np,nc=build(4,fresh,True,False)
print('certified strategy DAG',oc,nc)
tail='''private theorem notMultipartite : ¬ ∃ part : Fin 11 → Fin 11,
    ∀ x y, exampleGraph.Adj x y ↔ part x ≠ part y := by
  rintro ⟨part,h⟩
  have h02 : part 0 = part 2 := by
    by_contra hb
    exact (by decide : ¬exampleGraph.Adj 0 2) ((h 0 2).mpr hb)
  have h24 : part 2 = part 4 := by
    by_contra hb
    exact (by decide : ¬exampleGraph.Adj 2 4) ((h 2 4).mpr hb)
  exact (h 0 4).mp (by decide) (h02.trans h24)

private theorem lastColor : (3 : Fin 4) ∉ Set.range colorsUp := by
  rintro ⟨c,hc⟩
  have he : c.val = 3 := congrArg Fin.val hc
  omega

theorem eight_blank_witness : ∃ (G : SimpleGraph (Fin 11)) (s : Fin 11 → Option (Fin 3))
    (e : Fin 3 ↪ Fin 4) (v : Fin 11) (d : Fin 4),
    (¬ ∃ part : Fin 11 → Fin 11, ∀ x y, G.Adj x y ↔ part x ≠ part y) ∧
    (∀ x y c, G.Adj x y → s x = some c → s y ≠ some c) ∧
    (∀ c, ∃ w, s w = some c) ∧ s v = none ∧ d ∉ Set.range e ∧
    (Finset.univ.filter fun w => s w = none).card = 8 ∧
    AliceWinsFrom G 3 .bob s ∧ ¬ AliceWinsFrom G 4 .alice (update (Option.map e ∘ s) v (some d)) :=
  ⟨exampleGraph, OLDSTATE, colorsUp, 6, 3, notMultipartite, by decide +kernel,
    by decide +kernel, by decide, lastColor, by decide +kernel, OLDPROOF, newLoss⟩

end VertexColoringSearch

#print axioms VertexColoringSearch.eight_blank_witness


'''.replace('OLDSTATE',os).replace('OLDPROOF',op)
pre=f'''private def colorsUp : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
private theorem newLoss : ¬ AliceWinsFrom exampleGraph 4 .alice (update (Option.map colorsUp ∘ {os}) 6 (some 3)) := by
  rw [show update (Option.map colorsUp ∘ {os}) 6 (some 3) = {ns} from funext (by decide +kernel)]
  exact {np}

'''
file=header+head2+out+ou2+pre+tail
(D/'EightBlankStrategy.lean').write_text(file)
