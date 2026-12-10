import OMAStatements.S_wp_vertex_coloring_game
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

private def oldBoard0 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,some 1,some 1,some 1,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof0 : AliceWinsFrom exampleGraph 3 .bob oldBoard0 := by
  exact .complete _ _ (by decide +kernel)

private def oldBoard1 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,some 1,some 1,some 1,some 2,some 0,some 1,some 2,none]
private theorem oldProof1 : AliceWinsFrom exampleGraph 3 .alice oldBoard1 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 10 1 (by decide +kernel)
  rw [show update oldBoard1 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard0 from funext (by decide +kernel)]
  exact oldProof0

private def oldBoard2 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,some 1,some 1,some 1,none,some 0,some 1,some 2,some 1]
private theorem oldProof2 : AliceWinsFrom exampleGraph 3 .alice oldBoard2 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 6 2 (by decide +kernel)
  rw [show update oldBoard2 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard0 from funext (by decide +kernel)]
  exact oldProof0

private def oldBoard3 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,some 1,some 1,some 1,none,some 0,some 1,some 2,none]
private theorem oldProof3 : AliceWinsFrom exampleGraph 3 .bob oldBoard3 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard3 v c → (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard3 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard1 from funext (by decide +kernel)]
    exact oldProof1
  ·
    rw [show update oldBoard3 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard2 from funext (by decide +kernel)]
    exact oldProof2

private def oldBoard4 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,some 1,none,some 1,none,some 0,some 1,some 2,none]
private theorem oldProof4 : AliceWinsFrom exampleGraph 3 .alice oldBoard4 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 4 1 (by decide +kernel)
  rw [show update oldBoard4 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard3 from funext (by decide +kernel)]
  exact oldProof3

private def oldBoard5 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,none,some 1,some 1,none,some 0,some 1,some 2,none]
private theorem oldProof5 : AliceWinsFrom exampleGraph 3 .alice oldBoard5 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 3 1 (by decide +kernel)
  rw [show update oldBoard5 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard3 from funext (by decide +kernel)]
  exact oldProof3

private def oldBoard6 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,some 1,none,some 1,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof6 : AliceWinsFrom exampleGraph 3 .alice oldBoard6 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 4 1 (by decide +kernel)
  rw [show update oldBoard6 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard0 from funext (by decide +kernel)]
  exact oldProof0

private def oldBoard7 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,some 1,none,some 1,some 2,some 0,some 1,some 2,none]
private theorem oldProof7 : AliceWinsFrom exampleGraph 3 .bob oldBoard7 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard7 v c → (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard7 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard1 from funext (by decide +kernel)]
    exact oldProof1
  ·
    rw [show update oldBoard7 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard6 from funext (by decide +kernel)]
    exact oldProof6

private def oldBoard8 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,none,none,some 1,some 2,some 0,some 1,some 2,none]
private theorem oldProof8 : AliceWinsFrom exampleGraph 3 .alice oldBoard8 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 3 1 (by decide +kernel)
  rw [show update oldBoard8 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard7 from funext (by decide +kernel)]
  exact oldProof7

private def oldBoard9 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,some 1,none,some 1,none,some 0,some 1,some 2,some 1]
private theorem oldProof9 : AliceWinsFrom exampleGraph 3 .bob oldBoard9 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard9 v c → (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard9 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard2 from funext (by decide +kernel)]
    exact oldProof2
  ·
    rw [show update oldBoard9 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard6 from funext (by decide +kernel)]
    exact oldProof6

private def oldBoard10 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,none,none,some 1,none,some 0,some 1,some 2,some 1]
private theorem oldProof10 : AliceWinsFrom exampleGraph 3 .alice oldBoard10 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 3 1 (by decide +kernel)
  rw [show update oldBoard10 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard9 from funext (by decide +kernel)]
  exact oldProof9

private def oldBoard11 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,none,none,some 1,none,some 0,some 1,some 2,none]
private theorem oldProof11 : AliceWinsFrom exampleGraph 3 .bob oldBoard11 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard11 v c → (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard11 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard4 from funext (by decide +kernel)]
    exact oldProof4
  ·
    rw [show update oldBoard11 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard5 from funext (by decide +kernel)]
    exact oldProof5
  ·
    rw [show update oldBoard11 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard8 from funext (by decide +kernel)]
    exact oldProof8
  ·
    rw [show update oldBoard11 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard10 from funext (by decide +kernel)]
    exact oldProof10

private def oldBoard12 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,none,none,some 1,none,some 0,some 1,some 2,none]
private theorem oldProof12 : AliceWinsFrom exampleGraph 3 .alice oldBoard12 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 0 (by decide +kernel)
  rw [show update oldBoard12 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard11 from funext (by decide +kernel)]
  exact oldProof11

private def oldBoard13 : Fin 11 → Option (Fin 3) := ![some 0,none,some 0,none,none,some 1,none,some 0,some 1,some 2,none]
private theorem oldProof13 : AliceWinsFrom exampleGraph 3 .alice oldBoard13 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard13 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard11 from funext (by decide +kernel)]
  exact oldProof11

private def oldBoard14 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,some 1,some 1,some 1,none,some 0,some 1,some 2,none]
private theorem oldProof14 : AliceWinsFrom exampleGraph 3 .alice oldBoard14 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 0 (by decide +kernel)
  rw [show update oldBoard14 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard3 from funext (by decide +kernel)]
  exact oldProof3

private def oldBoard15 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,some 1,none,some 1,some 2,some 0,some 1,some 2,none]
private theorem oldProof15 : AliceWinsFrom exampleGraph 3 .alice oldBoard15 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 0 (by decide +kernel)
  rw [show update oldBoard15 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard7 from funext (by decide +kernel)]
  exact oldProof7

private def oldBoard16 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,some 1,none,some 1,none,some 0,some 1,some 2,some 1]
private theorem oldProof16 : AliceWinsFrom exampleGraph 3 .alice oldBoard16 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 0 (by decide +kernel)
  rw [show update oldBoard16 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard9 from funext (by decide +kernel)]
  exact oldProof9

private def oldBoard17 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,some 1,none,some 1,none,some 0,some 1,some 2,none]
private theorem oldProof17 : AliceWinsFrom exampleGraph 3 .bob oldBoard17 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard17 v c → (v=(2 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard17 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard4 from funext (by decide +kernel)]
    exact oldProof4
  ·
    rw [show update oldBoard17 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard14 from funext (by decide +kernel)]
    exact oldProof14
  ·
    rw [show update oldBoard17 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard15 from funext (by decide +kernel)]
    exact oldProof15
  ·
    rw [show update oldBoard17 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard16 from funext (by decide +kernel)]
    exact oldProof16

private def oldBoard18 : Fin 11 → Option (Fin 3) := ![some 0,none,none,some 1,none,some 1,none,some 0,some 1,some 2,none]
private theorem oldProof18 : AliceWinsFrom exampleGraph 3 .alice oldBoard18 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard18 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard17 from funext (by decide +kernel)]
  exact oldProof17

private def oldBoard19 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,none,some 1,some 1,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof19 : AliceWinsFrom exampleGraph 3 .alice oldBoard19 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 3 1 (by decide +kernel)
  rw [show update oldBoard19 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard0 from funext (by decide +kernel)]
  exact oldProof0

private def oldBoard20 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,none,some 1,some 1,some 2,some 0,some 1,some 2,none]
private theorem oldProof20 : AliceWinsFrom exampleGraph 3 .bob oldBoard20 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard20 v c → (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard20 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard1 from funext (by decide +kernel)]
    exact oldProof1
  ·
    rw [show update oldBoard20 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard19 from funext (by decide +kernel)]
    exact oldProof19

private def oldBoard21 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,none,some 1,some 1,some 2,some 0,some 1,some 2,none]
private theorem oldProof21 : AliceWinsFrom exampleGraph 3 .alice oldBoard21 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 0 (by decide +kernel)
  rw [show update oldBoard21 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard20 from funext (by decide +kernel)]
  exact oldProof20

private def oldBoard22 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,none,some 1,some 1,none,some 0,some 1,some 2,some 1]
private theorem oldProof22 : AliceWinsFrom exampleGraph 3 .bob oldBoard22 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard22 v c → (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard22 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard2 from funext (by decide +kernel)]
    exact oldProof2
  ·
    rw [show update oldBoard22 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard19 from funext (by decide +kernel)]
    exact oldProof19

private def oldBoard23 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,none,some 1,some 1,none,some 0,some 1,some 2,some 1]
private theorem oldProof23 : AliceWinsFrom exampleGraph 3 .alice oldBoard23 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 0 (by decide +kernel)
  rw [show update oldBoard23 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard22 from funext (by decide +kernel)]
  exact oldProof22

private def oldBoard24 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,none,some 1,some 1,none,some 0,some 1,some 2,none]
private theorem oldProof24 : AliceWinsFrom exampleGraph 3 .bob oldBoard24 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard24 v c → (v=(2 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard24 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard5 from funext (by decide +kernel)]
    exact oldProof5
  ·
    rw [show update oldBoard24 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard14 from funext (by decide +kernel)]
    exact oldProof14
  ·
    rw [show update oldBoard24 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard21 from funext (by decide +kernel)]
    exact oldProof21
  ·
    rw [show update oldBoard24 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard23 from funext (by decide +kernel)]
    exact oldProof23

private def oldBoard25 : Fin 11 → Option (Fin 3) := ![some 0,none,none,none,some 1,some 1,none,some 0,some 1,some 2,none]
private theorem oldProof25 : AliceWinsFrom exampleGraph 3 .alice oldBoard25 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard25 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard24 from funext (by decide +kernel)]
  exact oldProof24

private def oldBoard26 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,none,none,some 1,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof26 : AliceWinsFrom exampleGraph 3 .bob oldBoard26 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard26 v c → (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard26 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard6 from funext (by decide +kernel)]
    exact oldProof6
  ·
    rw [show update oldBoard26 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard19 from funext (by decide +kernel)]
    exact oldProof19

private def oldBoard27 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,none,none,some 1,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof27 : AliceWinsFrom exampleGraph 3 .alice oldBoard27 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 0 (by decide +kernel)
  rw [show update oldBoard27 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard26 from funext (by decide +kernel)]
  exact oldProof26

private def oldBoard28 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,none,none,some 1,some 2,some 0,some 1,some 2,none]
private theorem oldProof28 : AliceWinsFrom exampleGraph 3 .bob oldBoard28 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard28 v c → (v=(2 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard28 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard8 from funext (by decide +kernel)]
    exact oldProof8
  ·
    rw [show update oldBoard28 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard15 from funext (by decide +kernel)]
    exact oldProof15
  ·
    rw [show update oldBoard28 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard21 from funext (by decide +kernel)]
    exact oldProof21
  ·
    rw [show update oldBoard28 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard27 from funext (by decide +kernel)]
    exact oldProof27

private def oldBoard29 : Fin 11 → Option (Fin 3) := ![some 0,none,none,none,none,some 1,some 2,some 0,some 1,some 2,none]
private theorem oldProof29 : AliceWinsFrom exampleGraph 3 .alice oldBoard29 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard29 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard28 from funext (by decide +kernel)]
  exact oldProof28

private def oldBoard30 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,none,none,some 1,none,some 0,some 1,some 2,some 1]
private theorem oldProof30 : AliceWinsFrom exampleGraph 3 .bob oldBoard30 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard30 v c → (v=(2 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard30 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard10 from funext (by decide +kernel)]
    exact oldProof10
  ·
    rw [show update oldBoard30 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard16 from funext (by decide +kernel)]
    exact oldProof16
  ·
    rw [show update oldBoard30 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard23 from funext (by decide +kernel)]
    exact oldProof23
  ·
    rw [show update oldBoard30 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard27 from funext (by decide +kernel)]
    exact oldProof27

private def oldBoard31 : Fin 11 → Option (Fin 3) := ![some 0,none,none,none,none,some 1,none,some 0,some 1,some 2,some 1]
private theorem oldProof31 : AliceWinsFrom exampleGraph 3 .alice oldBoard31 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard31 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard30 from funext (by decide +kernel)]
  exact oldProof30

private def oldBoard32 : Fin 11 → Option (Fin 3) := ![some 0,none,none,none,none,some 1,none,some 0,some 1,some 2,none]
private theorem oldProof32 : AliceWinsFrom exampleGraph 3 .bob oldBoard32 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard32 v c → (v=(1 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(2 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard32 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard12 from funext (by decide +kernel)]
    exact oldProof12
  ·
    rw [show update oldBoard32 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard13 from funext (by decide +kernel)]
    exact oldProof13
  ·
    rw [show update oldBoard32 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard18 from funext (by decide +kernel)]
    exact oldProof18
  ·
    rw [show update oldBoard32 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard25 from funext (by decide +kernel)]
    exact oldProof25
  ·
    rw [show update oldBoard32 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard29 from funext (by decide +kernel)]
    exact oldProof29
  ·
    rw [show update oldBoard32 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard31 from funext (by decide +kernel)]
    exact oldProof31

private def oldBoard33 : Fin 11 → Option (Fin 3) := ![some 0,none,none,none,none,none,none,some 0,some 1,some 2,none]
private theorem oldProof33 : AliceWinsFrom exampleGraph 3 .alice oldBoard33 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 5 1 (by decide +kernel)
  rw [show update oldBoard33 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard32 from funext (by decide +kernel)]
  exact oldProof32

private def oldBoard34 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,some 1,some 0,some 0,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof34 : AliceWinsFrom exampleGraph 3 .bob oldBoard34 := by
  exact .complete _ _ (by decide +kernel)

private def oldBoard35 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,some 1,some 0,some 0,some 2,some 0,some 1,some 2,none]
private theorem oldProof35 : AliceWinsFrom exampleGraph 3 .alice oldBoard35 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 10 0 (by decide +kernel)
  rw [show update oldBoard35 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard34 from funext (by decide +kernel)]
  exact oldProof34

private def oldBoard36 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,some 1,some 0,some 0,none,some 0,some 1,some 2,some 0]
private theorem oldProof36 : AliceWinsFrom exampleGraph 3 .alice oldBoard36 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 6 2 (by decide +kernel)
  rw [show update oldBoard36 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard34 from funext (by decide +kernel)]
  exact oldProof34

private def oldBoard37 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,some 1,some 0,some 0,none,some 0,some 1,some 2,none]
private theorem oldProof37 : AliceWinsFrom exampleGraph 3 .bob oldBoard37 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard37 v c → (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard37 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard35 from funext (by decide +kernel)]
    exact oldProof35
  ·
    rw [show update oldBoard37 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard36 from funext (by decide +kernel)]
    exact oldProof36

private def oldBoard38 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,some 1,none,some 0,none,some 0,some 1,some 2,none]
private theorem oldProof38 : AliceWinsFrom exampleGraph 3 .alice oldBoard38 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 4 0 (by decide +kernel)
  rw [show update oldBoard38 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard37 from funext (by decide +kernel)]
  exact oldProof37

private def oldBoard39 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,none,some 0,some 0,none,some 0,some 1,some 2,none]
private theorem oldProof39 : AliceWinsFrom exampleGraph 3 .alice oldBoard39 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 3 1 (by decide +kernel)
  rw [show update oldBoard39 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard37 from funext (by decide +kernel)]
  exact oldProof37

private def oldBoard40 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,some 1,none,some 0,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof40 : AliceWinsFrom exampleGraph 3 .alice oldBoard40 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 4 0 (by decide +kernel)
  rw [show update oldBoard40 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard34 from funext (by decide +kernel)]
  exact oldProof34

private def oldBoard41 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,some 1,none,some 0,some 2,some 0,some 1,some 2,none]
private theorem oldProof41 : AliceWinsFrom exampleGraph 3 .bob oldBoard41 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard41 v c → (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard41 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard35 from funext (by decide +kernel)]
    exact oldProof35
  ·
    rw [show update oldBoard41 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard40 from funext (by decide +kernel)]
    exact oldProof40

private def oldBoard42 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,none,none,some 0,some 2,some 0,some 1,some 2,none]
private theorem oldProof42 : AliceWinsFrom exampleGraph 3 .alice oldBoard42 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 3 1 (by decide +kernel)
  rw [show update oldBoard42 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard41 from funext (by decide +kernel)]
  exact oldProof41

private def oldBoard43 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,some 1,none,some 0,none,some 0,some 1,some 2,some 0]
private theorem oldProof43 : AliceWinsFrom exampleGraph 3 .bob oldBoard43 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard43 v c → (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard43 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard36 from funext (by decide +kernel)]
    exact oldProof36
  ·
    rw [show update oldBoard43 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard40 from funext (by decide +kernel)]
    exact oldProof40

private def oldBoard44 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,none,none,some 0,none,some 0,some 1,some 2,some 0]
private theorem oldProof44 : AliceWinsFrom exampleGraph 3 .alice oldBoard44 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 3 1 (by decide +kernel)
  rw [show update oldBoard44 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard43 from funext (by decide +kernel)]
  exact oldProof43

private def oldBoard45 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,none,none,some 0,none,some 0,some 1,some 2,none]
private theorem oldProof45 : AliceWinsFrom exampleGraph 3 .bob oldBoard45 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard45 v c → (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard45 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard38 from funext (by decide +kernel)]
    exact oldProof38
  ·
    rw [show update oldBoard45 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard39 from funext (by decide +kernel)]
    exact oldProof39
  ·
    rw [show update oldBoard45 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard42 from funext (by decide +kernel)]
    exact oldProof42
  ·
    rw [show update oldBoard45 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard44 from funext (by decide +kernel)]
    exact oldProof44

private def oldBoard46 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,none,none,some 0,none,some 0,some 1,some 2,none]
private theorem oldProof46 : AliceWinsFrom exampleGraph 3 .alice oldBoard46 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 1 (by decide +kernel)
  rw [show update oldBoard46 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard45 from funext (by decide +kernel)]
  exact oldProof45

private def oldBoard47 : Fin 11 → Option (Fin 3) := ![some 1,none,some 1,none,none,some 0,none,some 0,some 1,some 2,none]
private theorem oldProof47 : AliceWinsFrom exampleGraph 3 .alice oldBoard47 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard47 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard45 from funext (by decide +kernel)]
  exact oldProof45

private def oldBoard48 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,some 1,some 0,some 0,none,some 0,some 1,some 2,none]
private theorem oldProof48 : AliceWinsFrom exampleGraph 3 .alice oldBoard48 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 1 (by decide +kernel)
  rw [show update oldBoard48 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard37 from funext (by decide +kernel)]
  exact oldProof37

private def oldBoard49 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,some 1,none,some 0,some 2,some 0,some 1,some 2,none]
private theorem oldProof49 : AliceWinsFrom exampleGraph 3 .alice oldBoard49 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 1 (by decide +kernel)
  rw [show update oldBoard49 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard41 from funext (by decide +kernel)]
  exact oldProof41

private def oldBoard50 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,some 1,none,some 0,none,some 0,some 1,some 2,some 0]
private theorem oldProof50 : AliceWinsFrom exampleGraph 3 .alice oldBoard50 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 1 (by decide +kernel)
  rw [show update oldBoard50 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard43 from funext (by decide +kernel)]
  exact oldProof43

private def oldBoard51 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,some 1,none,some 0,none,some 0,some 1,some 2,none]
private theorem oldProof51 : AliceWinsFrom exampleGraph 3 .bob oldBoard51 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard51 v c → (v=(2 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard51 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard38 from funext (by decide +kernel)]
    exact oldProof38
  ·
    rw [show update oldBoard51 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard48 from funext (by decide +kernel)]
    exact oldProof48
  ·
    rw [show update oldBoard51 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard49 from funext (by decide +kernel)]
    exact oldProof49
  ·
    rw [show update oldBoard51 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard50 from funext (by decide +kernel)]
    exact oldProof50

private def oldBoard52 : Fin 11 → Option (Fin 3) := ![some 1,none,none,some 1,none,some 0,none,some 0,some 1,some 2,none]
private theorem oldProof52 : AliceWinsFrom exampleGraph 3 .alice oldBoard52 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard52 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard51 from funext (by decide +kernel)]
  exact oldProof51

private def oldBoard53 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,none,some 0,some 0,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof53 : AliceWinsFrom exampleGraph 3 .alice oldBoard53 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 3 1 (by decide +kernel)
  rw [show update oldBoard53 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard34 from funext (by decide +kernel)]
  exact oldProof34

private def oldBoard54 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,none,some 0,some 0,some 2,some 0,some 1,some 2,none]
private theorem oldProof54 : AliceWinsFrom exampleGraph 3 .bob oldBoard54 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard54 v c → (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard54 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard35 from funext (by decide +kernel)]
    exact oldProof35
  ·
    rw [show update oldBoard54 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard53 from funext (by decide +kernel)]
    exact oldProof53

private def oldBoard55 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,none,some 0,some 0,some 2,some 0,some 1,some 2,none]
private theorem oldProof55 : AliceWinsFrom exampleGraph 3 .alice oldBoard55 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 1 (by decide +kernel)
  rw [show update oldBoard55 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard54 from funext (by decide +kernel)]
  exact oldProof54

private def oldBoard56 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,none,some 0,some 0,none,some 0,some 1,some 2,some 0]
private theorem oldProof56 : AliceWinsFrom exampleGraph 3 .bob oldBoard56 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard56 v c → (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard56 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard36 from funext (by decide +kernel)]
    exact oldProof36
  ·
    rw [show update oldBoard56 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard53 from funext (by decide +kernel)]
    exact oldProof53

private def oldBoard57 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,none,some 0,some 0,none,some 0,some 1,some 2,some 0]
private theorem oldProof57 : AliceWinsFrom exampleGraph 3 .alice oldBoard57 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 1 (by decide +kernel)
  rw [show update oldBoard57 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard56 from funext (by decide +kernel)]
  exact oldProof56

private def oldBoard58 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,none,some 0,some 0,none,some 0,some 1,some 2,none]
private theorem oldProof58 : AliceWinsFrom exampleGraph 3 .bob oldBoard58 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard58 v c → (v=(2 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard58 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard39 from funext (by decide +kernel)]
    exact oldProof39
  ·
    rw [show update oldBoard58 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard48 from funext (by decide +kernel)]
    exact oldProof48
  ·
    rw [show update oldBoard58 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard55 from funext (by decide +kernel)]
    exact oldProof55
  ·
    rw [show update oldBoard58 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard57 from funext (by decide +kernel)]
    exact oldProof57

private def oldBoard59 : Fin 11 → Option (Fin 3) := ![some 1,none,none,none,some 0,some 0,none,some 0,some 1,some 2,none]
private theorem oldProof59 : AliceWinsFrom exampleGraph 3 .alice oldBoard59 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard59 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard58 from funext (by decide +kernel)]
  exact oldProof58

private def oldBoard60 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,none,none,some 0,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof60 : AliceWinsFrom exampleGraph 3 .bob oldBoard60 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard60 v c → (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard60 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard40 from funext (by decide +kernel)]
    exact oldProof40
  ·
    rw [show update oldBoard60 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard53 from funext (by decide +kernel)]
    exact oldProof53

private def oldBoard61 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,none,none,some 0,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof61 : AliceWinsFrom exampleGraph 3 .alice oldBoard61 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 1 (by decide +kernel)
  rw [show update oldBoard61 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard60 from funext (by decide +kernel)]
  exact oldProof60

private def oldBoard62 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,none,none,some 0,some 2,some 0,some 1,some 2,none]
private theorem oldProof62 : AliceWinsFrom exampleGraph 3 .bob oldBoard62 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard62 v c → (v=(2 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard62 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard42 from funext (by decide +kernel)]
    exact oldProof42
  ·
    rw [show update oldBoard62 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard49 from funext (by decide +kernel)]
    exact oldProof49
  ·
    rw [show update oldBoard62 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard55 from funext (by decide +kernel)]
    exact oldProof55
  ·
    rw [show update oldBoard62 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard61 from funext (by decide +kernel)]
    exact oldProof61

private def oldBoard63 : Fin 11 → Option (Fin 3) := ![some 1,none,none,none,none,some 0,some 2,some 0,some 1,some 2,none]
private theorem oldProof63 : AliceWinsFrom exampleGraph 3 .alice oldBoard63 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard63 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard62 from funext (by decide +kernel)]
  exact oldProof62

private def oldBoard64 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,none,none,some 0,none,some 0,some 1,some 2,some 0]
private theorem oldProof64 : AliceWinsFrom exampleGraph 3 .bob oldBoard64 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard64 v c → (v=(2 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard64 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard44 from funext (by decide +kernel)]
    exact oldProof44
  ·
    rw [show update oldBoard64 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard50 from funext (by decide +kernel)]
    exact oldProof50
  ·
    rw [show update oldBoard64 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard57 from funext (by decide +kernel)]
    exact oldProof57
  ·
    rw [show update oldBoard64 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard61 from funext (by decide +kernel)]
    exact oldProof61

private def oldBoard65 : Fin 11 → Option (Fin 3) := ![some 1,none,none,none,none,some 0,none,some 0,some 1,some 2,some 0]
private theorem oldProof65 : AliceWinsFrom exampleGraph 3 .alice oldBoard65 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard65 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard64 from funext (by decide +kernel)]
  exact oldProof64

private def oldBoard66 : Fin 11 → Option (Fin 3) := ![some 1,none,none,none,none,some 0,none,some 0,some 1,some 2,none]
private theorem oldProof66 : AliceWinsFrom exampleGraph 3 .bob oldBoard66 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard66 v c → (v=(1 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(2 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard66 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard46 from funext (by decide +kernel)]
    exact oldProof46
  ·
    rw [show update oldBoard66 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard47 from funext (by decide +kernel)]
    exact oldProof47
  ·
    rw [show update oldBoard66 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard52 from funext (by decide +kernel)]
    exact oldProof52
  ·
    rw [show update oldBoard66 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard59 from funext (by decide +kernel)]
    exact oldProof59
  ·
    rw [show update oldBoard66 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard63 from funext (by decide +kernel)]
    exact oldProof63
  ·
    rw [show update oldBoard66 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard65 from funext (by decide +kernel)]
    exact oldProof65

private def oldBoard67 : Fin 11 → Option (Fin 3) := ![some 1,none,none,none,none,none,none,some 0,some 1,some 2,none]
private theorem oldProof67 : AliceWinsFrom exampleGraph 3 .alice oldBoard67 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 5 0 (by decide +kernel)
  rw [show update oldBoard67 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard66 from funext (by decide +kernel)]
  exact oldProof66

private def oldBoard68 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,some 1,some 1,none,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof68 : AliceWinsFrom exampleGraph 3 .alice oldBoard68 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 5 1 (by decide +kernel)
  rw [show update oldBoard68 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard0 from funext (by decide +kernel)]
  exact oldProof0

private def oldBoard69 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,some 1,some 1,none,none,some 0,some 1,some 2,some 1]
private theorem oldProof69 : AliceWinsFrom exampleGraph 3 .bob oldBoard69 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard69 v c → (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard69 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard2 from funext (by decide +kernel)]
    exact oldProof2
  ·
    rw [show update oldBoard69 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard68 from funext (by decide +kernel)]
    exact oldProof68

private def oldBoard70 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,some 1,none,none,none,some 0,some 1,some 2,some 1]
private theorem oldProof70 : AliceWinsFrom exampleGraph 3 .alice oldBoard70 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 4 1 (by decide +kernel)
  rw [show update oldBoard70 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard69 from funext (by decide +kernel)]
  exact oldProof69

private def oldBoard71 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,none,some 1,none,none,some 0,some 1,some 2,some 1]
private theorem oldProof71 : AliceWinsFrom exampleGraph 3 .alice oldBoard71 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 3 1 (by decide +kernel)
  rw [show update oldBoard71 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard69 from funext (by decide +kernel)]
  exact oldProof69

private def oldBoard72 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,some 1,none,none,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof72 : AliceWinsFrom exampleGraph 3 .bob oldBoard72 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard72 v c → (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard72 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard68 from funext (by decide +kernel)]
    exact oldProof68
  ·
    rw [show update oldBoard72 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard6 from funext (by decide +kernel)]
    exact oldProof6

private def oldBoard73 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,none,none,none,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof73 : AliceWinsFrom exampleGraph 3 .alice oldBoard73 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 3 1 (by decide +kernel)
  rw [show update oldBoard73 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard72 from funext (by decide +kernel)]
  exact oldProof72

private def oldBoard74 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,none,none,none,none,some 0,some 1,some 2,some 1]
private theorem oldProof74 : AliceWinsFrom exampleGraph 3 .bob oldBoard74 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard74 v c → (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard74 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard70 from funext (by decide +kernel)]
    exact oldProof70
  ·
    rw [show update oldBoard74 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard71 from funext (by decide +kernel)]
    exact oldProof71
  ·
    rw [show update oldBoard74 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard10 from funext (by decide +kernel)]
    exact oldProof10
  ·
    rw [show update oldBoard74 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard73 from funext (by decide +kernel)]
    exact oldProof73

private def oldBoard75 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,none,none,none,none,some 0,some 1,some 2,some 1]
private theorem oldProof75 : AliceWinsFrom exampleGraph 3 .alice oldBoard75 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 0 (by decide +kernel)
  rw [show update oldBoard75 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard74 from funext (by decide +kernel)]
  exact oldProof74

private def oldBoard76 : Fin 11 → Option (Fin 3) := ![none,some 0,some 0,none,none,none,none,some 0,some 1,some 2,some 1]
private theorem oldProof76 : AliceWinsFrom exampleGraph 3 .alice oldBoard76 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard76 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard74 from funext (by decide +kernel)]
  exact oldProof74

private def oldBoard77 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,some 1,some 1,none,none,some 0,some 1,some 2,some 1]
private theorem oldProof77 : AliceWinsFrom exampleGraph 3 .alice oldBoard77 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 0 (by decide +kernel)
  rw [show update oldBoard77 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard69 from funext (by decide +kernel)]
  exact oldProof69

private def oldBoard78 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,some 1,none,none,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof78 : AliceWinsFrom exampleGraph 3 .alice oldBoard78 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 0 (by decide +kernel)
  rw [show update oldBoard78 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard72 from funext (by decide +kernel)]
  exact oldProof72

private def oldBoard79 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,some 1,none,none,none,some 0,some 1,some 2,some 1]
private theorem oldProof79 : AliceWinsFrom exampleGraph 3 .bob oldBoard79 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard79 v c → (v=(2 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard79 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard70 from funext (by decide +kernel)]
    exact oldProof70
  ·
    rw [show update oldBoard79 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard77 from funext (by decide +kernel)]
    exact oldProof77
  ·
    rw [show update oldBoard79 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard16 from funext (by decide +kernel)]
    exact oldProof16
  ·
    rw [show update oldBoard79 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard78 from funext (by decide +kernel)]
    exact oldProof78

private def oldBoard80 : Fin 11 → Option (Fin 3) := ![none,some 0,none,some 1,none,none,none,some 0,some 1,some 2,some 1]
private theorem oldProof80 : AliceWinsFrom exampleGraph 3 .alice oldBoard80 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard80 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard79 from funext (by decide +kernel)]
  exact oldProof79

private def oldBoard81 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,none,some 1,none,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof81 : AliceWinsFrom exampleGraph 3 .bob oldBoard81 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard81 v c → (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard81 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard68 from funext (by decide +kernel)]
    exact oldProof68
  ·
    rw [show update oldBoard81 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard19 from funext (by decide +kernel)]
    exact oldProof19

private def oldBoard82 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,none,some 1,none,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof82 : AliceWinsFrom exampleGraph 3 .alice oldBoard82 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 0 (by decide +kernel)
  rw [show update oldBoard82 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard81 from funext (by decide +kernel)]
  exact oldProof81

private def oldBoard83 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,none,some 1,none,none,some 0,some 1,some 2,some 1]
private theorem oldProof83 : AliceWinsFrom exampleGraph 3 .bob oldBoard83 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard83 v c → (v=(2 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard83 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard71 from funext (by decide +kernel)]
    exact oldProof71
  ·
    rw [show update oldBoard83 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard77 from funext (by decide +kernel)]
    exact oldProof77
  ·
    rw [show update oldBoard83 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard23 from funext (by decide +kernel)]
    exact oldProof23
  ·
    rw [show update oldBoard83 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard82 from funext (by decide +kernel)]
    exact oldProof82

private def oldBoard84 : Fin 11 → Option (Fin 3) := ![none,some 0,none,none,some 1,none,none,some 0,some 1,some 2,some 1]
private theorem oldProof84 : AliceWinsFrom exampleGraph 3 .alice oldBoard84 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard84 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard83 from funext (by decide +kernel)]
  exact oldProof83

private def oldBoard85 : Fin 11 → Option (Fin 3) := ![none,some 0,none,none,none,some 1,none,some 0,some 1,some 2,some 1]
private theorem oldProof85 : AliceWinsFrom exampleGraph 3 .alice oldBoard85 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard85 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard30 from funext (by decide +kernel)]
  exact oldProof30

private def oldBoard86 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,none,none,none,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof86 : AliceWinsFrom exampleGraph 3 .bob oldBoard86 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard86 v c → (v=(2 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard86 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard73 from funext (by decide +kernel)]
    exact oldProof73
  ·
    rw [show update oldBoard86 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard78 from funext (by decide +kernel)]
    exact oldProof78
  ·
    rw [show update oldBoard86 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard82 from funext (by decide +kernel)]
    exact oldProof82
  ·
    rw [show update oldBoard86 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard27 from funext (by decide +kernel)]
    exact oldProof27

private def oldBoard87 : Fin 11 → Option (Fin 3) := ![none,some 0,none,none,none,none,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof87 : AliceWinsFrom exampleGraph 3 .alice oldBoard87 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard87 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard86 from funext (by decide +kernel)]
  exact oldProof86

private def oldBoard88 : Fin 11 → Option (Fin 3) := ![none,some 0,none,none,none,none,none,some 0,some 1,some 2,some 1]
private theorem oldProof88 : AliceWinsFrom exampleGraph 3 .bob oldBoard88 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard88 v c → (v=(0 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(2 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard88 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard75 from funext (by decide +kernel)]
    exact oldProof75
  ·
    rw [show update oldBoard88 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard76 from funext (by decide +kernel)]
    exact oldProof76
  ·
    rw [show update oldBoard88 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard80 from funext (by decide +kernel)]
    exact oldProof80
  ·
    rw [show update oldBoard88 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard84 from funext (by decide +kernel)]
    exact oldProof84
  ·
    rw [show update oldBoard88 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard85 from funext (by decide +kernel)]
    exact oldProof85
  ·
    rw [show update oldBoard88 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard87 from funext (by decide +kernel)]
    exact oldProof87

private def oldBoard89 : Fin 11 → Option (Fin 3) := ![none,some 0,none,none,none,none,none,some 0,some 1,some 2,none]
private theorem oldProof89 : AliceWinsFrom exampleGraph 3 .alice oldBoard89 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 10 1 (by decide +kernel)
  rw [show update oldBoard89 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard88 from funext (by decide +kernel)]
  exact oldProof88

private def oldBoard90 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,some 1,some 0,none,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof90 : AliceWinsFrom exampleGraph 3 .alice oldBoard90 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 5 0 (by decide +kernel)
  rw [show update oldBoard90 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard34 from funext (by decide +kernel)]
  exact oldProof34

private def oldBoard91 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,some 1,some 0,none,none,some 0,some 1,some 2,some 0]
private theorem oldProof91 : AliceWinsFrom exampleGraph 3 .bob oldBoard91 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard91 v c → (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard91 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard36 from funext (by decide +kernel)]
    exact oldProof36
  ·
    rw [show update oldBoard91 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard90 from funext (by decide +kernel)]
    exact oldProof90

private def oldBoard92 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,some 1,none,none,none,some 0,some 1,some 2,some 0]
private theorem oldProof92 : AliceWinsFrom exampleGraph 3 .alice oldBoard92 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 4 0 (by decide +kernel)
  rw [show update oldBoard92 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard91 from funext (by decide +kernel)]
  exact oldProof91

private def oldBoard93 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,none,some 0,none,none,some 0,some 1,some 2,some 0]
private theorem oldProof93 : AliceWinsFrom exampleGraph 3 .alice oldBoard93 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 3 1 (by decide +kernel)
  rw [show update oldBoard93 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard91 from funext (by decide +kernel)]
  exact oldProof91

private def oldBoard94 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,some 1,none,none,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof94 : AliceWinsFrom exampleGraph 3 .bob oldBoard94 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard94 v c → (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard94 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard90 from funext (by decide +kernel)]
    exact oldProof90
  ·
    rw [show update oldBoard94 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard40 from funext (by decide +kernel)]
    exact oldProof40

private def oldBoard95 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,none,none,none,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof95 : AliceWinsFrom exampleGraph 3 .alice oldBoard95 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 3 1 (by decide +kernel)
  rw [show update oldBoard95 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard94 from funext (by decide +kernel)]
  exact oldProof94

private def oldBoard96 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,none,none,none,none,some 0,some 1,some 2,some 0]
private theorem oldProof96 : AliceWinsFrom exampleGraph 3 .bob oldBoard96 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard96 v c → (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard96 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard92 from funext (by decide +kernel)]
    exact oldProof92
  ·
    rw [show update oldBoard96 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard93 from funext (by decide +kernel)]
    exact oldProof93
  ·
    rw [show update oldBoard96 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard44 from funext (by decide +kernel)]
    exact oldProof44
  ·
    rw [show update oldBoard96 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard95 from funext (by decide +kernel)]
    exact oldProof95

private def oldBoard97 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,none,none,none,none,some 0,some 1,some 2,some 0]
private theorem oldProof97 : AliceWinsFrom exampleGraph 3 .alice oldBoard97 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 1 (by decide +kernel)
  rw [show update oldBoard97 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard96 from funext (by decide +kernel)]
  exact oldProof96

private def oldBoard98 : Fin 11 → Option (Fin 3) := ![none,some 1,some 1,none,none,none,none,some 0,some 1,some 2,some 0]
private theorem oldProof98 : AliceWinsFrom exampleGraph 3 .alice oldBoard98 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard98 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard96 from funext (by decide +kernel)]
  exact oldProof96

private def oldBoard99 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,some 1,some 0,none,none,some 0,some 1,some 2,some 0]
private theorem oldProof99 : AliceWinsFrom exampleGraph 3 .alice oldBoard99 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 1 (by decide +kernel)
  rw [show update oldBoard99 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard91 from funext (by decide +kernel)]
  exact oldProof91

private def oldBoard100 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,some 1,none,none,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof100 : AliceWinsFrom exampleGraph 3 .alice oldBoard100 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 1 (by decide +kernel)
  rw [show update oldBoard100 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard94 from funext (by decide +kernel)]
  exact oldProof94

private def oldBoard101 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,some 1,none,none,none,some 0,some 1,some 2,some 0]
private theorem oldProof101 : AliceWinsFrom exampleGraph 3 .bob oldBoard101 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard101 v c → (v=(2 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard101 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard92 from funext (by decide +kernel)]
    exact oldProof92
  ·
    rw [show update oldBoard101 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard99 from funext (by decide +kernel)]
    exact oldProof99
  ·
    rw [show update oldBoard101 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard50 from funext (by decide +kernel)]
    exact oldProof50
  ·
    rw [show update oldBoard101 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard100 from funext (by decide +kernel)]
    exact oldProof100

private def oldBoard102 : Fin 11 → Option (Fin 3) := ![none,some 1,none,some 1,none,none,none,some 0,some 1,some 2,some 0]
private theorem oldProof102 : AliceWinsFrom exampleGraph 3 .alice oldBoard102 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard102 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard101 from funext (by decide +kernel)]
  exact oldProof101

private def oldBoard103 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,none,some 0,none,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof103 : AliceWinsFrom exampleGraph 3 .bob oldBoard103 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard103 v c → (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard103 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard90 from funext (by decide +kernel)]
    exact oldProof90
  ·
    rw [show update oldBoard103 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard53 from funext (by decide +kernel)]
    exact oldProof53

private def oldBoard104 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,none,some 0,none,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof104 : AliceWinsFrom exampleGraph 3 .alice oldBoard104 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 1 (by decide +kernel)
  rw [show update oldBoard104 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard103 from funext (by decide +kernel)]
  exact oldProof103

private def oldBoard105 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,none,some 0,none,none,some 0,some 1,some 2,some 0]
private theorem oldProof105 : AliceWinsFrom exampleGraph 3 .bob oldBoard105 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard105 v c → (v=(2 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard105 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard93 from funext (by decide +kernel)]
    exact oldProof93
  ·
    rw [show update oldBoard105 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard99 from funext (by decide +kernel)]
    exact oldProof99
  ·
    rw [show update oldBoard105 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard57 from funext (by decide +kernel)]
    exact oldProof57
  ·
    rw [show update oldBoard105 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard104 from funext (by decide +kernel)]
    exact oldProof104

private def oldBoard106 : Fin 11 → Option (Fin 3) := ![none,some 1,none,none,some 0,none,none,some 0,some 1,some 2,some 0]
private theorem oldProof106 : AliceWinsFrom exampleGraph 3 .alice oldBoard106 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard106 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard105 from funext (by decide +kernel)]
  exact oldProof105

private def oldBoard107 : Fin 11 → Option (Fin 3) := ![none,some 1,none,none,none,some 0,none,some 0,some 1,some 2,some 0]
private theorem oldProof107 : AliceWinsFrom exampleGraph 3 .alice oldBoard107 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard107 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard64 from funext (by decide +kernel)]
  exact oldProof64

private def oldBoard108 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,none,none,none,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof108 : AliceWinsFrom exampleGraph 3 .bob oldBoard108 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard108 v c → (v=(2 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard108 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard95 from funext (by decide +kernel)]
    exact oldProof95
  ·
    rw [show update oldBoard108 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard100 from funext (by decide +kernel)]
    exact oldProof100
  ·
    rw [show update oldBoard108 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard104 from funext (by decide +kernel)]
    exact oldProof104
  ·
    rw [show update oldBoard108 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard61 from funext (by decide +kernel)]
    exact oldProof61

private def oldBoard109 : Fin 11 → Option (Fin 3) := ![none,some 1,none,none,none,none,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof109 : AliceWinsFrom exampleGraph 3 .alice oldBoard109 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard109 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard108 from funext (by decide +kernel)]
  exact oldProof108

private def oldBoard110 : Fin 11 → Option (Fin 3) := ![none,some 1,none,none,none,none,none,some 0,some 1,some 2,some 0]
private theorem oldProof110 : AliceWinsFrom exampleGraph 3 .bob oldBoard110 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard110 v c → (v=(0 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(2 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard110 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard97 from funext (by decide +kernel)]
    exact oldProof97
  ·
    rw [show update oldBoard110 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard98 from funext (by decide +kernel)]
    exact oldProof98
  ·
    rw [show update oldBoard110 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard102 from funext (by decide +kernel)]
    exact oldProof102
  ·
    rw [show update oldBoard110 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard106 from funext (by decide +kernel)]
    exact oldProof106
  ·
    rw [show update oldBoard110 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard107 from funext (by decide +kernel)]
    exact oldProof107
  ·
    rw [show update oldBoard110 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard109 from funext (by decide +kernel)]
    exact oldProof109

private def oldBoard111 : Fin 11 → Option (Fin 3) := ![none,some 1,none,none,none,none,none,some 0,some 1,some 2,none]
private theorem oldProof111 : AliceWinsFrom exampleGraph 3 .alice oldBoard111 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 10 0 (by decide +kernel)
  rw [show update oldBoard111 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard110 from funext (by decide +kernel)]
  exact oldProof110

private def oldBoard112 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,some 1,some 1,none,none,some 0,some 1,some 2,none]
private theorem oldProof112 : AliceWinsFrom exampleGraph 3 .alice oldBoard112 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 5 1 (by decide +kernel)
  rw [show update oldBoard112 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard3 from funext (by decide +kernel)]
  exact oldProof3

private def oldBoard113 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,some 1,some 1,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof113 : AliceWinsFrom exampleGraph 3 .bob oldBoard113 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard113 v c → (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard113 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard1 from funext (by decide +kernel)]
    exact oldProof1
  ·
    rw [show update oldBoard113 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard68 from funext (by decide +kernel)]
    exact oldProof68

private def oldBoard114 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,none,some 1,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof114 : AliceWinsFrom exampleGraph 3 .alice oldBoard114 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 3 1 (by decide +kernel)
  rw [show update oldBoard114 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard113 from funext (by decide +kernel)]
  exact oldProof113

private def oldBoard115 : Fin 11 → Option (Fin 3) := ![some 0,some 0,some 0,none,some 1,none,none,some 0,some 1,some 2,none]
private theorem oldProof115 : AliceWinsFrom exampleGraph 3 .bob oldBoard115 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard115 v c → (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard115 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard112 from funext (by decide +kernel)]
    exact oldProof112
  ·
    rw [show update oldBoard115 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard5 from funext (by decide +kernel)]
    exact oldProof5
  ·
    rw [show update oldBoard115 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard114 from funext (by decide +kernel)]
    exact oldProof114
  ·
    rw [show update oldBoard115 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard71 from funext (by decide +kernel)]
    exact oldProof71

private def oldBoard116 : Fin 11 → Option (Fin 3) := ![some 0,none,some 0,none,some 1,none,none,some 0,some 1,some 2,none]
private theorem oldProof116 : AliceWinsFrom exampleGraph 3 .alice oldBoard116 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard116 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard115 from funext (by decide +kernel)]
  exact oldProof115

private def oldBoard117 : Fin 11 → Option (Fin 3) := ![none,some 0,some 0,none,some 1,none,none,some 0,some 1,some 2,none]
private theorem oldProof117 : AliceWinsFrom exampleGraph 3 .alice oldBoard117 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard117 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard115 from funext (by decide +kernel)]
  exact oldProof115

private def oldBoard118 : Fin 11 → Option (Fin 3) := ![some 0,none,some 0,some 1,some 1,some 1,none,some 0,some 1,some 2,none]
private theorem oldProof118 : AliceWinsFrom exampleGraph 3 .alice oldBoard118 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard118 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard3 from funext (by decide +kernel)]
  exact oldProof3

private def oldBoard119 : Fin 11 → Option (Fin 3) := ![some 0,none,some 0,some 1,some 1,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof119 : AliceWinsFrom exampleGraph 3 .alice oldBoard119 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard119 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard113 from funext (by decide +kernel)]
  exact oldProof113

private def oldBoard120 : Fin 11 → Option (Fin 3) := ![some 0,none,some 0,some 1,some 1,none,none,some 0,some 1,some 2,some 1]
private theorem oldProof120 : AliceWinsFrom exampleGraph 3 .alice oldBoard120 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard120 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard69 from funext (by decide +kernel)]
  exact oldProof69

private def oldBoard121 : Fin 11 → Option (Fin 3) := ![some 0,none,some 0,some 1,some 1,none,none,some 0,some 1,some 2,none]
private theorem oldProof121 : AliceWinsFrom exampleGraph 3 .bob oldBoard121 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard121 v c → (v=(1 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard121 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard112 from funext (by decide +kernel)]
    exact oldProof112
  ·
    rw [show update oldBoard121 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard118 from funext (by decide +kernel)]
    exact oldProof118
  ·
    rw [show update oldBoard121 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard119 from funext (by decide +kernel)]
    exact oldProof119
  ·
    rw [show update oldBoard121 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard120 from funext (by decide +kernel)]
    exact oldProof120

private def oldBoard122 : Fin 11 → Option (Fin 3) := ![none,none,some 0,some 1,some 1,none,none,some 0,some 1,some 2,none]
private theorem oldProof122 : AliceWinsFrom exampleGraph 3 .alice oldBoard122 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard122 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard121 from funext (by decide +kernel)]
  exact oldProof121

private def oldBoard123 : Fin 11 → Option (Fin 3) := ![some 0,none,some 0,none,some 1,some 1,some 2,some 0,some 1,some 2,none]
private theorem oldProof123 : AliceWinsFrom exampleGraph 3 .alice oldBoard123 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard123 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard20 from funext (by decide +kernel)]
  exact oldProof20

private def oldBoard124 : Fin 11 → Option (Fin 3) := ![some 0,none,some 0,none,some 1,some 1,none,some 0,some 1,some 2,some 1]
private theorem oldProof124 : AliceWinsFrom exampleGraph 3 .alice oldBoard124 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard124 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard22 from funext (by decide +kernel)]
  exact oldProof22

private def oldBoard125 : Fin 11 → Option (Fin 3) := ![some 0,none,some 0,none,some 1,some 1,none,some 0,some 1,some 2,none]
private theorem oldProof125 : AliceWinsFrom exampleGraph 3 .bob oldBoard125 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard125 v c → (v=(1 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard125 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard5 from funext (by decide +kernel)]
    exact oldProof5
  ·
    rw [show update oldBoard125 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard118 from funext (by decide +kernel)]
    exact oldProof118
  ·
    rw [show update oldBoard125 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard123 from funext (by decide +kernel)]
    exact oldProof123
  ·
    rw [show update oldBoard125 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard124 from funext (by decide +kernel)]
    exact oldProof124

private def oldBoard126 : Fin 11 → Option (Fin 3) := ![none,none,some 0,none,some 1,some 1,none,some 0,some 1,some 2,none]
private theorem oldProof126 : AliceWinsFrom exampleGraph 3 .alice oldBoard126 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard126 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard125 from funext (by decide +kernel)]
  exact oldProof125

private def oldBoard127 : Fin 11 → Option (Fin 3) := ![some 0,none,some 0,none,some 1,none,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof127 : AliceWinsFrom exampleGraph 3 .alice oldBoard127 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard127 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard81 from funext (by decide +kernel)]
  exact oldProof81

private def oldBoard128 : Fin 11 → Option (Fin 3) := ![some 0,none,some 0,none,some 1,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof128 : AliceWinsFrom exampleGraph 3 .bob oldBoard128 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard128 v c → (v=(1 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard128 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard114 from funext (by decide +kernel)]
    exact oldProof114
  ·
    rw [show update oldBoard128 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard119 from funext (by decide +kernel)]
    exact oldProof119
  ·
    rw [show update oldBoard128 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard123 from funext (by decide +kernel)]
    exact oldProof123
  ·
    rw [show update oldBoard128 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard127 from funext (by decide +kernel)]
    exact oldProof127

private def oldBoard129 : Fin 11 → Option (Fin 3) := ![none,none,some 0,none,some 1,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof129 : AliceWinsFrom exampleGraph 3 .alice oldBoard129 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard129 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard128 from funext (by decide +kernel)]
  exact oldProof128

private def oldBoard130 : Fin 11 → Option (Fin 3) := ![some 0,none,some 0,none,some 1,none,none,some 0,some 1,some 2,some 1]
private theorem oldProof130 : AliceWinsFrom exampleGraph 3 .bob oldBoard130 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard130 v c → (v=(1 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard130 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard71 from funext (by decide +kernel)]
    exact oldProof71
  ·
    rw [show update oldBoard130 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard120 from funext (by decide +kernel)]
    exact oldProof120
  ·
    rw [show update oldBoard130 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard124 from funext (by decide +kernel)]
    exact oldProof124
  ·
    rw [show update oldBoard130 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard127 from funext (by decide +kernel)]
    exact oldProof127

private def oldBoard131 : Fin 11 → Option (Fin 3) := ![none,none,some 0,none,some 1,none,none,some 0,some 1,some 2,some 1]
private theorem oldProof131 : AliceWinsFrom exampleGraph 3 .alice oldBoard131 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard131 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard130 from funext (by decide +kernel)]
  exact oldProof130

private def oldBoard132 : Fin 11 → Option (Fin 3) := ![none,none,some 0,none,some 1,none,none,some 0,some 1,some 2,none]
private theorem oldProof132 : AliceWinsFrom exampleGraph 3 .bob oldBoard132 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard132 v c → (v=(0 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(1 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard132 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard116 from funext (by decide +kernel)]
    exact oldProof116
  ·
    rw [show update oldBoard132 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard117 from funext (by decide +kernel)]
    exact oldProof117
  ·
    rw [show update oldBoard132 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard122 from funext (by decide +kernel)]
    exact oldProof122
  ·
    rw [show update oldBoard132 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard126 from funext (by decide +kernel)]
    exact oldProof126
  ·
    rw [show update oldBoard132 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard129 from funext (by decide +kernel)]
    exact oldProof129
  ·
    rw [show update oldBoard132 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard131 from funext (by decide +kernel)]
    exact oldProof131

private def oldBoard133 : Fin 11 → Option (Fin 3) := ![none,none,some 0,none,none,none,none,some 0,some 1,some 2,none]
private theorem oldProof133 : AliceWinsFrom exampleGraph 3 .alice oldBoard133 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 4 1 (by decide +kernel)
  rw [show update oldBoard133 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard132 from funext (by decide +kernel)]
  exact oldProof132

private def oldBoard134 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,some 1,some 0,none,none,some 0,some 1,some 2,none]
private theorem oldProof134 : AliceWinsFrom exampleGraph 3 .alice oldBoard134 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 5 0 (by decide +kernel)
  rw [show update oldBoard134 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard37 from funext (by decide +kernel)]
  exact oldProof37

private def oldBoard135 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,some 1,some 0,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof135 : AliceWinsFrom exampleGraph 3 .bob oldBoard135 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard135 v c → (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard135 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard35 from funext (by decide +kernel)]
    exact oldProof35
  ·
    rw [show update oldBoard135 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard90 from funext (by decide +kernel)]
    exact oldProof90

private def oldBoard136 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,none,some 0,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof136 : AliceWinsFrom exampleGraph 3 .alice oldBoard136 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 3 1 (by decide +kernel)
  rw [show update oldBoard136 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard135 from funext (by decide +kernel)]
  exact oldProof135

private def oldBoard137 : Fin 11 → Option (Fin 3) := ![some 1,some 1,some 1,none,some 0,none,none,some 0,some 1,some 2,none]
private theorem oldProof137 : AliceWinsFrom exampleGraph 3 .bob oldBoard137 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard137 v c → (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard137 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard134 from funext (by decide +kernel)]
    exact oldProof134
  ·
    rw [show update oldBoard137 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard39 from funext (by decide +kernel)]
    exact oldProof39
  ·
    rw [show update oldBoard137 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard136 from funext (by decide +kernel)]
    exact oldProof136
  ·
    rw [show update oldBoard137 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard93 from funext (by decide +kernel)]
    exact oldProof93

private def oldBoard138 : Fin 11 → Option (Fin 3) := ![some 1,none,some 1,none,some 0,none,none,some 0,some 1,some 2,none]
private theorem oldProof138 : AliceWinsFrom exampleGraph 3 .alice oldBoard138 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard138 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard137 from funext (by decide +kernel)]
  exact oldProof137

private def oldBoard139 : Fin 11 → Option (Fin 3) := ![none,some 1,some 1,none,some 0,none,none,some 0,some 1,some 2,none]
private theorem oldProof139 : AliceWinsFrom exampleGraph 3 .alice oldBoard139 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard139 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard137 from funext (by decide +kernel)]
  exact oldProof137

private def oldBoard140 : Fin 11 → Option (Fin 3) := ![some 1,none,some 1,some 1,some 0,some 0,none,some 0,some 1,some 2,none]
private theorem oldProof140 : AliceWinsFrom exampleGraph 3 .alice oldBoard140 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard140 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard37 from funext (by decide +kernel)]
  exact oldProof37

private def oldBoard141 : Fin 11 → Option (Fin 3) := ![some 1,none,some 1,some 1,some 0,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof141 : AliceWinsFrom exampleGraph 3 .alice oldBoard141 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard141 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard135 from funext (by decide +kernel)]
  exact oldProof135

private def oldBoard142 : Fin 11 → Option (Fin 3) := ![some 1,none,some 1,some 1,some 0,none,none,some 0,some 1,some 2,some 0]
private theorem oldProof142 : AliceWinsFrom exampleGraph 3 .alice oldBoard142 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard142 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard91 from funext (by decide +kernel)]
  exact oldProof91

private def oldBoard143 : Fin 11 → Option (Fin 3) := ![some 1,none,some 1,some 1,some 0,none,none,some 0,some 1,some 2,none]
private theorem oldProof143 : AliceWinsFrom exampleGraph 3 .bob oldBoard143 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard143 v c → (v=(1 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard143 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard134 from funext (by decide +kernel)]
    exact oldProof134
  ·
    rw [show update oldBoard143 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard140 from funext (by decide +kernel)]
    exact oldProof140
  ·
    rw [show update oldBoard143 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard141 from funext (by decide +kernel)]
    exact oldProof141
  ·
    rw [show update oldBoard143 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard142 from funext (by decide +kernel)]
    exact oldProof142

private def oldBoard144 : Fin 11 → Option (Fin 3) := ![none,none,some 1,some 1,some 0,none,none,some 0,some 1,some 2,none]
private theorem oldProof144 : AliceWinsFrom exampleGraph 3 .alice oldBoard144 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard144 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard143 from funext (by decide +kernel)]
  exact oldProof143

private def oldBoard145 : Fin 11 → Option (Fin 3) := ![some 1,none,some 1,none,some 0,some 0,some 2,some 0,some 1,some 2,none]
private theorem oldProof145 : AliceWinsFrom exampleGraph 3 .alice oldBoard145 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard145 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard54 from funext (by decide +kernel)]
  exact oldProof54

private def oldBoard146 : Fin 11 → Option (Fin 3) := ![some 1,none,some 1,none,some 0,some 0,none,some 0,some 1,some 2,some 0]
private theorem oldProof146 : AliceWinsFrom exampleGraph 3 .alice oldBoard146 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard146 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard56 from funext (by decide +kernel)]
  exact oldProof56

private def oldBoard147 : Fin 11 → Option (Fin 3) := ![some 1,none,some 1,none,some 0,some 0,none,some 0,some 1,some 2,none]
private theorem oldProof147 : AliceWinsFrom exampleGraph 3 .bob oldBoard147 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard147 v c → (v=(1 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard147 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard39 from funext (by decide +kernel)]
    exact oldProof39
  ·
    rw [show update oldBoard147 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard140 from funext (by decide +kernel)]
    exact oldProof140
  ·
    rw [show update oldBoard147 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard145 from funext (by decide +kernel)]
    exact oldProof145
  ·
    rw [show update oldBoard147 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard146 from funext (by decide +kernel)]
    exact oldProof146

private def oldBoard148 : Fin 11 → Option (Fin 3) := ![none,none,some 1,none,some 0,some 0,none,some 0,some 1,some 2,none]
private theorem oldProof148 : AliceWinsFrom exampleGraph 3 .alice oldBoard148 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard148 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard147 from funext (by decide +kernel)]
  exact oldProof147

private def oldBoard149 : Fin 11 → Option (Fin 3) := ![some 1,none,some 1,none,some 0,none,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof149 : AliceWinsFrom exampleGraph 3 .alice oldBoard149 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard149 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard103 from funext (by decide +kernel)]
  exact oldProof103

private def oldBoard150 : Fin 11 → Option (Fin 3) := ![some 1,none,some 1,none,some 0,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof150 : AliceWinsFrom exampleGraph 3 .bob oldBoard150 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard150 v c → (v=(1 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard150 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard136 from funext (by decide +kernel)]
    exact oldProof136
  ·
    rw [show update oldBoard150 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard141 from funext (by decide +kernel)]
    exact oldProof141
  ·
    rw [show update oldBoard150 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard145 from funext (by decide +kernel)]
    exact oldProof145
  ·
    rw [show update oldBoard150 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard149 from funext (by decide +kernel)]
    exact oldProof149

private def oldBoard151 : Fin 11 → Option (Fin 3) := ![none,none,some 1,none,some 0,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof151 : AliceWinsFrom exampleGraph 3 .alice oldBoard151 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard151 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard150 from funext (by decide +kernel)]
  exact oldProof150

private def oldBoard152 : Fin 11 → Option (Fin 3) := ![some 1,none,some 1,none,some 0,none,none,some 0,some 1,some 2,some 0]
private theorem oldProof152 : AliceWinsFrom exampleGraph 3 .bob oldBoard152 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard152 v c → (v=(1 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard152 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard93 from funext (by decide +kernel)]
    exact oldProof93
  ·
    rw [show update oldBoard152 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard142 from funext (by decide +kernel)]
    exact oldProof142
  ·
    rw [show update oldBoard152 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard146 from funext (by decide +kernel)]
    exact oldProof146
  ·
    rw [show update oldBoard152 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard149 from funext (by decide +kernel)]
    exact oldProof149

private def oldBoard153 : Fin 11 → Option (Fin 3) := ![none,none,some 1,none,some 0,none,none,some 0,some 1,some 2,some 0]
private theorem oldProof153 : AliceWinsFrom exampleGraph 3 .alice oldBoard153 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard153 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard152 from funext (by decide +kernel)]
  exact oldProof152

private def oldBoard154 : Fin 11 → Option (Fin 3) := ![none,none,some 1,none,some 0,none,none,some 0,some 1,some 2,none]
private theorem oldProof154 : AliceWinsFrom exampleGraph 3 .bob oldBoard154 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard154 v c → (v=(0 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(1 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard154 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard138 from funext (by decide +kernel)]
    exact oldProof138
  ·
    rw [show update oldBoard154 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard139 from funext (by decide +kernel)]
    exact oldProof139
  ·
    rw [show update oldBoard154 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard144 from funext (by decide +kernel)]
    exact oldProof144
  ·
    rw [show update oldBoard154 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard148 from funext (by decide +kernel)]
    exact oldProof148
  ·
    rw [show update oldBoard154 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard151 from funext (by decide +kernel)]
    exact oldProof151
  ·
    rw [show update oldBoard154 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard153 from funext (by decide +kernel)]
    exact oldProof153

private def oldBoard155 : Fin 11 → Option (Fin 3) := ![none,none,some 1,none,none,none,none,some 0,some 1,some 2,none]
private theorem oldProof155 : AliceWinsFrom exampleGraph 3 .alice oldBoard155 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 4 0 (by decide +kernel)
  rw [show update oldBoard155 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard154 from funext (by decide +kernel)]
  exact oldProof154

private def oldBoard156 : Fin 11 → Option (Fin 3) := ![some 0,none,some 0,some 1,none,some 1,some 2,some 0,some 1,some 2,none]
private theorem oldProof156 : AliceWinsFrom exampleGraph 3 .alice oldBoard156 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard156 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard7 from funext (by decide +kernel)]
  exact oldProof7

private def oldBoard157 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,some 1,some 1,some 1,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof157 : AliceWinsFrom exampleGraph 3 .alice oldBoard157 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 0 (by decide +kernel)
  rw [show update oldBoard157 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard0 from funext (by decide +kernel)]
  exact oldProof0

private def oldBoard158 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,some 1,some 1,some 1,some 2,some 0,some 1,some 2,none]
private theorem oldProof158 : AliceWinsFrom exampleGraph 3 .bob oldBoard158 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard158 v c → (v=(2 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard158 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard1 from funext (by decide +kernel)]
    exact oldProof1
  ·
    rw [show update oldBoard158 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard157 from funext (by decide +kernel)]
    exact oldProof157

private def oldBoard159 : Fin 11 → Option (Fin 3) := ![some 0,none,none,some 1,some 1,some 1,some 2,some 0,some 1,some 2,none]
private theorem oldProof159 : AliceWinsFrom exampleGraph 3 .alice oldBoard159 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard159 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard158 from funext (by decide +kernel)]
  exact oldProof158

private def oldBoard160 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,some 1,none,some 1,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof160 : AliceWinsFrom exampleGraph 3 .bob oldBoard160 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard160 v c → (v=(2 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard160 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard6 from funext (by decide +kernel)]
    exact oldProof6
  ·
    rw [show update oldBoard160 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard157 from funext (by decide +kernel)]
    exact oldProof157

private def oldBoard161 : Fin 11 → Option (Fin 3) := ![some 0,none,none,some 1,none,some 1,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof161 : AliceWinsFrom exampleGraph 3 .alice oldBoard161 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard161 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard160 from funext (by decide +kernel)]
  exact oldProof160

private def oldBoard162 : Fin 11 → Option (Fin 3) := ![some 0,none,none,some 1,none,some 1,some 2,some 0,some 1,some 2,none]
private theorem oldProof162 : AliceWinsFrom exampleGraph 3 .bob oldBoard162 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard162 v c → (v=(1 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(2 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard162 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard15 from funext (by decide +kernel)]
    exact oldProof15
  ·
    rw [show update oldBoard162 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard156 from funext (by decide +kernel)]
    exact oldProof156
  ·
    rw [show update oldBoard162 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard159 from funext (by decide +kernel)]
    exact oldProof159
  ·
    rw [show update oldBoard162 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard161 from funext (by decide +kernel)]
    exact oldProof161

private def oldBoard163 : Fin 11 → Option (Fin 3) := ![some 0,none,none,some 1,none,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof163 : AliceWinsFrom exampleGraph 3 .alice oldBoard163 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 5 1 (by decide +kernel)
  rw [show update oldBoard163 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard162 from funext (by decide +kernel)]
  exact oldProof162

private def oldBoard164 : Fin 11 → Option (Fin 3) := ![some 1,none,some 1,some 1,none,some 0,some 2,some 0,some 1,some 2,none]
private theorem oldProof164 : AliceWinsFrom exampleGraph 3 .alice oldBoard164 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard164 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard41 from funext (by decide +kernel)]
  exact oldProof41

private def oldBoard165 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,some 1,some 0,some 0,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof165 : AliceWinsFrom exampleGraph 3 .alice oldBoard165 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 1 (by decide +kernel)
  rw [show update oldBoard165 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard34 from funext (by decide +kernel)]
  exact oldProof34

private def oldBoard166 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,some 1,some 0,some 0,some 2,some 0,some 1,some 2,none]
private theorem oldProof166 : AliceWinsFrom exampleGraph 3 .bob oldBoard166 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard166 v c → (v=(2 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard166 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard35 from funext (by decide +kernel)]
    exact oldProof35
  ·
    rw [show update oldBoard166 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard165 from funext (by decide +kernel)]
    exact oldProof165

private def oldBoard167 : Fin 11 → Option (Fin 3) := ![some 1,none,none,some 1,some 0,some 0,some 2,some 0,some 1,some 2,none]
private theorem oldProof167 : AliceWinsFrom exampleGraph 3 .alice oldBoard167 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard167 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard166 from funext (by decide +kernel)]
  exact oldProof166

private def oldBoard168 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,some 1,none,some 0,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof168 : AliceWinsFrom exampleGraph 3 .bob oldBoard168 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard168 v c → (v=(2 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard168 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard40 from funext (by decide +kernel)]
    exact oldProof40
  ·
    rw [show update oldBoard168 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard165 from funext (by decide +kernel)]
    exact oldProof165

private def oldBoard169 : Fin 11 → Option (Fin 3) := ![some 1,none,none,some 1,none,some 0,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof169 : AliceWinsFrom exampleGraph 3 .alice oldBoard169 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard169 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard168 from funext (by decide +kernel)]
  exact oldProof168

private def oldBoard170 : Fin 11 → Option (Fin 3) := ![some 1,none,none,some 1,none,some 0,some 2,some 0,some 1,some 2,none]
private theorem oldProof170 : AliceWinsFrom exampleGraph 3 .bob oldBoard170 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard170 v c → (v=(1 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(2 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard170 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard49 from funext (by decide +kernel)]
    exact oldProof49
  ·
    rw [show update oldBoard170 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard164 from funext (by decide +kernel)]
    exact oldProof164
  ·
    rw [show update oldBoard170 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard167 from funext (by decide +kernel)]
    exact oldProof167
  ·
    rw [show update oldBoard170 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard169 from funext (by decide +kernel)]
    exact oldProof169

private def oldBoard171 : Fin 11 → Option (Fin 3) := ![some 1,none,none,some 1,none,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof171 : AliceWinsFrom exampleGraph 3 .alice oldBoard171 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 5 0 (by decide +kernel)
  rw [show update oldBoard171 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard170 from funext (by decide +kernel)]
  exact oldProof170

private def oldBoard172 : Fin 11 → Option (Fin 3) := ![none,some 0,some 0,some 1,none,none,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof172 : AliceWinsFrom exampleGraph 3 .alice oldBoard172 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard172 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard72 from funext (by decide +kernel)]
  exact oldProof72

private def oldBoard173 : Fin 11 → Option (Fin 3) := ![some 0,some 0,none,some 1,some 1,none,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof173 : AliceWinsFrom exampleGraph 3 .bob oldBoard173 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard173 v c → (v=(2 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard173 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard68 from funext (by decide +kernel)]
    exact oldProof68
  ·
    rw [show update oldBoard173 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard157 from funext (by decide +kernel)]
    exact oldProof157

private def oldBoard174 : Fin 11 → Option (Fin 3) := ![none,some 0,none,some 1,some 1,none,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof174 : AliceWinsFrom exampleGraph 3 .alice oldBoard174 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard174 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard173 from funext (by decide +kernel)]
  exact oldProof173

private def oldBoard175 : Fin 11 → Option (Fin 3) := ![none,some 0,none,some 1,none,some 1,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof175 : AliceWinsFrom exampleGraph 3 .alice oldBoard175 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard175 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard160 from funext (by decide +kernel)]
  exact oldProof160

private def oldBoard176 : Fin 11 → Option (Fin 3) := ![none,some 0,none,some 1,none,none,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof176 : AliceWinsFrom exampleGraph 3 .bob oldBoard176 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard176 v c → (v=(0 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(2 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard176 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard78 from funext (by decide +kernel)]
    exact oldProof78
  ·
    rw [show update oldBoard176 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard172 from funext (by decide +kernel)]
    exact oldProof172
  ·
    rw [show update oldBoard176 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard174 from funext (by decide +kernel)]
    exact oldProof174
  ·
    rw [show update oldBoard176 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard175 from funext (by decide +kernel)]
    exact oldProof175

private def oldBoard177 : Fin 11 → Option (Fin 3) := ![none,some 0,none,some 1,none,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof177 : AliceWinsFrom exampleGraph 3 .alice oldBoard177 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 10 1 (by decide +kernel)
  rw [show update oldBoard177 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard176 from funext (by decide +kernel)]
  exact oldProof176

private def oldBoard178 : Fin 11 → Option (Fin 3) := ![none,some 1,some 1,some 1,none,none,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof178 : AliceWinsFrom exampleGraph 3 .alice oldBoard178 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard178 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard94 from funext (by decide +kernel)]
  exact oldProof94

private def oldBoard179 : Fin 11 → Option (Fin 3) := ![some 1,some 1,none,some 1,some 0,none,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof179 : AliceWinsFrom exampleGraph 3 .bob oldBoard179 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard179 v c → (v=(2 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard179 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard90 from funext (by decide +kernel)]
    exact oldProof90
  ·
    rw [show update oldBoard179 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard165 from funext (by decide +kernel)]
    exact oldProof165

private def oldBoard180 : Fin 11 → Option (Fin 3) := ![none,some 1,none,some 1,some 0,none,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof180 : AliceWinsFrom exampleGraph 3 .alice oldBoard180 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard180 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard179 from funext (by decide +kernel)]
  exact oldProof179

private def oldBoard181 : Fin 11 → Option (Fin 3) := ![none,some 1,none,some 1,none,some 0,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof181 : AliceWinsFrom exampleGraph 3 .alice oldBoard181 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard181 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard168 from funext (by decide +kernel)]
  exact oldProof168

private def oldBoard182 : Fin 11 → Option (Fin 3) := ![none,some 1,none,some 1,none,none,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof182 : AliceWinsFrom exampleGraph 3 .bob oldBoard182 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard182 v c → (v=(0 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(2 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard182 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard100 from funext (by decide +kernel)]
    exact oldProof100
  ·
    rw [show update oldBoard182 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard178 from funext (by decide +kernel)]
    exact oldProof178
  ·
    rw [show update oldBoard182 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard180 from funext (by decide +kernel)]
    exact oldProof180
  ·
    rw [show update oldBoard182 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard181 from funext (by decide +kernel)]
    exact oldProof181

private def oldBoard183 : Fin 11 → Option (Fin 3) := ![none,some 1,none,some 1,none,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof183 : AliceWinsFrom exampleGraph 3 .alice oldBoard183 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 10 0 (by decide +kernel)
  rw [show update oldBoard183 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard182 from funext (by decide +kernel)]
  exact oldProof182

private def oldBoard184 : Fin 11 → Option (Fin 3) := ![none,some 0,some 0,some 1,some 1,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof184 : AliceWinsFrom exampleGraph 3 .alice oldBoard184 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard184 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard113 from funext (by decide +kernel)]
  exact oldProof113

private def oldBoard185 : Fin 11 → Option (Fin 3) := ![some 0,none,some 0,some 1,some 1,some 1,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof185 : AliceWinsFrom exampleGraph 3 .alice oldBoard185 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard185 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard0 from funext (by decide +kernel)]
  exact oldProof0

private def oldBoard186 : Fin 11 → Option (Fin 3) := ![some 0,none,some 0,some 1,some 1,some 1,some 2,some 0,some 1,some 2,none]
private theorem oldProof186 : AliceWinsFrom exampleGraph 3 .bob oldBoard186 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard186 v c → (v=(1 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard186 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard1 from funext (by decide +kernel)]
    exact oldProof1
  ·
    rw [show update oldBoard186 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard185 from funext (by decide +kernel)]
    exact oldProof185

private def oldBoard187 : Fin 11 → Option (Fin 3) := ![none,none,some 0,some 1,some 1,some 1,some 2,some 0,some 1,some 2,none]
private theorem oldProof187 : AliceWinsFrom exampleGraph 3 .alice oldBoard187 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard187 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard186 from funext (by decide +kernel)]
  exact oldProof186

private def oldBoard188 : Fin 11 → Option (Fin 3) := ![some 0,none,some 0,some 1,some 1,none,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof188 : AliceWinsFrom exampleGraph 3 .bob oldBoard188 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard188 v c → (v=(1 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard188 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard68 from funext (by decide +kernel)]
    exact oldProof68
  ·
    rw [show update oldBoard188 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard185 from funext (by decide +kernel)]
    exact oldProof185

private def oldBoard189 : Fin 11 → Option (Fin 3) := ![none,none,some 0,some 1,some 1,none,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof189 : AliceWinsFrom exampleGraph 3 .alice oldBoard189 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard189 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard188 from funext (by decide +kernel)]
  exact oldProof188

private def oldBoard190 : Fin 11 → Option (Fin 3) := ![none,none,some 0,some 1,some 1,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof190 : AliceWinsFrom exampleGraph 3 .bob oldBoard190 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard190 v c → (v=(0 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(1 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard190 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard119 from funext (by decide +kernel)]
    exact oldProof119
  ·
    rw [show update oldBoard190 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard184 from funext (by decide +kernel)]
    exact oldProof184
  ·
    rw [show update oldBoard190 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard187 from funext (by decide +kernel)]
    exact oldProof187
  ·
    rw [show update oldBoard190 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard189 from funext (by decide +kernel)]
    exact oldProof189

private def oldBoard191 : Fin 11 → Option (Fin 3) := ![none,none,some 0,some 1,none,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof191 : AliceWinsFrom exampleGraph 3 .alice oldBoard191 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 4 1 (by decide +kernel)
  rw [show update oldBoard191 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard190 from funext (by decide +kernel)]
  exact oldProof190

private def oldBoard192 : Fin 11 → Option (Fin 3) := ![none,some 1,some 1,some 1,some 0,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof192 : AliceWinsFrom exampleGraph 3 .alice oldBoard192 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard192 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard135 from funext (by decide +kernel)]
  exact oldProof135

private def oldBoard193 : Fin 11 → Option (Fin 3) := ![some 1,none,some 1,some 1,some 0,some 0,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof193 : AliceWinsFrom exampleGraph 3 .alice oldBoard193 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard193 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard34 from funext (by decide +kernel)]
  exact oldProof34

private def oldBoard194 : Fin 11 → Option (Fin 3) := ![some 1,none,some 1,some 1,some 0,some 0,some 2,some 0,some 1,some 2,none]
private theorem oldProof194 : AliceWinsFrom exampleGraph 3 .bob oldBoard194 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard194 v c → (v=(1 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard194 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard35 from funext (by decide +kernel)]
    exact oldProof35
  ·
    rw [show update oldBoard194 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard193 from funext (by decide +kernel)]
    exact oldProof193

private def oldBoard195 : Fin 11 → Option (Fin 3) := ![none,none,some 1,some 1,some 0,some 0,some 2,some 0,some 1,some 2,none]
private theorem oldProof195 : AliceWinsFrom exampleGraph 3 .alice oldBoard195 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard195 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard194 from funext (by decide +kernel)]
  exact oldProof194

private def oldBoard196 : Fin 11 → Option (Fin 3) := ![some 1,none,some 1,some 1,some 0,none,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof196 : AliceWinsFrom exampleGraph 3 .bob oldBoard196 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard196 v c → (v=(1 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard196 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard90 from funext (by decide +kernel)]
    exact oldProof90
  ·
    rw [show update oldBoard196 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard193 from funext (by decide +kernel)]
    exact oldProof193

private def oldBoard197 : Fin 11 → Option (Fin 3) := ![none,none,some 1,some 1,some 0,none,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof197 : AliceWinsFrom exampleGraph 3 .alice oldBoard197 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard197 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard196 from funext (by decide +kernel)]
  exact oldProof196

private def oldBoard198 : Fin 11 → Option (Fin 3) := ![none,none,some 1,some 1,some 0,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof198 : AliceWinsFrom exampleGraph 3 .bob oldBoard198 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard198 v c → (v=(0 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(1 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard198 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard141 from funext (by decide +kernel)]
    exact oldProof141
  ·
    rw [show update oldBoard198 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard192 from funext (by decide +kernel)]
    exact oldProof192
  ·
    rw [show update oldBoard198 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard195 from funext (by decide +kernel)]
    exact oldProof195
  ·
    rw [show update oldBoard198 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard197 from funext (by decide +kernel)]
    exact oldProof197

private def oldBoard199 : Fin 11 → Option (Fin 3) := ![none,none,some 1,some 1,none,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof199 : AliceWinsFrom exampleGraph 3 .alice oldBoard199 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 4 0 (by decide +kernel)
  rw [show update oldBoard199 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard198 from funext (by decide +kernel)]
  exact oldProof198

private def oldBoard200 : Fin 11 → Option (Fin 3) := ![none,none,none,some 1,some 0,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof200 : AliceWinsFrom exampleGraph 3 .alice oldBoard200 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 1 (by decide +kernel)
  rw [show update oldBoard200 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard198 from funext (by decide +kernel)]
  exact oldProof198

private def oldBoard201 : Fin 11 → Option (Fin 3) := ![none,none,none,some 1,some 1,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof201 : AliceWinsFrom exampleGraph 3 .alice oldBoard201 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 0 (by decide +kernel)
  rw [show update oldBoard201 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard190 from funext (by decide +kernel)]
  exact oldProof190

private def oldBoard202 : Fin 11 → Option (Fin 3) := ![none,none,none,some 1,none,some 0,some 2,some 0,some 1,some 2,none]
private theorem oldProof202 : AliceWinsFrom exampleGraph 3 .alice oldBoard202 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard202 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard170 from funext (by decide +kernel)]
  exact oldProof170

private def oldBoard203 : Fin 11 → Option (Fin 3) := ![none,none,none,some 1,none,some 1,some 2,some 0,some 1,some 2,none]
private theorem oldProof203 : AliceWinsFrom exampleGraph 3 .alice oldBoard203 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard203 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard162 from funext (by decide +kernel)]
  exact oldProof162

private def oldBoard204 : Fin 11 → Option (Fin 3) := ![none,none,none,some 1,none,none,some 2,some 0,some 1,some 2,some 0]
private theorem oldProof204 : AliceWinsFrom exampleGraph 3 .alice oldBoard204 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard204 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard182 from funext (by decide +kernel)]
  exact oldProof182

private def oldBoard205 : Fin 11 → Option (Fin 3) := ![none,none,none,some 1,none,none,some 2,some 0,some 1,some 2,some 1]
private theorem oldProof205 : AliceWinsFrom exampleGraph 3 .alice oldBoard205 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard205 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard176 from funext (by decide +kernel)]
  exact oldProof176

private def oldBoard206 : Fin 11 → Option (Fin 3) := ![none,none,none,some 1,none,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof206 : AliceWinsFrom exampleGraph 3 .bob oldBoard206 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard206 v c → (v=(0 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(0 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(1 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(1 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(2 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(2 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard206 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard163 from funext (by decide +kernel)]
    exact oldProof163
  ·
    rw [show update oldBoard206 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard171 from funext (by decide +kernel)]
    exact oldProof171
  ·
    rw [show update oldBoard206 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard177 from funext (by decide +kernel)]
    exact oldProof177
  ·
    rw [show update oldBoard206 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard183 from funext (by decide +kernel)]
    exact oldProof183
  ·
    rw [show update oldBoard206 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard191 from funext (by decide +kernel)]
    exact oldProof191
  ·
    rw [show update oldBoard206 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard199 from funext (by decide +kernel)]
    exact oldProof199
  ·
    rw [show update oldBoard206 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard200 from funext (by decide +kernel)]
    exact oldProof200
  ·
    rw [show update oldBoard206 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard201 from funext (by decide +kernel)]
    exact oldProof201
  ·
    rw [show update oldBoard206 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard202 from funext (by decide +kernel)]
    exact oldProof202
  ·
    rw [show update oldBoard206 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard203 from funext (by decide +kernel)]
    exact oldProof203
  ·
    rw [show update oldBoard206 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard204 from funext (by decide +kernel)]
    exact oldProof204
  ·
    rw [show update oldBoard206 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard205 from funext (by decide +kernel)]
    exact oldProof205

private def oldBoard207 : Fin 11 → Option (Fin 3) := ![none,none,none,some 1,none,none,none,some 0,some 1,some 2,none]
private theorem oldProof207 : AliceWinsFrom exampleGraph 3 .alice oldBoard207 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 6 2 (by decide +kernel)
  rw [show update oldBoard207 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard206 from funext (by decide +kernel)]
  exact oldProof206

private def oldBoard208 : Fin 11 → Option (Fin 3) := ![none,none,none,none,some 0,none,none,some 0,some 1,some 2,none]
private theorem oldProof208 : AliceWinsFrom exampleGraph 3 .alice oldBoard208 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 1 (by decide +kernel)
  rw [show update oldBoard208 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard154 from funext (by decide +kernel)]
  exact oldProof154

private def oldBoard209 : Fin 11 → Option (Fin 3) := ![none,none,none,none,some 1,none,none,some 0,some 1,some 2,none]
private theorem oldProof209 : AliceWinsFrom exampleGraph 3 .alice oldBoard209 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 2 0 (by decide +kernel)
  rw [show update oldBoard209 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard132 from funext (by decide +kernel)]
  exact oldProof132

private def oldBoard210 : Fin 11 → Option (Fin 3) := ![none,none,none,none,none,some 0,none,some 0,some 1,some 2,none]
private theorem oldProof210 : AliceWinsFrom exampleGraph 3 .alice oldBoard210 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 1 (by decide +kernel)
  rw [show update oldBoard210 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard66 from funext (by decide +kernel)]
  exact oldProof66

private def oldBoard211 : Fin 11 → Option (Fin 3) := ![none,none,none,none,none,some 1,none,some 0,some 1,some 2,none]
private theorem oldProof211 : AliceWinsFrom exampleGraph 3 .alice oldBoard211 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 0 0 (by decide +kernel)
  rw [show update oldBoard211 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard32 from funext (by decide +kernel)]
  exact oldProof32

private def oldBoard212 : Fin 11 → Option (Fin 3) := ![none,none,none,none,none,none,some 2,some 0,some 1,some 2,none]
private theorem oldProof212 : AliceWinsFrom exampleGraph 3 .alice oldBoard212 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 3 1 (by decide +kernel)
  rw [show update oldBoard212 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard206 from funext (by decide +kernel)]
  exact oldProof206

private def oldBoard213 : Fin 11 → Option (Fin 3) := ![none,none,none,none,none,none,none,some 0,some 1,some 2,some 0]
private theorem oldProof213 : AliceWinsFrom exampleGraph 3 .alice oldBoard213 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 1 (by decide +kernel)
  rw [show update oldBoard213 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard110 from funext (by decide +kernel)]
  exact oldProof110

private def oldBoard214 : Fin 11 → Option (Fin 3) := ![none,none,none,none,none,none,none,some 0,some 1,some 2,some 1]
private theorem oldProof214 : AliceWinsFrom exampleGraph 3 .alice oldBoard214 := by
  apply AliceWinsFrom.alice _ (by decide +kernel) 1 0 (by decide +kernel)
  rw [show update oldBoard214 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard88 from funext (by decide +kernel)]
  exact oldProof88

private def oldBoard215 : Fin 11 → Option (Fin 3) := ![none,none,none,none,none,none,none,some 0,some 1,some 2,none]
private theorem oldProof215 : AliceWinsFrom exampleGraph 3 .bob oldBoard215 := by
  apply AliceWinsFrom.bob _ (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 3), LegalMove exampleGraph oldBoard215 v c → (v=(0 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(0 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(1 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(1 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(2 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(2 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 3)) ∨ (v=(6 : Fin 11) ∧ c=(2 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 3)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 3)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update oldBoard215 (0 : Fin 11) (some (0 : Fin 3)) = oldBoard33 from funext (by decide +kernel)]
    exact oldProof33
  ·
    rw [show update oldBoard215 (0 : Fin 11) (some (1 : Fin 3)) = oldBoard67 from funext (by decide +kernel)]
    exact oldProof67
  ·
    rw [show update oldBoard215 (1 : Fin 11) (some (0 : Fin 3)) = oldBoard89 from funext (by decide +kernel)]
    exact oldProof89
  ·
    rw [show update oldBoard215 (1 : Fin 11) (some (1 : Fin 3)) = oldBoard111 from funext (by decide +kernel)]
    exact oldProof111
  ·
    rw [show update oldBoard215 (2 : Fin 11) (some (0 : Fin 3)) = oldBoard133 from funext (by decide +kernel)]
    exact oldProof133
  ·
    rw [show update oldBoard215 (2 : Fin 11) (some (1 : Fin 3)) = oldBoard155 from funext (by decide +kernel)]
    exact oldProof155
  ·
    rw [show update oldBoard215 (3 : Fin 11) (some (1 : Fin 3)) = oldBoard207 from funext (by decide +kernel)]
    exact oldProof207
  ·
    rw [show update oldBoard215 (4 : Fin 11) (some (0 : Fin 3)) = oldBoard208 from funext (by decide +kernel)]
    exact oldProof208
  ·
    rw [show update oldBoard215 (4 : Fin 11) (some (1 : Fin 3)) = oldBoard209 from funext (by decide +kernel)]
    exact oldProof209
  ·
    rw [show update oldBoard215 (5 : Fin 11) (some (0 : Fin 3)) = oldBoard210 from funext (by decide +kernel)]
    exact oldProof210
  ·
    rw [show update oldBoard215 (5 : Fin 11) (some (1 : Fin 3)) = oldBoard211 from funext (by decide +kernel)]
    exact oldProof211
  ·
    rw [show update oldBoard215 (6 : Fin 11) (some (2 : Fin 3)) = oldBoard212 from funext (by decide +kernel)]
    exact oldProof212
  ·
    rw [show update oldBoard215 (10 : Fin 11) (some (0 : Fin 3)) = oldBoard213 from funext (by decide +kernel)]
    exact oldProof213
  ·
    rw [show update oldBoard215 (10 : Fin 11) (some (1 : Fin 3)) = oldBoard214 from funext (by decide +kernel)]
    exact oldProof214
private def newBoard0 : Fin 11 → Option (Fin 4) := ![some 0,some 1,none,none,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof0 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard0 := by
  exact blocked_loss 4 (by decide +kernel) (by decide +kernel)

private def newBoard1 : Fin 11 → Option (Fin 4) := ![some 0,none,none,none,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof1 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard1 := by
  apply badBob 1 1 (by decide +kernel)
  rw [show update newBoard1 (1 : Fin 11) (some (1 : Fin 4)) = newBoard0 from funext (by decide +kernel)]
  exact newProof0

private def newBoard2 : Fin 11 → Option (Fin 4) := ![some 1,some 0,none,none,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof2 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard2 := by
  exact blocked_loss 4 (by decide +kernel) (by decide +kernel)

private def newBoard3 : Fin 11 → Option (Fin 4) := ![some 1,none,none,none,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof3 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard3 := by
  apply badBob 1 0 (by decide +kernel)
  rw [show update newBoard3 (1 : Fin 11) (some (0 : Fin 4)) = newBoard2 from funext (by decide +kernel)]
  exact newProof2

private def newBoard4 : Fin 11 → Option (Fin 4) := ![none,some 0,none,none,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof4 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard4 := by
  apply badBob 0 1 (by decide +kernel)
  rw [show update newBoard4 (0 : Fin 11) (some (1 : Fin 4)) = newBoard2 from funext (by decide +kernel)]
  exact newProof2

private def newBoard5 : Fin 11 → Option (Fin 4) := ![none,some 1,none,none,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof5 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard5 := by
  apply badBob 0 0 (by decide +kernel)
  rw [show update newBoard5 (0 : Fin 11) (some (0 : Fin 4)) = newBoard0 from funext (by decide +kernel)]
  exact newProof0

private def newBoard6 : Fin 11 → Option (Fin 4) := ![some 1,none,some 0,none,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof6 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard6 := by
  exact blocked_loss 5 (by decide +kernel) (by decide +kernel)

private def newBoard7 : Fin 11 → Option (Fin 4) := ![none,none,some 0,none,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof7 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard7 := by
  apply badBob 0 1 (by decide +kernel)
  rw [show update newBoard7 (0 : Fin 11) (some (1 : Fin 4)) = newBoard6 from funext (by decide +kernel)]
  exact newProof6

private def newBoard8 : Fin 11 → Option (Fin 4) := ![some 0,none,some 1,none,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof8 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard8 := by
  exact blocked_loss 5 (by decide +kernel) (by decide +kernel)

private def newBoard9 : Fin 11 → Option (Fin 4) := ![none,none,some 1,none,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof9 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard9 := by
  apply badBob 0 0 (by decide +kernel)
  rw [show update newBoard9 (0 : Fin 11) (some (0 : Fin 4)) = newBoard8 from funext (by decide +kernel)]
  exact newProof8

private def newBoard10 : Fin 11 → Option (Fin 4) := ![some 0,some 1,some 3,some 1,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof10 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard10 := by
  exact blocked_loss 4 (by decide +kernel) (by decide +kernel)

private def newBoard11 : Fin 11 → Option (Fin 4) := ![some 0,none,some 3,some 1,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof11 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard11 := by
  apply badBob 1 1 (by decide +kernel)
  rw [show update newBoard11 (1 : Fin 11) (some (1 : Fin 4)) = newBoard10 from funext (by decide +kernel)]
  exact newProof10

private def newBoard12 : Fin 11 → Option (Fin 4) := ![some 1,some 0,some 3,some 1,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof12 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard12 := by
  exact blocked_loss 4 (by decide +kernel) (by decide +kernel)

private def newBoard13 : Fin 11 → Option (Fin 4) := ![some 1,none,some 3,some 1,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof13 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard13 := by
  apply badBob 1 0 (by decide +kernel)
  rw [show update newBoard13 (1 : Fin 11) (some (0 : Fin 4)) = newBoard12 from funext (by decide +kernel)]
  exact newProof12

private def newBoard14 : Fin 11 → Option (Fin 4) := ![none,some 0,some 3,some 1,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof14 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard14 := by
  apply badBob 0 1 (by decide +kernel)
  rw [show update newBoard14 (0 : Fin 11) (some (1 : Fin 4)) = newBoard12 from funext (by decide +kernel)]
  exact newProof12

private def newBoard15 : Fin 11 → Option (Fin 4) := ![none,some 1,some 3,some 1,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof15 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard15 := by
  apply badBob 0 0 (by decide +kernel)
  rw [show update newBoard15 (0 : Fin 11) (some (0 : Fin 4)) = newBoard10 from funext (by decide +kernel)]
  exact newProof10

private def newBoard16 : Fin 11 → Option (Fin 4) := ![none,none,some 3,some 1,some 0,some 1,some 3,some 0,some 1,some 2,none]
private theorem newProof16 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard16 := by
  exact blocked_loss 0 (by decide +kernel) (by decide +kernel)

private def newBoard17 : Fin 11 → Option (Fin 4) := ![none,none,some 3,some 1,some 0,none,some 3,some 0,some 1,some 2,none]
private theorem newProof17 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard17 := by
  apply badBob 5 1 (by decide +kernel)
  rw [show update newBoard17 (5 : Fin 11) (some (1 : Fin 4)) = newBoard16 from funext (by decide +kernel)]
  exact newProof16

private def newBoard18 : Fin 11 → Option (Fin 4) := ![none,none,some 3,some 1,some 1,some 0,some 3,some 0,some 1,some 2,none]
private theorem newProof18 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard18 := by
  exact blocked_loss 0 (by decide +kernel) (by decide +kernel)

private def newBoard19 : Fin 11 → Option (Fin 4) := ![none,none,some 3,some 1,some 1,none,some 3,some 0,some 1,some 2,none]
private theorem newProof19 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard19 := by
  apply badBob 5 0 (by decide +kernel)
  rw [show update newBoard19 (5 : Fin 11) (some (0 : Fin 4)) = newBoard18 from funext (by decide +kernel)]
  exact newProof18

private def newBoard20 : Fin 11 → Option (Fin 4) := ![none,none,some 3,some 1,none,some 0,some 3,some 0,some 1,some 2,none]
private theorem newProof20 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard20 := by
  apply badBob 4 1 (by decide +kernel)
  rw [show update newBoard20 (4 : Fin 11) (some (1 : Fin 4)) = newBoard18 from funext (by decide +kernel)]
  exact newProof18

private def newBoard21 : Fin 11 → Option (Fin 4) := ![none,none,some 3,some 1,none,some 1,some 3,some 0,some 1,some 2,none]
private theorem newProof21 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard21 := by
  apply badBob 4 0 (by decide +kernel)
  rw [show update newBoard21 (4 : Fin 11) (some (0 : Fin 4)) = newBoard16 from funext (by decide +kernel)]
  exact newProof16

private def newBoard22 : Fin 11 → Option (Fin 4) := ![none,none,some 3,some 1,some 1,none,some 3,some 0,some 1,some 2,some 0]
private theorem newProof22 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard22 := by
  exact blocked_loss 0 (by decide +kernel) (by decide +kernel)

private def newBoard23 : Fin 11 → Option (Fin 4) := ![none,none,some 3,some 1,none,none,some 3,some 0,some 1,some 2,some 0]
private theorem newProof23 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard23 := by
  apply badBob 4 1 (by decide +kernel)
  rw [show update newBoard23 (4 : Fin 11) (some (1 : Fin 4)) = newBoard22 from funext (by decide +kernel)]
  exact newProof22

private def newBoard24 : Fin 11 → Option (Fin 4) := ![none,none,some 3,some 1,some 0,none,some 3,some 0,some 1,some 2,some 1]
private theorem newProof24 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard24 := by
  exact blocked_loss 0 (by decide +kernel) (by decide +kernel)

private def newBoard25 : Fin 11 → Option (Fin 4) := ![none,none,some 3,some 1,none,none,some 3,some 0,some 1,some 2,some 1]
private theorem newProof25 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard25 := by
  apply badBob 4 0 (by decide +kernel)
  rw [show update newBoard25 (4 : Fin 11) (some (0 : Fin 4)) = newBoard24 from funext (by decide +kernel)]
  exact newProof24

private def newBoard26 : Fin 11 → Option (Fin 4) := ![none,none,some 3,some 1,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof26 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard26 := by
  apply badAlice 0 (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 4), LegalMove exampleGraph newBoard26 v c → (v=(0 : Fin 11) ∧ c=(0 : Fin 4)) ∨ (v=(0 : Fin 11) ∧ c=(1 : Fin 4)) ∨ (v=(1 : Fin 11) ∧ c=(0 : Fin 4)) ∨ (v=(1 : Fin 11) ∧ c=(1 : Fin 4)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 4)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 4)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 4)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 4)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 4)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 4)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update newBoard26 (0 : Fin 11) (some (0 : Fin 4)) = newBoard11 from funext (by decide +kernel)]
    exact newProof11
  ·
    rw [show update newBoard26 (0 : Fin 11) (some (1 : Fin 4)) = newBoard13 from funext (by decide +kernel)]
    exact newProof13
  ·
    rw [show update newBoard26 (1 : Fin 11) (some (0 : Fin 4)) = newBoard14 from funext (by decide +kernel)]
    exact newProof14
  ·
    rw [show update newBoard26 (1 : Fin 11) (some (1 : Fin 4)) = newBoard15 from funext (by decide +kernel)]
    exact newProof15
  ·
    rw [show update newBoard26 (4 : Fin 11) (some (0 : Fin 4)) = newBoard17 from funext (by decide +kernel)]
    exact newProof17
  ·
    rw [show update newBoard26 (4 : Fin 11) (some (1 : Fin 4)) = newBoard19 from funext (by decide +kernel)]
    exact newProof19
  ·
    rw [show update newBoard26 (5 : Fin 11) (some (0 : Fin 4)) = newBoard20 from funext (by decide +kernel)]
    exact newProof20
  ·
    rw [show update newBoard26 (5 : Fin 11) (some (1 : Fin 4)) = newBoard21 from funext (by decide +kernel)]
    exact newProof21
  ·
    rw [show update newBoard26 (10 : Fin 11) (some (0 : Fin 4)) = newBoard23 from funext (by decide +kernel)]
    exact newProof23
  ·
    rw [show update newBoard26 (10 : Fin 11) (some (1 : Fin 4)) = newBoard25 from funext (by decide +kernel)]
    exact newProof25

private def newBoard27 : Fin 11 → Option (Fin 4) := ![none,none,some 3,none,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof27 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard27 := by
  apply badBob 3 1 (by decide +kernel)
  rw [show update newBoard27 (3 : Fin 11) (some (1 : Fin 4)) = newBoard26 from funext (by decide +kernel)]
  exact newProof26

private def newBoard28 : Fin 11 → Option (Fin 4) := ![none,none,none,some 1,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof28 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard28 := by
  apply badBob 2 3 (by decide +kernel)
  rw [show update newBoard28 (2 : Fin 11) (some (3 : Fin 4)) = newBoard26 from funext (by decide +kernel)]
  exact newProof26

private def newBoard29 : Fin 11 → Option (Fin 4) := ![none,none,none,none,some 0,some 1,some 3,some 0,some 1,some 2,none]
private theorem newProof29 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard29 := by
  exact blocked_loss 0 (by decide +kernel) (by decide +kernel)

private def newBoard30 : Fin 11 → Option (Fin 4) := ![none,none,none,none,some 0,none,some 3,some 0,some 1,some 2,none]
private theorem newProof30 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard30 := by
  apply badBob 5 1 (by decide +kernel)
  rw [show update newBoard30 (5 : Fin 11) (some (1 : Fin 4)) = newBoard29 from funext (by decide +kernel)]
  exact newProof29

private def newBoard31 : Fin 11 → Option (Fin 4) := ![none,none,none,none,some 1,some 0,some 3,some 0,some 1,some 2,none]
private theorem newProof31 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard31 := by
  exact blocked_loss 0 (by decide +kernel) (by decide +kernel)

private def newBoard32 : Fin 11 → Option (Fin 4) := ![none,none,none,none,some 1,none,some 3,some 0,some 1,some 2,none]
private theorem newProof32 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard32 := by
  apply badBob 5 0 (by decide +kernel)
  rw [show update newBoard32 (5 : Fin 11) (some (0 : Fin 4)) = newBoard31 from funext (by decide +kernel)]
  exact newProof31

private def newBoard33 : Fin 11 → Option (Fin 4) := ![none,none,none,none,none,some 0,some 3,some 0,some 1,some 2,none]
private theorem newProof33 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard33 := by
  apply badBob 4 1 (by decide +kernel)
  rw [show update newBoard33 (4 : Fin 11) (some (1 : Fin 4)) = newBoard31 from funext (by decide +kernel)]
  exact newProof31

private def newBoard34 : Fin 11 → Option (Fin 4) := ![none,none,none,none,none,some 1,some 3,some 0,some 1,some 2,none]
private theorem newProof34 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard34 := by
  apply badBob 4 0 (by decide +kernel)
  rw [show update newBoard34 (4 : Fin 11) (some (0 : Fin 4)) = newBoard29 from funext (by decide +kernel)]
  exact newProof29

private def newBoard35 : Fin 11 → Option (Fin 4) := ![none,none,none,none,some 1,none,some 3,some 0,some 1,some 2,some 0]
private theorem newProof35 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard35 := by
  exact blocked_loss 0 (by decide +kernel) (by decide +kernel)

private def newBoard36 : Fin 11 → Option (Fin 4) := ![none,none,none,none,none,none,some 3,some 0,some 1,some 2,some 0]
private theorem newProof36 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard36 := by
  apply badBob 4 1 (by decide +kernel)
  rw [show update newBoard36 (4 : Fin 11) (some (1 : Fin 4)) = newBoard35 from funext (by decide +kernel)]
  exact newProof35

private def newBoard37 : Fin 11 → Option (Fin 4) := ![none,none,none,none,some 0,none,some 3,some 0,some 1,some 2,some 1]
private theorem newProof37 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard37 := by
  exact blocked_loss 0 (by decide +kernel) (by decide +kernel)

private def newBoard38 : Fin 11 → Option (Fin 4) := ![none,none,none,none,none,none,some 3,some 0,some 1,some 2,some 1]
private theorem newProof38 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard38 := by
  apply badBob 4 0 (by decide +kernel)
  rw [show update newBoard38 (4 : Fin 11) (some (0 : Fin 4)) = newBoard37 from funext (by decide +kernel)]
  exact newProof37

private def newBoard39 : Fin 11 → Option (Fin 4) := ![some 0,some 1,none,some 1,none,none,some 3,some 0,some 1,some 2,some 3]
private theorem newProof39 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard39 := by
  exact blocked_loss 4 (by decide +kernel) (by decide +kernel)

private def newBoard40 : Fin 11 → Option (Fin 4) := ![some 0,none,none,some 1,none,none,some 3,some 0,some 1,some 2,some 3]
private theorem newProof40 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard40 := by
  apply badBob 1 1 (by decide +kernel)
  rw [show update newBoard40 (1 : Fin 11) (some (1 : Fin 4)) = newBoard39 from funext (by decide +kernel)]
  exact newProof39

private def newBoard41 : Fin 11 → Option (Fin 4) := ![some 1,some 0,none,some 1,none,none,some 3,some 0,some 1,some 2,some 3]
private theorem newProof41 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard41 := by
  exact blocked_loss 4 (by decide +kernel) (by decide +kernel)

private def newBoard42 : Fin 11 → Option (Fin 4) := ![some 1,none,none,some 1,none,none,some 3,some 0,some 1,some 2,some 3]
private theorem newProof42 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard42 := by
  apply badBob 1 0 (by decide +kernel)
  rw [show update newBoard42 (1 : Fin 11) (some (0 : Fin 4)) = newBoard41 from funext (by decide +kernel)]
  exact newProof41

private def newBoard43 : Fin 11 → Option (Fin 4) := ![none,some 0,none,some 1,none,none,some 3,some 0,some 1,some 2,some 3]
private theorem newProof43 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard43 := by
  apply badBob 0 1 (by decide +kernel)
  rw [show update newBoard43 (0 : Fin 11) (some (1 : Fin 4)) = newBoard41 from funext (by decide +kernel)]
  exact newProof41

private def newBoard44 : Fin 11 → Option (Fin 4) := ![none,some 1,none,some 1,none,none,some 3,some 0,some 1,some 2,some 3]
private theorem newProof44 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard44 := by
  apply badBob 0 0 (by decide +kernel)
  rw [show update newBoard44 (0 : Fin 11) (some (0 : Fin 4)) = newBoard39 from funext (by decide +kernel)]
  exact newProof39

private def newBoard45 : Fin 11 → Option (Fin 4) := ![some 1,none,some 0,some 1,none,none,some 3,some 0,some 1,some 2,some 3]
private theorem newProof45 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard45 := by
  exact blocked_loss 5 (by decide +kernel) (by decide +kernel)

private def newBoard46 : Fin 11 → Option (Fin 4) := ![none,none,some 0,some 1,none,none,some 3,some 0,some 1,some 2,some 3]
private theorem newProof46 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard46 := by
  apply badBob 0 1 (by decide +kernel)
  rw [show update newBoard46 (0 : Fin 11) (some (1 : Fin 4)) = newBoard45 from funext (by decide +kernel)]
  exact newProof45

private def newBoard47 : Fin 11 → Option (Fin 4) := ![some 0,none,some 1,some 1,none,none,some 3,some 0,some 1,some 2,some 3]
private theorem newProof47 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard47 := by
  exact blocked_loss 5 (by decide +kernel) (by decide +kernel)

private def newBoard48 : Fin 11 → Option (Fin 4) := ![none,none,some 1,some 1,none,none,some 3,some 0,some 1,some 2,some 3]
private theorem newProof48 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard48 := by
  apply badBob 0 0 (by decide +kernel)
  rw [show update newBoard48 (0 : Fin 11) (some (0 : Fin 4)) = newBoard47 from funext (by decide +kernel)]
  exact newProof47

private def newBoard49 : Fin 11 → Option (Fin 4) := ![none,none,none,some 1,some 0,some 1,some 3,some 0,some 1,some 2,some 3]
private theorem newProof49 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard49 := by
  exact blocked_loss 0 (by decide +kernel) (by decide +kernel)

private def newBoard50 : Fin 11 → Option (Fin 4) := ![none,none,none,some 1,some 0,none,some 3,some 0,some 1,some 2,some 3]
private theorem newProof50 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard50 := by
  apply badBob 5 1 (by decide +kernel)
  rw [show update newBoard50 (5 : Fin 11) (some (1 : Fin 4)) = newBoard49 from funext (by decide +kernel)]
  exact newProof49

private def newBoard51 : Fin 11 → Option (Fin 4) := ![none,none,none,some 1,some 1,some 0,some 3,some 0,some 1,some 2,some 3]
private theorem newProof51 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard51 := by
  exact blocked_loss 0 (by decide +kernel) (by decide +kernel)

private def newBoard52 : Fin 11 → Option (Fin 4) := ![none,none,none,some 1,some 1,none,some 3,some 0,some 1,some 2,some 3]
private theorem newProof52 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard52 := by
  apply badBob 5 0 (by decide +kernel)
  rw [show update newBoard52 (5 : Fin 11) (some (0 : Fin 4)) = newBoard51 from funext (by decide +kernel)]
  exact newProof51

private def newBoard53 : Fin 11 → Option (Fin 4) := ![none,none,none,some 1,none,some 0,some 3,some 0,some 1,some 2,some 3]
private theorem newProof53 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard53 := by
  apply badBob 4 1 (by decide +kernel)
  rw [show update newBoard53 (4 : Fin 11) (some (1 : Fin 4)) = newBoard51 from funext (by decide +kernel)]
  exact newProof51

private def newBoard54 : Fin 11 → Option (Fin 4) := ![none,none,none,some 1,none,some 1,some 3,some 0,some 1,some 2,some 3]
private theorem newProof54 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard54 := by
  apply badBob 4 0 (by decide +kernel)
  rw [show update newBoard54 (4 : Fin 11) (some (0 : Fin 4)) = newBoard49 from funext (by decide +kernel)]
  exact newProof49

private def newBoard55 : Fin 11 → Option (Fin 4) := ![none,none,none,some 1,none,none,some 3,some 0,some 1,some 2,some 3]
private theorem newProof55 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard55 := by
  apply badAlice 0 (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 4), LegalMove exampleGraph newBoard55 v c → (v=(0 : Fin 11) ∧ c=(0 : Fin 4)) ∨ (v=(0 : Fin 11) ∧ c=(1 : Fin 4)) ∨ (v=(1 : Fin 11) ∧ c=(0 : Fin 4)) ∨ (v=(1 : Fin 11) ∧ c=(1 : Fin 4)) ∨ (v=(2 : Fin 11) ∧ c=(0 : Fin 4)) ∨ (v=(2 : Fin 11) ∧ c=(1 : Fin 4)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 4)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 4)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 4)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 4)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update newBoard55 (0 : Fin 11) (some (0 : Fin 4)) = newBoard40 from funext (by decide +kernel)]
    exact newProof40
  ·
    rw [show update newBoard55 (0 : Fin 11) (some (1 : Fin 4)) = newBoard42 from funext (by decide +kernel)]
    exact newProof42
  ·
    rw [show update newBoard55 (1 : Fin 11) (some (0 : Fin 4)) = newBoard43 from funext (by decide +kernel)]
    exact newProof43
  ·
    rw [show update newBoard55 (1 : Fin 11) (some (1 : Fin 4)) = newBoard44 from funext (by decide +kernel)]
    exact newProof44
  ·
    rw [show update newBoard55 (2 : Fin 11) (some (0 : Fin 4)) = newBoard46 from funext (by decide +kernel)]
    exact newProof46
  ·
    rw [show update newBoard55 (2 : Fin 11) (some (1 : Fin 4)) = newBoard48 from funext (by decide +kernel)]
    exact newProof48
  ·
    rw [show update newBoard55 (4 : Fin 11) (some (0 : Fin 4)) = newBoard50 from funext (by decide +kernel)]
    exact newProof50
  ·
    rw [show update newBoard55 (4 : Fin 11) (some (1 : Fin 4)) = newBoard52 from funext (by decide +kernel)]
    exact newProof52
  ·
    rw [show update newBoard55 (5 : Fin 11) (some (0 : Fin 4)) = newBoard53 from funext (by decide +kernel)]
    exact newProof53
  ·
    rw [show update newBoard55 (5 : Fin 11) (some (1 : Fin 4)) = newBoard54 from funext (by decide +kernel)]
    exact newProof54

private def newBoard56 : Fin 11 → Option (Fin 4) := ![none,none,none,none,none,none,some 3,some 0,some 1,some 2,some 3]
private theorem newProof56 : ¬ AliceWinsFrom exampleGraph 4 .bob newBoard56 := by
  apply badBob 3 1 (by decide +kernel)
  rw [show update newBoard56 (3 : Fin 11) (some (1 : Fin 4)) = newBoard55 from funext (by decide +kernel)]
  exact newProof55

private def newBoard57 : Fin 11 → Option (Fin 4) := ![none,none,none,none,none,none,some 3,some 0,some 1,some 2,none]
private theorem newProof57 : ¬ AliceWinsFrom exampleGraph 4 .alice newBoard57 := by
  apply badAlice 0 (by decide +kernel)
  intro v c legal
  have classify : ∀ (v : Fin 11) (c : Fin 4), LegalMove exampleGraph newBoard57 v c → (v=(0 : Fin 11) ∧ c=(0 : Fin 4)) ∨ (v=(0 : Fin 11) ∧ c=(1 : Fin 4)) ∨ (v=(1 : Fin 11) ∧ c=(0 : Fin 4)) ∨ (v=(1 : Fin 11) ∧ c=(1 : Fin 4)) ∨ (v=(2 : Fin 11) ∧ c=(0 : Fin 4)) ∨ (v=(2 : Fin 11) ∧ c=(1 : Fin 4)) ∨ (v=(2 : Fin 11) ∧ c=(3 : Fin 4)) ∨ (v=(3 : Fin 11) ∧ c=(1 : Fin 4)) ∨ (v=(4 : Fin 11) ∧ c=(0 : Fin 4)) ∨ (v=(4 : Fin 11) ∧ c=(1 : Fin 4)) ∨ (v=(5 : Fin 11) ∧ c=(0 : Fin 4)) ∨ (v=(5 : Fin 11) ∧ c=(1 : Fin 4)) ∨ (v=(10 : Fin 11) ∧ c=(0 : Fin 4)) ∨ (v=(10 : Fin 11) ∧ c=(1 : Fin 4)) ∨ (v=(10 : Fin 11) ∧ c=(3 : Fin 4)) := by decide +kernel
  rcases classify v c legal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    rw [show update newBoard57 (0 : Fin 11) (some (0 : Fin 4)) = newBoard1 from funext (by decide +kernel)]
    exact newProof1
  ·
    rw [show update newBoard57 (0 : Fin 11) (some (1 : Fin 4)) = newBoard3 from funext (by decide +kernel)]
    exact newProof3
  ·
    rw [show update newBoard57 (1 : Fin 11) (some (0 : Fin 4)) = newBoard4 from funext (by decide +kernel)]
    exact newProof4
  ·
    rw [show update newBoard57 (1 : Fin 11) (some (1 : Fin 4)) = newBoard5 from funext (by decide +kernel)]
    exact newProof5
  ·
    rw [show update newBoard57 (2 : Fin 11) (some (0 : Fin 4)) = newBoard7 from funext (by decide +kernel)]
    exact newProof7
  ·
    rw [show update newBoard57 (2 : Fin 11) (some (1 : Fin 4)) = newBoard9 from funext (by decide +kernel)]
    exact newProof9
  ·
    rw [show update newBoard57 (2 : Fin 11) (some (3 : Fin 4)) = newBoard27 from funext (by decide +kernel)]
    exact newProof27
  ·
    rw [show update newBoard57 (3 : Fin 11) (some (1 : Fin 4)) = newBoard28 from funext (by decide +kernel)]
    exact newProof28
  ·
    rw [show update newBoard57 (4 : Fin 11) (some (0 : Fin 4)) = newBoard30 from funext (by decide +kernel)]
    exact newProof30
  ·
    rw [show update newBoard57 (4 : Fin 11) (some (1 : Fin 4)) = newBoard32 from funext (by decide +kernel)]
    exact newProof32
  ·
    rw [show update newBoard57 (5 : Fin 11) (some (0 : Fin 4)) = newBoard33 from funext (by decide +kernel)]
    exact newProof33
  ·
    rw [show update newBoard57 (5 : Fin 11) (some (1 : Fin 4)) = newBoard34 from funext (by decide +kernel)]
    exact newProof34
  ·
    rw [show update newBoard57 (10 : Fin 11) (some (0 : Fin 4)) = newBoard36 from funext (by decide +kernel)]
    exact newProof36
  ·
    rw [show update newBoard57 (10 : Fin 11) (some (1 : Fin 4)) = newBoard38 from funext (by decide +kernel)]
    exact newProof38
  ·
    rw [show update newBoard57 (10 : Fin 11) (some (3 : Fin 4)) = newBoard56 from funext (by decide +kernel)]
    exact newProof56
private def colorsUp : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
private theorem newLoss : ¬ AliceWinsFrom exampleGraph 4 .alice (update (Option.map colorsUp ∘ oldBoard215) 6 (some 3)) := by
  rw [show update (Option.map colorsUp ∘ oldBoard215) 6 (some 3) = newBoard57 from funext (by decide +kernel)]
  exact newProof57

private theorem notMultipartite : ¬ ∃ part : Fin 11 → Fin 11,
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
  ⟨exampleGraph, oldBoard215, colorsUp, 6, 3, notMultipartite, by decide +kernel,
    by decide +kernel, by decide, lastColor, by decide +kernel, oldProof215, newLoss⟩

end VertexColoringSearch

#print axioms VertexColoringSearch.eight_blank_witness


