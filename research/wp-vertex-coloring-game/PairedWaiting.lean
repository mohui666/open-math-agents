import GameDecision

namespace SharedWaiting
open OMA.S_wp_vertex_coloring_game Function

/-- Either player can consume one shared waiting move in place of an ordinary move. -/
def withPass (ordinary : ℕ → Player → Prop) : ℕ → Player → Prop
  | 0, who => ordinary 0 who
  | p+1, .alice => ordinary (p+1) .alice ∨ withPass ordinary p .bob
  | p+1, .bob => ordinary (p+1) .bob ∧ withPass ordinary p .alice

private theorem withPass_pair (ordinary : ℕ → Player → Prop)
    (h : ∀ p who, ordinary (p+2) who ↔ ordinary p who) :
    ∀ p who, withPass ordinary (p+2) who ↔ withPass ordinary p who := by
  intro p
  induction p with
  | zero =>
    intro who
    cases who <;> simp only [withPass, h 0] <;> tauto
  | succ p ih =>
    intro who
    cases who with
    | alice => exact or_congr (h (p+1) .alice) (ih .bob)
    | bob => exact and_congr (h (p+1) .bob) (ih .alice)

variable {n k : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Outcome after adding a shared pool of waiting moves to the registered coloring
game. A complete core wins for Alice because all remaining waits can be filled. -/
def wins : ℕ → ℕ → Player → (Fin n → Option (Fin k)) → Prop
  | 0, _, _, s => ∀ v, ∃ c, s v = some c
  | fuel+1, p, turn, s => (∀ v, ∃ c, s v = some c) ∨
    (NoBlockedVertex G s ∧ withPass (fun q who => match who with
      | .alice => ∃ v c, LegalMove G s v c ∧ wins fuel q .bob (update s v (some c))
      | .bob => ∀ v c, LegalMove G s v c → wins fuel q .alice (update s v (some c))) p turn)

/-- Two shared waiting moves preserve the outcome at every position, with either player
to move and with any number of waiting moves already available. -/
theorem pair (fuel p : ℕ) (who : Player) (s : Fin n → Option (Fin k)) :
    wins G fuel (p+2) who s ↔ wins G fuel p who s := by
  induction fuel generalizing p who s with
  | zero => rfl
  | succ fuel ih =>
    simp only [wins]
    apply or_congr Iff.rfl
    apply and_congr Iff.rfl
    apply withPass_pair
    intro q turn
    cases turn <;> simp only [ih]

/-- With no waits the augmented game agrees with the original inductive predicate. -/
theorem zero_wait (fuel : ℕ) (who : Player) (s : Fin n → Option (Fin k))
    (bound : VertexColoringSearch.vacancies s ≤ fuel) :
    wins G fuel 0 who s ↔ AliceWinsFrom G k who s := by
  apply Iff.trans _ (VertexColoringSearch.decideWin_correct G fuel who s bound)
  clear bound
  induction fuel generalizing who s with
  | zero =>
    change (∀ v, ∃ c, s v = some c) ↔ decide (∀ v, ∃ c, s v = some c) = true
    simp
  | succ fuel ih =>
    cases who <;>
      simp only [wins, withPass, VertexColoringSearch.decideWin, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, ih] <;> rfl

theorem even_wait (fuel m : ℕ) (who : Player) (s : Fin n → Option (Fin k))
    (bound : VertexColoringSearch.vacancies s ≤ fuel) :
    wins G fuel (2*m) who s ↔ AliceWinsFrom G k who s := by
  induction m with
  | zero => exact zero_wait G fuel who s bound
  | succ m ih =>
    rw [Nat.mul_succ]
    exact (pair G fuel (2*m) who s).trans ih

end SharedWaiting

#print axioms SharedWaiting.even_wait
