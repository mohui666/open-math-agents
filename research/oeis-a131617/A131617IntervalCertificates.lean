import Proofs.A131617SparseExponents

/-! Kernel checks of the zero-based rightmost five in selected powers.
The repeated-squaring proof is adapted from A131617IntervalOne. -/
namespace A131617IntervalCertificates
open A131617SparseExponents

private def modular (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 1%m
  | f+1,b,e =>
    if e=0 then 1%m else
      strictNat ((b*b)%m) fun t => strictNat (modular m f t (e/2)) fun z =>
        if e%2=1 then (z*b)%m else z

private theorem modular_spec (m f b e : ℕ) (h : e<2^f) : modular m f b e = b^e%m := by
  induction f generalizing b e with
  | zero =>
    have : e=0 := by simpa using h
    subst e;simp [modular]
  | succ f ih =>
    have he : e/2 < 2^f := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    simp only [modular,strict_eq]
    by_cases z : e=0
    · simp [z]
    rw [if_neg z,ih _ _ he]
    have lift : ((b*b)%m)^(e/2) ≡ (b*b)^(e/2) [MOD m] :=
      (Nat.mod_modEq _ _).pow _
    by_cases parity : e%2=1
    · rw [if_pos parity]
      have ev : 2*(e/2)+1=e := by omega
      have useful : ((((b*b)%m)^(e/2))%m)*b ≡ (b*b)^(e/2)*b [MOD m] :=
        ((Nat.mod_modEq _ _).trans lift).mul_right b
      rw [show (b*b)^(e/2)*b=b^e by rw [←pow_two,←pow_mul,←pow_succ,ev]] at useful
      exact useful
    · rw [if_neg parity]
      have ev : 2*(e/2)=e := by omega
      rw [←pow_two,←pow_mul,ev] at lift
      simpa only [Nat.ModEq,pow_two] using lift


/-- Position p contains a five and every lower position omits it. -/
def Rightmost (k p : ℕ) : Prop :=
  3^k/10^p%10=5 ∧ 5 ∉ Nat.digits 10 (3^k%10^p)

private def check (k p : ℕ) : Bool :=
  decide (k<2^64) && strictNat (modular (10^(p+1)) 64 3 k) (fun y =>
    decide (y/10^p%10=5 ∧ 5 ∉ Nat.digits 10 (y%10^p)))

theorem check_sound (k p : ℕ) (h : check k p=true) : Rightmost k p := by
  rw [check,Bool.and_eq_true,strict_eq] at h
  obtain ⟨bound,digits⟩ := h
  have e := of_decide_eq_true digits
  rw [modular_spec _ _ _ _ (of_decide_eq_true bound),position_mod _ _ _ (Nat.lt_succ_self p),
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (Nat.le_succ p))] at e
  exact e

/-- Deepest witness in each billion-exponent interval above fifty billion. -/
def firstBatch : List (ℕ × ℕ) := [
  (50656167342, 207), (51362329205, 201), (52390767823, 197),
  (53303630226, 191), (54393431335, 216), (55095918985, 186),
  (56325343126, 194), (57147367950, 233), (58759611704, 184),
  (59663776753, 200), (60315985649, 186), (61893284012, 224),
  (62785121560, 222), (63526791074, 223), (64572106461, 205),
  (65682008140, 206), (66753199180, 203), (67213547322, 199),
  (68338346285, 200), (69590071828, 199), (70958850065, 237),
  (71066396591, 197), (72215377769, 194), (73428443441, 205),
  (74566845225, 209), (75304258278, 189), (76991263154, 197),
  (77680822092, 215), (78920335707, 233), (79151481139, 193),
  (80017505558, 211), (81143198643, 211), (82284612074, 196),
  (83210547728, 186), (84224019354, 188), (85485546940, 202),
  (86622029726, 187), (87867823282, 198), (88532724244, 194),
  (89381467258, 205), (90558343205, 199), (91378425344, 213),
  (92019749723, 186), (93304797632, 185), (94173046165, 245),
  (95028918195, 213), (96394721065, 200), (97966920612, 195),
  (98743811099, 192), (99359053345, 207)]

private theorem first_checks : firstBatch.all (fun t => check t.1 t.2)=true := by decide +kernel

theorem first_witnesses (k p : ℕ) (h : (k,p) ∈ firstBatch) : Rightmost k p := by
  apply check_sound
  have all := first_checks
  rw [List.all_eq_true] at all
  exact all _ h

/-- The deepest rightmost five between 50 and 100 billion, as located by the two scans. -/
theorem first_record : Rightmost 94173046165 245 :=
  first_witnesses _ _ (by decide +kernel)

end A131617IntervalCertificates
