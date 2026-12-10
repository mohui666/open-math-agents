import Init.Omega

/-! A partial result for Left to Solve oeis-a370394.R1.H1.R1.H3.
    The remaining class modulo 13122 is 8649. This file is self-contained. -/
namespace A370394Partial

def f (n : Nat) : Nat := if n % 2 = 1 then 5 * n + 1 else n / 3

def iterate : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => f (iterate k n)

theorem descend_4275 (q : Nat) : iterate 15 (13122*q+4275) < 13122*q+4275 := by
  have h1 : f (13122*q+4275) = 65610*q+21376 := by
    unfold f
    rw [if_pos (by omega)]
    omega
  have h2 : f (65610*q+21376) = 21870*q+7125 := by
    unfold f
    rw [if_neg (by omega)]
    omega
  have h3 : f (21870*q+7125) = 109350*q+35626 := by
    unfold f
    rw [if_pos (by omega)]
    omega
  have h4 : f (109350*q+35626) = 36450*q+11875 := by
    unfold f
    rw [if_neg (by omega)]
    omega
  have h5 : f (36450*q+11875) = 182250*q+59376 := by
    unfold f
    rw [if_pos (by omega)]
    omega
  have h6 : f (182250*q+59376) = 60750*q+19792 := by
    unfold f
    rw [if_neg (by omega)]
    omega
  have h7 : f (60750*q+19792) = 20250*q+6597 := by
    unfold f
    rw [if_neg (by omega)]
    omega
  have h8 : f (20250*q+6597) = 101250*q+32986 := by
    unfold f
    rw [if_pos (by omega)]
    omega
  have h9 : f (101250*q+32986) = 33750*q+10995 := by
    unfold f
    rw [if_neg (by omega)]
    omega
  have h10 : f (33750*q+10995) = 168750*q+54976 := by
    unfold f
    rw [if_pos (by omega)]
    omega
  have h11 : f (168750*q+54976) = 56250*q+18325 := by
    unfold f
    rw [if_neg (by omega)]
    omega
  have h12 : f (56250*q+18325) = 281250*q+91626 := by
    unfold f
    rw [if_pos (by omega)]
    omega
  have h13 : f (281250*q+91626) = 93750*q+30542 := by
    unfold f
    rw [if_neg (by omega)]
    omega
  have h14 : f (93750*q+30542) = 31250*q+10180 := by
    unfold f
    rw [if_neg (by omega)]
    omega
  simp only [iterate]
  rw [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
  unfold f
  rw [if_neg (by omega)]
  omega

theorem descend_13023 (q : Nat) : iterate 15 (13122*q+13023) < 13122*q+13023 := by
  have h1 : f (13122*q+13023) = 65610*q+65116 := by
    unfold f
    rw [if_pos (by omega)]
    omega
  have h2 : f (65610*q+65116) = 21870*q+21705 := by
    unfold f
    rw [if_neg (by omega)]
    omega
  have h3 : f (21870*q+21705) = 109350*q+108526 := by
    unfold f
    rw [if_pos (by omega)]
    omega
  have h4 : f (109350*q+108526) = 36450*q+36175 := by
    unfold f
    rw [if_neg (by omega)]
    omega
  have h5 : f (36450*q+36175) = 182250*q+180876 := by
    unfold f
    rw [if_pos (by omega)]
    omega
  have h6 : f (182250*q+180876) = 60750*q+60292 := by
    unfold f
    rw [if_neg (by omega)]
    omega
  have h7 : f (60750*q+60292) = 20250*q+20097 := by
    unfold f
    rw [if_neg (by omega)]
    omega
  have h8 : f (20250*q+20097) = 101250*q+100486 := by
    unfold f
    rw [if_pos (by omega)]
    omega
  have h9 : f (101250*q+100486) = 33750*q+33495 := by
    unfold f
    rw [if_neg (by omega)]
    omega
  have h10 : f (33750*q+33495) = 168750*q+167476 := by
    unfold f
    rw [if_pos (by omega)]
    omega
  have h11 : f (168750*q+167476) = 56250*q+55825 := by
    unfold f
    rw [if_neg (by omega)]
    omega
  have h12 : f (56250*q+55825) = 281250*q+279126 := by
    unfold f
    rw [if_pos (by omega)]
    omega
  have h13 : f (281250*q+279126) = 93750*q+93042 := by
    unfold f
    rw [if_neg (by omega)]
    omega
  have h14 : f (93750*q+93042) = 31250*q+31014 := by
    unfold f
    rw [if_neg (by omega)]
    omega
  simp only [iterate]
  rw [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
  unfold f
  rw [if_neg (by omega)]
  omega


theorem partial_H3 (n : Nat) (h : n % 13122 = 4275 ∨ n % 13122 = 13023) :
    ∃ k : Nat, iterate k n < n := by
  refine ⟨15, ?_⟩
  rcases h with h | h
  · have e : 13122 * (n / 13122) + 4275 = n := by omega
    simpa only [e] using descend_4275 (n / 13122)
  · have e : 13122 * (n / 13122) + 13023 = n := by omega
    simpa only [e] using descend_13023 (n / 13122)

/-- Exactly the single unresolved refinement of the official residue remains. -/
theorem split_official_residue (n : Nat) (h : n % 4374 = 4275) :
    n % 13122 = 8649 ∨ ∃ k : Nat, iterate k n < n := by
  by_cases h' : n % 13122 = 8649
  · exact Or.inl h'
  · exact Or.inr (partial_H3 n (by omega))

#print axioms split_official_residue
end A370394Partial
