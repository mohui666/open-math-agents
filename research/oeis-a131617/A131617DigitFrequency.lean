import Proofs.A131617DecimalLift

/-! Exact repeated differences of powers of three on decimal exponent progressions. -/
namespace A131617DigitFrequency

/-- Apply forward differences with the given positive or zero shifts. -/
def difference (f : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], n => f n
  | h::hs, n => difference f hs (n+h) - difference f hs n

def factors (A : ℕ) (hs : List ℕ) : ℕ := (hs.map (fun h => A^h-1)).prod

theorem exponential_difference (A x : ℕ) (ha : 0 < A) (hs : List ℕ) (n : ℕ) :
    difference (fun i => x*A^i) hs n = x*A^n*factors A hs := by
  induction hs generalizing n with
  | nil => simp [difference,factors]
  | cons h hs ih =>
    obtain ⟨u,hu⟩ : ∃ u, A^h=1+u := ⟨A^h-1,by have := Nat.pow_pos ha (n:=h);omega⟩
    simp only [difference,ih,factors,List.map_cons,List.prod_cons,pow_add,hu,Nat.add_sub_cancel_left]
    change x*(A^n*(1+u))*(factors A hs)-x*A^n*factors A hs = _
    rw [show x*(A^n*(1+u))*(factors A hs)=x*A^n*factors A hs+x*A^n*(u*factors A hs) by ring]
    simp [factors]

theorem leading_product (D c : ℕ) (hs : List ℕ) :
    ∃ z, factors (1+D*c) hs = D^hs.length*(c^hs.length*hs.prod+D*z) := by
  induction hs with
  | nil => exact ⟨0,by simp [factors]⟩
  | cons h hs ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨v,hv⟩ := A131617SparseExponents.linear (D*c) h
    have first : (1+D*c)^h-1 = D*(h*c+D*c^2*v) := by
      rw [hv,show 1+h*(D*c)+(D*c)^2*v=1+D*(h*c+D*c^2*v) by ring,Nat.add_sub_cancel_left]
    refine ⟨h*c*z+c^2*v*(c^hs.length*hs.prod+D*z),?_⟩
    change ((1+D*c)^h-1)*factors (1+D*c) hs = _
    rw [first,hz,List.length_cons,List.prod_cons,pow_succ,pow_succ]
    ring

/-- One more difference has a constant leading term, uniformly in the initial index. -/
theorem constant_step (D c x n : ℕ) (hs : List ℕ) :
    ∃ z, difference (fun i => x*(1+D*c)^i) (1::hs) n =
      D^(hs.length+1)*(x*c^(hs.length+1)*hs.prod+D*z) := by
  have ep := exponential_difference (1+D*c) x (by omega) (1::hs) n
  obtain ⟨z,hz⟩ := leading_product D c (1::hs)
  obtain ⟨v,hv⟩ := A131617SparseExponents.linear (D*c) n
  let u := n*c+D*c^2*v
  have hn : (1+D*c)^n=1+D*u := by rw [hv];dsimp [u];ring
  simp only [List.length_cons,List.prod_cons,Nat.one_mul] at hz
  refine ⟨x*z+x*u*(c^(hs.length+1)*hs.prod+D*z),?_⟩
  rw [ep,hz,hn]
  ring

/-- The modular slope after differencing the 3^k sequence along a decimal progression. -/
theorem decimal_difference (w k n : ℕ) (hs : List ℕ) :
    ∃ c, c.Coprime 10 ∧
      let D := 10000*10^w
      difference (fun j => 3^(k+(500*10^w)*j)) (1::hs) n ≡
        D^(hs.length+1)*(3^k*c^(hs.length+1)*hs.prod) [MOD D^(hs.length+2)] := by
  obtain ⟨u,base⟩ := A131617DecimalLift.unit_expansion w
  let c := 1+10*u
  let D := 10000*10^w
  change (3^500)^(10^w)=1+D*c at base
  have seq : (fun j : ℕ => 3^(k+(500*10^w)*j)) = (fun j : ℕ => 3^k*(1+D*c)^j) := by
    funext j
    rw [pow_add,pow_mul,pow_mul,base]
  refine ⟨c,(Nat.coprime_add_mul_left_left 1 10 u).2 (by decide),?_⟩
  change difference _ (1::hs) n ≡ D^(hs.length+1)*(3^k*c^(hs.length+1)*hs.prod) [MOD D^(hs.length+2)]
  obtain ⟨z,hz⟩ := constant_step D c (3^k) n hs
  rw [seq,hz,Nat.mul_add,show D^(hs.length+1)*(D*z)=D^(hs.length+2)*z by
    rw [show hs.length+2=(hs.length+1)+1 by omega,pow_succ D (hs.length+1)]; ring]
  exact Nat.add_mul_mod_self_left _ _ _

end A131617DigitFrequency
