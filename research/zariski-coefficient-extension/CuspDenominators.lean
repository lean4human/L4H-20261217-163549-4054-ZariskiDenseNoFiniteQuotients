import Mathlib

open Matrix Matrix.SpecialLinearGroup

namespace McKaySerre

/-- Stability under a reduced rational dilation divides each parameter by
the denominator, and hence by every power of the denominator. -/
theorem div_pow_mem_of_dilation (A : AddSubgroup ℚ) {a b : ℕ}
    (coprime : a.Coprime b) (b_ne_zero : b ≠ 0)
    (stable : ∀ x ∈ A, (a : ℚ) / b * x ∈ A)
    {m : ℚ} (hm : m ∈ A) (n : ℕ) : m / (b : ℚ) ^ n ∈ A := by
  have bezout_int : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
    simpa only [coprime.gcd_eq_one, Nat.cast_one] using (Nat.gcd_eq_gcd_ab a b).symm
  have bezout : (a : ℚ) * (Nat.gcdA a b : ℚ) + (b : ℚ) * (Nat.gcdB a b : ℚ) = 1 := by
    exact_mod_cast bezout_int
  have hb : (b : ℚ) ≠ 0 := by exact_mod_cast b_ne_zero
  have divide (x : ℚ) (hx : x ∈ A) : x / b ∈ A := by
    have mem := A.add_mem (A.zsmul_mem (stable x hx) (Nat.gcdA a b))
      (A.zsmul_mem hx (Nat.gcdB a b))
    convert mem using 1
    simp only [zsmul_eq_mul]
    calc
      x / (b : ℚ) = ((a : ℚ) * (Nat.gcdA a b : ℚ) +
          (b : ℚ) * (Nat.gcdB a b : ℚ)) * x / b := by rw [bezout, one_mul]
      _ = (Nat.gcdA a b : ℚ) * ((a : ℚ) / b * x) + (Nat.gcdB a b : ℚ) * x := by
        field_simp
  induction n with
  | zero => simpa
  | succ n ih =>
      rw [pow_succ, ← div_div]
      exact divide _ ih

/-- Every power of any positive divisor of the reduced denominator can
also be cleared inside the additive subgroup. -/
theorem div_divisor_pow_mem_of_dilation (A : AddSubgroup ℚ) {a b p : ℕ}
    (coprime : a.Coprime b) (b_ne_zero : b ≠ 0) (p_dvd : p ∣ b)
    (stable : ∀ x ∈ A, (a : ℚ) / b * x ∈ A)
    {m : ℚ} (hm : m ∈ A) (n : ℕ) : m / (p : ℚ) ^ n ∈ A := by
  obtain ⟨c, hc⟩ := p_dvd
  have hp : p ≠ 0 := by
    intro h
    exact b_ne_zero (by simpa [h] using hc)
  have hc_ne_zero : c ≠ 0 := by
    intro h
    exact b_ne_zero (by simpa [h] using hc)
  have mem := A.zsmul_mem (div_pow_mem_of_dilation A coprime b_ne_zero stable hm n) ((c : ℤ) ^ n)
  convert mem using 1
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc_ne_zero
  rw [zsmul_eq_mul, hc, Nat.cast_mul, mul_pow]
  push_cast
  field_simp [hp', hc']

abbrev SL2 := SpecialLinearGroup (Fin 2) ℚ

def upper (x : ℚ) : SL2 := transvection (zero_ne_one : (0 : Fin 2) ≠ 1) x

private def upperParameters (H : Subgroup SL2) : AddSubgroup ℚ where
  carrier := {x | upper x ∈ H}
  zero_mem' := by
    change upper 0 ∈ H
    simp [upper, transvection_coeff_zero]
  add_mem' := fun {x y} hx hy => by
    change upper (x + y) ∈ H
    rw [upper, transvection_add]
    exact H.mul_mem hx hy
  neg_mem' := fun {x} hx => by
    change upper (-x) ∈ H
    have inverse : upper (-x) * upper x = 1 := by
      rw [upper, upper, ← transvection_add, neg_add_cancel, transvection_coeff_zero]
    exact (eq_inv_of_mul_eq_one_left inverse).symm ▸ H.inv_mem hx

theorem upper_div_divisor_pow_mem (H : Subgroup SL2) {a b p : ℕ}
    (coprime : a.Coprime b) (b_ne_zero : b ≠ 0) (p_dvd : p ∣ b)
    (stable : ∀ x, upper x ∈ H → upper ((a : ℚ) / b * x) ∈ H)
    {m : ℚ} (hm : upper m ∈ H) (n : ℕ) :
    upper (m / (p : ℚ) ^ n) ∈ H :=
  div_divisor_pow_mem_of_dilation (upperParameters H) coprime b_ne_zero p_dvd stable hm n

#print axioms div_pow_mem_of_dilation
#print axioms div_divisor_pow_mem_of_dilation
#print axioms upper_div_divisor_pow_mem

end McKaySerre
