import Mathlib
import Target

namespace ZariskiCoefficientExtension

variable {K L σ τ : Type*} [Field K] [Field L] [Algebra K L]

private theorem coordinate_evaluation (P : MvPolynomial σ L) (linear : L →ₗ[K] K)
    (v : σ → K) :
    linear (MvPolynomial.eval (algebraMap K L ∘ v) P) =
      MvPolynomial.eval v (∑ d ∈ P.support, MvPolynomial.monomial d (linear (P.coeff d))) := by
  classical
  rw [← MvPolynomial.eval₂_id, MvPolynomial.eval₂_eq, map_sum, MvPolynomial.eval_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [MvPolynomial.eval_monomial]
  have product : (∏ i ∈ d.support, (algebraMap K L ∘ v) i ^ d i) =
      algebraMap K L (∏ i ∈ d.support, v i ^ d i) := by simp
  rw [RingHom.id_apply, product, mul_comm (P.coeff d), ← Algebra.smul_def,
    LinearMap.map_smul, smul_eq_mul, mul_comm]
  rfl

theorem vanishing_extends_coefficients (point : τ → σ → K) (S : Set τ)
    (dense : ∀ Q : MvPolynomial σ K,
      (∀ x ∈ S, MvPolynomial.eval (point x) Q = 0) →
        ∀ x, MvPolynomial.eval (point x) Q = 0)
    (P : MvPolynomial σ L)
    (vanishes : ∀ x ∈ S, MvPolynomial.eval (algebraMap K L ∘ point x) P = 0) :
    ∀ x, MvPolynomial.eval (algebraMap K L ∘ point x) P = 0 := by
  classical
  let b := Module.Free.chooseBasis K L
  intro x
  apply b.forall_coord_eq_zero_iff.mp
  intro i
  rw [coordinate_evaluation]
  apply dense
  intro y hy
  rw [← coordinate_evaluation, vanishes y hy, map_zero]

theorem rational_special_linear_vanishing_extends [Algebra ℚ L]
    (H : Subgroup RationalSLTwo) (dense : denseInSLTwo H)
    (P : MvPolynomial (Fin 2 × Fin 2) L)
    (vanishes : ∀ g ∈ H, MvPolynomial.eval (fun ij => algebraMap ℚ L (g ij.1 ij.2)) P = 0) :
    ∀ g : RationalSLTwo, MvPolynomial.eval (fun ij => algebraMap ℚ L (g ij.1 ij.2)) P = 0 := by
  let point (g : RationalSLTwo) (ij : Fin 2 × Fin 2) : ℚ := g ij.1 ij.2
  have densePoint : ∀ Q : MvPolynomial (Fin 2 × Fin 2) ℚ,
      (∀ g ∈ H, MvPolynomial.eval (point g) Q = 0) →
        ∀ g : RationalSLTwo, MvPolynomial.eval (point g) Q = 0 := by
    intro Q h
    exact dense Q h
  exact vanishing_extends_coefficients (K := ℚ) (L := L) point (H : Set RationalSLTwo)
    densePoint P vanishes

end ZariskiCoefficientExtension

#print axioms ZariskiCoefficientExtension.vanishing_extends_coefficients
#print axioms ZariskiCoefficientExtension.rational_special_linear_vanishing_extends
