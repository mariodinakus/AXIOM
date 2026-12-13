import Mathlib
namespace Axiom.Medicine

-- Abstract SIR compartment update; f and g are net flows, not prescriptions.
def sirStep (s i r f g : ℝ) : ℝ × ℝ × ℝ := (s-f,i+f-g,r+g)

theorem sir_conservation (s i r f g : ℝ) :
    (sirStep s i r f g).1 + (sirStep s i r f g).2.1 +
      (sirStep s i r f g).2.2 = s+i+r := by
  simp [sirStep]
  <;> ring

-- Multiplicative observation model: reporting fraction and latent incidence
-- cannot be separated from a single product alone.
def observed (q x : ℝ) : ℝ := q*x

theorem observation_scaling (q x k : ℝ) (hk : k ≠ 0) :
    observed (q/k) (k*x) = observed q x := by
  unfold observed
  field_simp
  <;> ring

-- Two nonnegative populations and bounded retained fractions.
-- Pure algebraic bound; no clinical interpretation or dosing recommendation.
theorem retained_mass_bound (x y a b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : a ≤ 1) (hb : b ≤ 1) : a*x+b*y ≤ x+y := by
  have h₁ := mul_le_mul_of_nonneg_right ha hx
  have h₂ := mul_le_mul_of_nonneg_right hb hy
  linarith

end Axiom.Medicine
