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


-- Positivity of the compartment update under feasible flows.
theorem sir_nonnegative (s i r f g : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hr : 0 ≤ r)
    (hfs : f ≤ s) (hgi : g ≤ i+f) :
    0 ≤ (sirStep s i r f g).1 ∧ 0 ≤ (sirStep s i r f g).2.1 ∧
      0 ≤ (sirStep s i r f g).2.2 := by
  exact ⟨sub_nonneg.mpr hfs, sub_nonneg.mpr hgi, add_nonneg hr hg⟩

-- Explicit nonidentifiability even with admissible reporting fractions.
theorem reporting_nonidentifiable :
    ∃ q₁ q₂ x₁ x₂ : ℝ, 0 < q₁ ∧ q₁ ≤ 1 ∧ 0 < q₂ ∧ q₂ ≤ 1 ∧
      0 < x₁ ∧ 0 < x₂ ∧ q₁ ≠ q₂ ∧ x₁ ≠ x₂ ∧
      observed q₁ x₁ = observed q₂ x₂ := by
  refine ⟨1/2,1/4,2,4,?_⟩
  norm_num [observed]


-- An additional known nonzero reporting fraction restores injectivity
-- in the simple multiplicative observation model.
theorem reporting_identifiable_fixed (q x y : ℝ) (hq : q ≠ 0)
    (h : observed q x = observed q y) : x = y := by
  unfold observed at h
  have hz : q*(x-y)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with h₀ | h₀
  · exact (hq h₀).elim
  · linarith

-- In a simplified SIR update, incidence no larger than removals
-- is exactly the condition for nonincrease in the infected compartment.
theorem sir_infected_nonincrease (s i r f g : ℝ) :
    (sirStep s i r f g).2.1 ≤ i ↔ f ≤ g := by
  change i+f-g ≤ i ↔ f ≤ g
  constructor <;> intro h <;> linarith


-- Two-compartment observations can be identified if both independently
-- measured reporting coefficients are known and distinct.
theorem two_channel_identifiable (q r x y u v : ℝ) (hqr : q ≠ r)
    (h₁ : x+y=u+v) (h₂ : q*x+r*y=q*u+r*v) :
    x=u ∧ y=v := by
  have hz : (q-r)*(x-u)=0 := by
    have ht : r*(x+y-u-v)=0 := by rw [show x+y-u-v=0 by linarith]; ring
    nlinarith [ht,h₂]
  rcases mul_eq_zero.mp hz with h | h
  · exact (hqr (sub_eq_zero.mp h)).elim
  · constructor <;> linarith


-- Explicit recovery formula from two known independent measurements.
theorem two_channel_recovery (q r x y s t : ℝ) (hqr : q ≠ r)
    (hs : x+y=s) (ht : q*x+r*y=t) :
    x=(t-r*s)/(q-r) ∧ y=(q*s-t)/(q-r) := by
  have hn : q-r ≠ 0 := sub_ne_zero.mpr hqr
  constructor
  · apply (eq_div_iff hn).2
    rw [← hs, ← ht]
    ring
  · apply (eq_div_iff hn).2
    rw [← hs, ← ht]
    ring


-- Robust recovery bound for a calibrated scalar observation with bounded noise.
-- Pure mathematical result; no individual or clinical accuracy claim.
theorem calibrated_observation_error (q x y ε : ℝ) (hq : 0 < q)
    (h : |q*x-q*y| ≤ ε) : |x-y| ≤ ε/q := by
  apply (le_div_iff₀ hq).2
  have he : |q*x-q*y|=q*|x-y| := by
    rw [show q*x-q*y=q*(x-y) by ring, abs_mul, abs_of_pos hq]
  rw [he] at h
  linarith


-- Stability of the first component in two-channel linear recovery.
-- Difference in the weighted observation is amplified by 1/|q-r|
-- when the total observation is exact.
theorem two_channel_noise_bound (q r x y u v ε : ℝ)
    (hqr : q ≠ r) (ht : x+y=u+v)
    (hnoise : |(q*x+r*y)-(q*u+r*v)| ≤ ε) :
    |x-u| ≤ ε/|q-r| := by
  have hp : 0 < |q-r| := abs_pos.mpr (sub_ne_zero.mpr hqr)
  have he : (q*x+r*y)-(q*u+r*v)=(q-r)*(x-u) := by
    have hz : r*(x+y-u-v)=0 := by rw [show x+y-u-v=0 by linarith]; ring
    nlinarith
  rw [he,abs_mul] at hnoise
  apply (le_div_iff₀ hp).2
  linarith [hnoise]

end Axiom.Medicine
