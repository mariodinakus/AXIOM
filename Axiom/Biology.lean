import Mathlib
namespace Axiom.Biology

-- Two-state population model with a fraction p moving between compartments.
def transfer (x y p : ℝ) : ℝ × ℝ := ((1-p)*x, y+p*x)

theorem transfer_conserves (x y p : ℝ) :
    (transfer x y p).1 + (transfer x y p).2 = x+y := by
  simp [transfer]
  <;> ring

theorem transfer_nonnegative (x y p : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ (transfer x y p).1 ∧ 0 ≤ (transfer x y p).2 := by
  constructor
  · exact mul_nonneg (sub_nonneg.mpr hp1) hx
  · exact add_nonneg hy (mul_nonneg hp hx)

-- One-step selection in a two-type population, no mutation or density effects.
noncomputable def selection (p w₁ w₂ : ℝ) : ℝ :=
  p*w₁ / (p*w₁+(1-p)*w₂)

theorem selection_advantage (p w₁ w₂ : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hw : w₂ ≤ w₁) (hden : 0 < p*w₁+(1-p)*w₂) :
    p ≤ selection p w₁ w₂ := by
  unfold selection
  apply (le_div_iff₀ hden).2
  have h : 0 ≤ p*(1-p)*(w₁-w₂) :=
    mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp1)) (sub_nonneg.mpr hw)
  nlinarith [h]


-- Strict interior fitness advantage in the simple two-type selection model.
theorem selection_strict (p w₁ w₂ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hw : w₂ < w₁) (hden : 0 < p*w₁+(1-p)*w₂) :
    p < selection p w₁ w₂ := by
  unfold selection
  apply (lt_div_iff₀ hden).2
  have h : 0 < p*(1-p)*(w₁-w₂) :=
    mul_pos (mul_pos hp (sub_pos.mpr hp1)) (sub_pos.mpr hw)
  nlinarith [h]


-- A two-type frequency update stays in the probability interval.
theorem selection_interval (p w₁ w₂ : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hden : 0 < p*w₁+(1-p)*w₂) :
    0 ≤ selection p w₁ w₂ ∧ selection p w₁ w₂ ≤ 1 := by
  unfold selection
  constructor
  · exact div_nonneg (mul_nonneg hp hw₁) (le_of_lt hden)
  · apply (div_le_iff₀ hden).2
    have h := mul_nonneg (sub_nonneg.mpr hp1) hw₂
    linarith


-- Odds-ratio identity in a two-type selection model.
theorem selection_complement (p w₁ w₂ : ℝ) (hd : p*w₁+(1-p)*w₂ ≠ 0) :
    1-selection p w₁ w₂ = ((1-p)*w₂)/(p*w₁+(1-p)*w₂) := by
  unfold selection
  field_simp
  <;> ring


-- Exact one-step odds transformation under positive fitness and interior frequency.
theorem selection_odds (p w₁ w₂ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    selection p w₁ w₂ / (1-selection p w₁ w₂) =
      (p/(1-p))*(w₁/w₂) := by
  have hden : 0 < p*w₁+(1-p)*w₂ :=
    add_pos (mul_pos hp hw₁) (mul_pos (sub_pos.mpr hp1) hw₂)
  rw [selection_complement p w₁ w₂ (ne_of_gt hden)]
  unfold selection
  have h₁ : 1-p ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  have h₂ : w₂ ≠ 0 := ne_of_gt hw₂
  have h₃ : p*w₁+(1-p)*w₂ ≠ 0 := ne_of_gt hden
  field_simp
  <;> ring


-- Abstract discrete population transfer contracts a difference by a known factor.
theorem transfer_difference (x y p : ℝ) :
    (transfer x y p).1 - (transfer x y p).2 = x-y-2*p*x := by
  simp [transfer]
  <;> ring


-- With positive fitness, selection preserves exact endpoints.
theorem selection_endpoints (w₁ w₂ : ℝ) (h₁ : w₁ ≠ 0) :
    selection 0 w₁ w₂ = 0 ∧ selection 1 w₁ w₂ = 1 := by
  constructor <;> simp [selection,h₁]

end Axiom.Biology
