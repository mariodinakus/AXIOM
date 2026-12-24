import Mathlib

namespace Sprint11

theorem stationary_unique (p q x : ℝ) (h : 0 < p + q) :
    x * p = (1 - x) * q ↔ x = q / (p + q) := by
  rw [eq_div_iff h.ne']
  constructor <;> intro hx <;> linarith

theorem recover (u v p q x y : ℝ) (h : u*q - v*p ≠ 0)
    (h₀ : u*x + v*y = 0) (h₁ : p*x + q*y = 0) :
    x = 0 ∧ y = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show (u*q - v*p)*x = 0 by
      linear_combination q*h₀ - v*h₁)).resolve_left h
  · apply (mul_eq_zero.mp (show (u*q - v*p)*y = 0 by
      linear_combination u*h₁ - p*h₀)).resolve_left h

theorem invisible (u v p q : ℝ) (h : u*q - v*p = 0)
    (hne : u ≠ 0 ∨ v ≠ 0) :
    ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ u*x + v*y = 0 ∧ p*x + q*y = 0 := by
  refine ⟨-v, u, ?_, by ring, ?_⟩
  · rcases hne with hu | hv
    · exact Or.inr hu
    · exact Or.inl (neg_ne_zero.mpr hv)
  · linarith

theorem odd_cut (d k x y : ℤ) (hd : d = 2*k+1)
    (h : d ∣ 2*(x-y)) : d ∣ x-y := by
  obtain ⟨z, hz⟩ := h
  refine ⟨(x-y)-k*z, ?_⟩
  linear_combination k*hz - (x-y)*hd

end Sprint11
