import Mathlib
namespace Axiom

-- Conditional Newtonian stability factor for a central force ~ r^(1-d).
-- For positive prefactor, strict linear stability is equivalent to d < 4.
-- This does not select d=3 without independent assumptions.
theorem radial_stability_dimension (d k : ℝ) (hk : 0 < k) :
    0 < k*(4-d) ↔ d < 4 := by
  constructor
  · intro h
    by_contra hn
    have hh : 4-d ≤ 0 := by linarith
    have hz := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hk) hh
    linarith
  · intro h
    exact mul_pos hk (by linarith)

-- Reversible microscopic involution: a coarse observable can increase
-- in one direction and decrease in the reverse direction.
def flip (b : Bool) : Bool := !b
def observable (b : Bool) : ℕ := if b then 1 else 0
theorem flip_involutive (b : Bool) : flip (flip b) = b := by
  cases b <;> rfl
theorem no_universal_monotonicity :
    ¬ (∀ b : Bool, observable b ≤ observable (flip b)) := by
  intro h
  have hh := h true
  norm_num [observable, flip] at hh
theorem observable_increases_somewhere :
    observable false < observable (flip false) := by decide

end Axiom
