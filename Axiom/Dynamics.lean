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


-- General no-go: an involutive evolution cannot strictly increase a
-- globally monotone observable anywhere.
theorem involution_monotone_constant {α : Type*} (T : α → α)
    (S : α → ℝ) (hT : ∀ x, T (T x) = x)
    (hS : ∀ x, S x ≤ S (T x)) (x : α) : S (T x) = S x := by
  have h := hS (T x)
  rw [hT x] at h
  exact le_antisymm h (hS x)

-- Linear radial stability alone leaves d=2 as well as d=3.
theorem two_dimensions_not_excluded (k : ℝ) (hk : 0 < k) :
    0 < k*(4-2) ∧ 0 < k*(4-3) := by
  constructor <;> nlinarith


-- Explicit conditional dimension uniqueness. The independent lower bound
-- is an assumption, not derived from the radial stability criterion.
theorem dimension_three_conditional (d : ℕ) (hd : 3 ≤ d) (k : ℝ)
    (hk : 0 < k) (hs : 0 < k*(4-(d : ℝ))) : d = 3 := by
  have h := (radial_stability_dimension (d : ℝ) k hk).mp hs
  have hn : d < 4 := by exact_mod_cast h
  omega

-- Monotonicity around any finite closed orbit forces no net change
-- and every adjacent increment to vanish.
theorem closed_chain_constant (a b c : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c) (hca : c ≤ a) : a = b ∧ b = c := by
  constructor <;> linarith


-- No strictly increasing observable along a periodic orbit of any period.
theorem periodic_monotone_constant {α : Type*} (T : α → α)
    (S : α → ℝ) (hS : ∀ x, S x ≤ S (T x)) (x : α)
    (k : ℕ) (hk : (T^[k+1]) x = x) : S (T x) = S x := by
  have hmono : ∀ (n : ℕ) (y : α), S y ≤ S ((T^[n]) y) := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply]
      exact le_trans (hS y) (ih (T y))
  have h := hmono k (T x)
  rw [← Function.iterate_succ_apply, hk] at h
  exact le_antisymm h (hS x)


-- A bijection on a finite state space has periodic trajectories; this
-- lemma isolates the exact recurrence condition needed by the no-go.
theorem recurrence_forbids_strict_growth {α : Type*} (T : α → α)
    (S : α → ℝ) (x : α) (k : ℕ) (hk : (T^[k+1]) x=x)
    (hS : ∀ y, S y ≤ S (T y)) : ¬ S x < S (T x) := by
  rw [periodic_monotone_constant T S hS x k hk]
  exact lt_irrefl _


-- Quantitative version of the two-step reversible obstruction.
theorem involution_uniform_growth_impossible {α : Type*} (T : α → α)
    (S : α → ℝ) (x : α) (hT : ∀ y, T (T y)=y) (δ : ℝ)
    (hδ : 0 < δ) (hS : ∀ y, S y+δ ≤ S (T y)) : False := by
  have h₁ := hS x
  have h₂ := hS (T x)
  rw [hT x] at h₂
  linarith


-- Even without exact recurrence, a uniform growth bound forces a
-- corresponding lower bound on the observable after two steps.
theorem two_step_growth_bound {α : Type*} (T : α → α) (S : α → ℝ)
    (x : α) (δ : ℝ) (h : ∀ y, S y+δ ≤ S (T y)) :
    S x+2*δ ≤ S (T (T x)) := by
  linarith [h x,h (T x)]

end Axiom
