import Mathlib
namespace Axiom.Economics

-- Nonnegative additive valuations over indivisible goods.
def bundleValue {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (a : Fin m → Fin n) (i j : Fin n) : ℝ :=
  Finset.sum (Finset.univ.filter (fun g => a g = j)) (v i)

def EFX {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (a : Fin m → Fin n) : Prop :=
  ∀ (i j : Fin n) (g : Fin m), a g = j →
    bundleValue v a i i ≥
      Finset.sum (Finset.univ.filter (fun h => a h = j ∧ h ≠ g)) (v i)

-- Strong, zero-tolerant EFX; allocation function assigns every good.
def EFXFour : Prop :=
  ∀ (m : ℕ) (v : Fin 4 → Fin m → ℝ),
    (∀ i g, 0 ≤ v i g) → ∃ a : Fin m → Fin 4, EFX v a

def EFXGeneral : Prop :=
  ∀ (n m : ℕ) (_hn : 0 < n) (v : Fin n → Fin m → ℝ),
    (∀ i g, 0 ≤ v i g) → ∃ a : Fin m → Fin n, EFX v a

-- Known one-step real debt-ratio identity with growth factor 1+g.
def debtNext (b r g s : ℝ) : ℝ := ((1+r)*b-s)/(1+g)

theorem debt_nonincrease (b r g s : ℝ) (hg : 0 < 1+g)
    (hs : (r-g)*b ≤ s) : debtNext b r g s ≤ b := by
  unfold debtNext
  apply (div_le_iff₀ hg).2
  nlinarith [hs]

-- Linear supply/demand intersection is unique under strictly positive slopes.
theorem linear_market_unique (a b c d p q : ℝ) (hb : 0 < b) (hd : 0 < d)
    (hp : a-b*p = c+d*p) (hq : a-b*q = c+d*q) : p = q := by
  have h : (b+d)*(p-q) = 0 := by nlinarith [hp,hq]
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · linarith

-- Simple clearing balance, not a general equilibrium theorem.
theorem aggregate_balance (x y z : ℝ) (h : x+y=z) : z-x=y := by linarith

end Axiom.Economics
