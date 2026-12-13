import Axiom.Economics
import Axiom.Biology
import Axiom.Medicine
import Axiom.Dynamics

namespace Axiom

-- A finite reversible evolution is already enough. There is no separate
-- recurrence hypothesis and no restriction to involutions.
theorem finite_reversible_constant {α : Type*} [Fintype α] (T : Equiv.Perm α)
    (S : α → ℝ) (hS : ∀ x, S x ≤ S (T x)) (x : α) : S (T x) = S x := by
  apply le_antisymm _ (hS x)
  by_contra! h
  have ht : (∑ y, S y) < ∑ y, S (T y) :=
    Finset.sum_lt_sum (fun y _ => hS y) ⟨x,Finset.mem_univ _,h⟩
  rw [Equiv.sum_comp T S] at ht
  exact lt_irrefl _ ht

-- Radius is measured in units of a chosen circular orbit. The normalized
-- force c*(r^d-r^4)/r^(d+3) is c*(1/r^3-r/r^d) for r>0.
noncomputable def radialForce (d : ℕ) (c r : ℝ) :=
  c*(r^d-r^4)/r^(d+3)

theorem radial_force_linearization (d : ℕ) (c : ℝ) :
    radialForce d c 1 = 0 ∧ HasDerivAt (radialForce d c) (c*((d : ℝ)-4)) 1 := by
  constructor
  · simp [radialForce]
  · have h := (((hasDerivAt_pow d (1 : ℝ)).sub (hasDerivAt_pow 4 1)).const_mul c).div
      (hasDerivAt_pow (d+3) 1) (by simp)
    unfold radialForce
    convert h using 1
    norm_num

theorem radial_restoring_iff (d : ℕ) (c : ℝ) (hc : 0 < c) :
    deriv (radialForce d c) 1 < 0 ↔ d < 4 := by
  rw [(radial_force_linearization d c).2.deriv]
  have h := radial_stability_dimension d c hc
  have hd : (d : ℝ) < 4 ↔ d < 4 := by norm_cast
  rw [← hd,← h]
  constructor <;> intro H <;> linarith

-- The debt ratio is allowed to be signed. Both rates and the primary
-- balance can change every period. A strict contraction and a uniform
-- bound on the disturbance imply an explicit finite-horizon envelope.
theorem debt_envelope (b r g s : ℕ → ℝ) (ρ D : ℝ) (hρ : 0 ≤ ρ) (hrho : ρ < 1)
    (_hD : 0 ≤ D) (hg : ∀ t, 0 < 1+g t)
    (hr : ∀ t, |1+r t| ≤ ρ*(1+g t))
    (hs : ∀ t, |s t| ≤ (1-ρ)*D*(1+g t))
    (hb : ∀ t, b (t+1) = Economics.debtNext (b t) (r t) (g t) (s t)) (t : ℕ) :
    |b t| ≤ ρ^t*|b 0| + (1-ρ^t)*D ∧ ρ^t*|b 0| + (1-ρ^t)*D ≤ max |b 0| D := by
  have step (i : ℕ) : |b (i+1)| ≤ ρ*|b i| + (1-ρ)*D := by
    rw [hb i,Economics.debtNext,abs_div,abs_of_pos (hg i)]
    apply (div_le_iff₀ (hg i)).mpr
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_right (hr i) (abs_nonneg (b i))
    linarith [hs i]
  constructor
  · induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ]
      linarith [step t,mul_le_mul_of_nonneg_left ih hρ]
  · have ht := pow_le_one₀ hρ hrho.le (n := t)
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left |b 0| D) (pow_nonneg hρ t)
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right |b 0| D) (sub_nonneg.mpr ht)
    linarith

-- Abstract two-coordinate competitive map. A time-independent box
-- bounds both coordinates away from zero even when coefficients vary.
def competition (x y a b : ℝ) : ℝ := x+a*x*(1-x-b*y)

theorem competition_box (L x y a b : ℝ) (hL : 0 < L)
    (hx : L ≤ x) (hx1 : x ≤ 1) (hy : L ≤ y) (hy1 : y ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1-L) :
    L ≤ competition x y a b ∧ competition x y a b ≤ 1 := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have ht : 0 ≤ 1-a*x := by nlinarith [mul_le_mul_of_nonneg_left hx1 ha]
  have hb' : b*y ≤ 1-L := by nlinarith [mul_le_mul_of_nonneg_left hy1 hb]
  unfold competition
  constructor
  · have h₁ := mul_nonneg (sub_nonneg.mpr hx) ht
    have h₂ := mul_nonneg (mul_nonneg ha hx0) (sub_nonneg.mpr hb')
    linarith
  · have h₁ := mul_nonneg (sub_nonneg.mpr hx1) ht
    have h₂ := mul_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
    linarith

theorem competition_persistence (L : ℝ) (x y a b c d : ℕ → ℝ) (hL : 0 < L)
    (hx : L ≤ x 0 ∧ x 0 ≤ 1) (hy : L ≤ y 0 ∧ y 0 ≤ 1)
    (h₁ : ∀ t, 0 ≤ a t ∧ a t ≤ 1 ∧ 0 ≤ b t ∧ b t ≤ 1-L)
    (h₂ : ∀ t, 0 ≤ c t ∧ c t ≤ 1 ∧ 0 ≤ d t ∧ d t ≤ 1-L)
    (ex : ∀ t, x (t+1) = competition (x t) (y t) (a t) (b t))
    (ey : ∀ t, y (t+1) = competition (y t) (x t) (c t) (d t)) (t : ℕ) :
    (L ≤ x t ∧ x t ≤ 1) ∧ (L ≤ y t ∧ y t ≤ 1) := by
  induction t with
  | zero => exact ⟨hx,hy⟩
  | succ t ih =>
    obtain ⟨ha,ha',hb,hb'⟩ := h₁ t
    obtain ⟨hc,hc',hd,hd'⟩ := h₂ t
    obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := ih
    rw [ex t,ey t]
    exact ⟨competition_box _ _ _ _ _ hL hx hx' hy hy' ha ha' hb hb',
      competition_box _ _ _ _ _ hL hy hy' hx hx' hc hc' hd hd'⟩

-- A binary observation model, with strictly positive lower bounds on
-- prevalence and sensitivity. No fitted parameters or clinical claims.
noncomputable def positivePredictive (p s f : ℝ) := s*p/(s*p+f*(1-p))

theorem predictive_worst_corner (P S F τ : ℝ)
    (hp : 0 < P) (hp1 : P ≤ 1) (hs : 0 < S) (hs1 : S ≤ 1)
    (hf : 0 ≤ F) (_hf1 : F ≤ 1) (ht : 0 ≤ τ) (ht1 : τ ≤ 1) :
    (∀ p s f : ℝ, P ≤ p → p ≤ 1 → S ≤ s → s ≤ 1 → 0 ≤ f → f ≤ F →
        τ ≤ positivePredictive p s f) ↔ τ*F*(1-P) ≤ (1-τ)*S*P := by
  constructor
  · intro h
    have hd := add_pos_of_pos_of_nonneg (mul_pos hs hp) (mul_nonneg hf (sub_nonneg.mpr hp1))
    have he := (le_div_iff₀ hd).mp (h P S F le_rfl hp1 le_rfl hs1 hf le_rfl)
    linarith
  · intro h p s f hP hp' hS _ hf' hF
    have hp0 := hp.trans_le hP
    have hs0 := hs.trans_le hS
    have hd := add_pos_of_pos_of_nonneg (mul_pos hs0 hp0) (mul_nonneg hf' (sub_nonneg.mpr hp'))
    apply (le_div_iff₀ hd).mpr
    have h₁ := mul_le_mul_of_nonneg_left
      (mul_le_mul hF (sub_le_sub_left hP 1) (sub_nonneg.mpr hp') hf) ht
    have h₂ := mul_le_mul_of_nonneg_left
      (mul_le_mul hS hP hp.le hs0.le) (sub_nonneg.mpr ht1)
    linarith

-- Both readings can now have an independent, bounded error.
theorem two_channel_both_noisy (q r x y u v ε δ : ℝ) (hqr : q ≠ r)
    (hs : |(x+y)-(u+v)| ≤ δ) (hw : |(q*x+r*y)-(q*u+r*v)| ≤ ε) :
    |x-u| ≤ (ε+|r| * δ)/|q-r| ∧ |y-v| ≤ (ε+|q| * δ)/|q-r| := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr hqr)
  constructor
  · apply (le_div_iff₀ hp).mpr
    rw [← abs_mul,show (x-u)*(q-r) = ((q*x+r*y)-(q*u+r*v))-r*((x+y)-(u+v)) by ring]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul]
    exact add_le_add hw (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
  · apply (le_div_iff₀ hp).mpr
    rw [← abs_mul,show (y-v)*(q-r) = q*((x+y)-(u+v))-((q*x+r*y)-(q*u+r*v)) by ring]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul,add_comm ε]
    exact add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) hw

end Axiom
