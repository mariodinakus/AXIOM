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
noncomputable def debtNext (b r g s : ℝ) : ℝ := ((1+r)*b-s)/(1+g)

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


-- An injective allocation (at most one good per agent) is EFX.
theorem efx_injective {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (a : Fin m → Fin n) (hv : ∀ i g, 0 ≤ v i g)
    (ha : Function.Injective a) : EFX v a := by
  intro i j g hg
  have hz : Finset.sum (Finset.univ.filter (fun h => a h = j ∧ h ≠ g)) (v i) = 0 := by
    apply Finset.sum_eq_zero
    intro h hh
    have hm := Finset.mem_filter.mp hh
    exact (hm.2.2 (ha (hm.2.1.trans hg.symm))).elim
  rw [hz]
  unfold bundleValue
  exact Finset.sum_nonneg (fun h _ => hv i h)

theorem efx_small_goods (n m : ℕ) (hm : m ≤ n) (v : Fin n → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g) : ∃ a : Fin m → Fin n, EFX v a := by
  let a : Fin m → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
  refine ⟨a, efx_injective v a hv ?_⟩
  intro i j h
  apply Fin.ext
  have hv' := congrArg (fun x : Fin n => x.val) h
  exact hv'

-- The debt stabilization inequality is necessary as well as sufficient.
theorem debt_nonincrease_iff (b r g s : ℝ) (hg : 0 < 1+g) :
    debtNext b r g s ≤ b ↔ (r-g)*b ≤ s := by
  unfold debtNext
  rw [div_le_iff₀ hg]
  constructor <;> intro h <;> nlinarith


-- Worst-case robust one-period debt condition under independent rate bounds.
theorem debt_robust (b r g s R G : ℝ) (hb : 0 ≤ b) (hg : 0 < 1+g)
    (hr : r ≤ R) (hG : G ≤ g) (hs : (R-G)*b ≤ s) :
    debtNext b r g s ≤ b := by
  apply debt_nonincrease b r g s hg
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hb) hs

-- If all agents receive at most one good then EFX follows (including zero values).
theorem efx_four_at_most_four (m : ℕ) (hm : m ≤ 4)
    (v : Fin 4 → Fin m → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ a : Fin m → Fin 4, EFX v a := efx_small_goods 4 m hm v hv


-- A uniform one-step debt contraction propagates over all time steps.
theorem debt_path_nonincrease (b : ℕ → ℝ) (h : ∀ t, b (t+1) ≤ b t)
    (t : ℕ) : b t ≤ b 0 := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact le_trans (h t) ih

-- Robust sufficient fiscal condition with a nonnegative uncertainty buffer.
theorem debt_buffer (b r g s δ : ℝ) (hg : 0 < 1+g)
    (hδ : 0 ≤ δ) (hs : (r-g)*b+δ ≤ s) :
    debtNext b r g s ≤ b := by
  apply debt_nonincrease b r g s hg
  linarith


-- A fiscal buffer which covers all rate intervals even with uncertain debt
-- uses the upper debt bound only when the worst spread is nonnegative.
theorem debt_interval_robust (b r g s R G B : ℝ)
    (hb : 0 ≤ b) (hbB : b ≤ B) (hg : 0 < 1+g)
    (hr : r ≤ R) (hG : G ≤ g) (hspr : 0 ≤ R-G)
    (hs : (R-G)*B ≤ s) : debtNext b r g s ≤ b := by
  apply debt_robust b r g s R G hb hg hr hG
  exact le_trans (mul_le_mul_of_nonneg_left hbB hspr) hs


-- Certificate for allocations with only singleton and doubleton bundles.
-- Each remaining singleton after removal must be no more valuable than
-- the comparing agent's own bundle. Empty residual bundles are harmless.
theorem efx_small_bundle_certificate {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n)
    (hv : ∀ i g, 0 ≤ v i g)
    (hc : ∀ (i j : Fin n) (g : Fin m), a g = j →
      (Finset.univ.filter (fun h => a h = j ∧ h ≠ g) = ∅) ∨
      (∃ h : Fin m, Finset.univ.filter (fun t => a t = j ∧ t ≠ g) = {h} ∧
        v i h ≤ bundleValue v a i i)) : EFX v a := by
  intro i j g hg
  rcases hc i j g hg with h | ⟨h,hh,hv'⟩
  · rw [h,Finset.sum_empty]
    unfold bundleValue
    exact Finset.sum_nonneg (fun t _ => hv i t)
  · rw [hh,Finset.sum_singleton]
    exact hv'


-- Identical valuations: moving a good from a richer bundle to a poorer
-- one strictly decreases the quadratic potential when EFX is violated.
theorem identical_efx_transfer_descent (x y w : ℝ)
    (hw : 0 < w) (h : x < y-w) :
    (x+w)^2+(y-w)^2 < x^2+y^2 := by
  have hh : 0 < w*(y-w-x) := mul_pos hw (by linarith)
  nlinarith [hh]

-- Zero-valued goods do not affect the quadratic potential. A secondary
-- tie-breaker on bundle cardinality is necessary for strong EFX.
theorem zero_transfer_potential (x y : ℝ) :
    (x+0)^2+(y-0)^2=x^2+y^2 := by ring


-- Equivalent additive EFX certificate in terms of whole-bundle values.
theorem efx_iff_bundle_gap {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (a : Fin m → Fin n) :
    EFX v a ↔ ∀ (i j : Fin n) (g : Fin m), a g = j →
      bundleValue v a i j ≤ bundleValue v a i i + v i g := by
  have he (i j : Fin n) (g : Fin m) (hg : a g=j) :
      Finset.sum (Finset.univ.filter (fun h => a h=j ∧ h≠g)) (v i)
        + v i g = bundleValue v a i j := by
    let B : Finset (Fin m) := Finset.univ.filter (fun h => a h=j)
    have hm : g ∈ B := by simp [B,hg]
    have hs : B.erase g = Finset.univ.filter (fun h => a h=j ∧ h≠g) := by
      ext h
      simp [B,and_comm]
    unfold bundleValue
    change _ = B.sum (v i)
    rw [← hs]
    exact Finset.sum_erase_add _ _ hm
  constructor
  · intro h i j g hg
    have hh := h i j g hg
    linarith [he i j g hg]
  · intro h i j g hg
    have hh := h i j g hg
    linarith [he i j g hg]

-- Greedy induction at the utility-matrix level. An unenvied recipient
-- receives the next good, whose value to every observer is no greater
-- than any previously assigned good. This preserves the EFX inequalities.
def utilityUpdate {α : Type*} [DecidableEq α]
    (L : α → α → ℝ) (w : α → ℝ) (r : α) (i j : α) : ℝ :=
  L i j + if j=r then w i else 0

theorem ranked_efx_step {α β : Type*} [DecidableEq α]
    (L : α → α → ℝ) (v : α → β → ℝ) (A : α → β → Prop)
    (r : α) (g : β)
    (hn : ∀ i, 0 ≤ v i g)
    (hprev : ∀ i j h, A j h → L i j ≤ L i i+v i h)
    (hunenvied : ∀ i, L i r ≤ L i i)
    (hrank : ∀ i j h, A j h → v i g ≤ v i h) :
    ∀ i j h, (A j h ∨ (j=r ∧ h=g)) →
      utilityUpdate L (fun k => v k g) r i j ≤
        utilityUpdate L (fun k => v k g) r i i+v i h := by
  intro i j h hh
  have hown : L i i ≤ utilityUpdate L (fun k => v k g) r i i := by
    unfold utilityUpdate
    split <;> linarith [hn i]
  rcases hh with ha | ⟨hj,hg⟩
  · by_cases hj : j=r
    · subst j
      have hu : utilityUpdate L (fun k => v k g) r i r = L i r+v i g := by
        simp [utilityUpdate]
      rw [hu]
      linarith [hunenvied i,hrank i r h ha]
    · have hp := hprev i j h ha
      have hu : utilityUpdate L (fun k => v k g) r i j = L i j := by
        simp [utilityUpdate,hj]
      rw [hu]
      linarith
  · subst j
    subst h
    have hp := hunenvied i
    have hu : utilityUpdate L (fun k => v k g) r i r = L i r+v i g := by
      simp [utilityUpdate]
    rw [hu]
    linarith

end Axiom.Economics
