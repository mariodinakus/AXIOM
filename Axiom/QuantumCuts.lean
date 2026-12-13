import Axiom.QuantumCases
import Axiom.ModelBounds

namespace Axiom

-- Four qutrits. The support is the linear code (a,b,a+b,a+2b) mod 3.
-- Both rows and columns are checked at each of the three balanced cuts.
abbrev FourMask := Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ
abbrev FourState := Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ

def qutritMask : FourMask := fun a b c d =>
  if c.val=(a.val+b.val)%3 ∧ d.val=(a.val+2*b.val)%3 then 1 else 0

def cutCount (M : FourMask) (a b i j : Fin 3) : ℕ :=
  ∑ c, ∑ d, M a b c d * M i j c d

def CutTest (M : FourMask) : Prop :=
  ∀ a b i j, cutCount M a b i j = if a=i ∧ b=j then 1 else 0

instance (M : FourMask) : Decidable (CutTest M) := by unfold CutTest; infer_instance

def FlatCut (ψ : FourState) : Prop :=
  ∀ a b i j, (∑ c, ∑ d, ψ a b c d * ψ i j c d) = if a=i ∧ b=j then 1/9 else 0

def AMEFourQutrit (ψ : FourState) : Prop :=
  FlatCut (fun a b c d => ψ a b c d) ∧
  FlatCut (fun a b c d => ψ a c b d) ∧
  FlatCut (fun a b c d => ψ a c d b) ∧
  FlatCut (fun a b c d => ψ c a b d) ∧
  FlatCut (fun a b c d => ψ c a d b) ∧
  FlatCut (fun a b c d => ψ c d a b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qutrit_six_counts :
    CutTest (fun a b c d => qutritMask a b c d) ∧
    CutTest (fun a b c d => qutritMask a c b d) ∧
    CutTest (fun a b c d => qutritMask a c d b) ∧
    CutTest (fun a b c d => qutritMask c a b d) ∧
    CutTest (fun a b c d => qutritMask c a d b) ∧
    CutTest (fun a b c d => qutritMask c d a b) := by decide

theorem qutrit_flat_cut (M : FourMask) (h : CutTest M) :
    FlatCut (fun a b c d => (M a b c d:ℝ)/3) := by
  intro a b i j
  calc
    _ = (cutCount M a b i j:ℝ)/9 := by
      unfold cutCount
      push_cast
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = _ := by rw [h a b i j]; split <;> norm_num

theorem ame_four_qutrit_exists :
    ∃ ψ : FourState, (∑ a, ∑ b, ∑ c, ∑ d, ψ a b c d ^ 2) = 1 ∧ AMEFourQutrit ψ := by
  let ψ : FourState := fun a b c d => (qutritMask a b c d:ℝ)/3
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := qutrit_six_counts
  have ha : FlatCut ψ := qutrit_flat_cut _ h₁
  refine ⟨ψ,?_,ha,qutrit_flat_cut _ h₂,qutrit_flat_cut _ h₃,qutrit_flat_cut _ h₄,
    qutrit_flat_cut _ h₅,qutrit_flat_cut _ h₆⟩
  have he (a b : Fin 3) : (∑ c, ∑ d, ψ a b c d ^ 2) = 1/9 := by
    simpa [pow_two] using ha a b a b
  simp only [he]
  norm_num [Fin.sum_univ_succ]

-- Informational completeness in the existing real coordinates of a
-- two-by-two Hermitian matrix, without assuming the trace in advance.
theorem tetra_tomography (t : ℝ) (ht : 3*t^2=1) (A B : HermTwo)
    (he : ∀ i, traceProduct (tetraEffects t i) A = traceProduct (tetraEffects t i) B) :
    A=B := by
  have ht' : t≠0 := by intro h; rw [h] at ht; norm_num at ht
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he 2
  have h₃ := he 3
  simp [tetraEffects,traceProduct] at h₀ h₁ h₂ h₃
  have hx : A.x = B.x := mul_left_cancel₀ ht' (by linarith)
  have hy : A.y = B.y := mul_left_cancel₀ ht' (by linarith)
  have hz : A.a-A.b=B.a-B.b := mul_left_cancel₀ ht' (by linarith)
  have ha : A.a=B.a := by linarith
  have hb : A.b=B.b := by linarith
  cases A
  cases B
  simp_all

-- Conditional model, with the mode count supplied as a separate input.
theorem dimension_from_modes (d : ℕ) (c : ℝ) (hc : 0 < c)
    (hr : deriv (radialForce d c) 1 < 0)
    (hm : 0 < ((d:ℤ)+1)*((d:ℤ)-2)) : d=3 := by
  have hu := (radial_restoring_iff d c hc).mp hr
  interval_cases d <;> norm_num at *

-- The gain in quadratic entropy from forgetting which of two reversible
-- permutations was applied. No preferred direction follows without mixing.
theorem mixing_gain {α : Type*} [Fintype α] (p : α → ℝ)
    (σ τ : Equiv.Perm α) (r : ℝ) :
    (1-∑ i, (r*p (σ i)+(1-r)*p (τ i))^2) - (1-∑ i, (p i)^2) =
      r*(1-r)*∑ i, (p (σ i)-p (τ i))^2 := by
  have h : (∑ i, (p i)^2) = ∑ i, (r*(p (σ i))^2+(1-r)*(p (τ i))^2) := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        Equiv.sum_comp σ (fun i => (p i)^2),Equiv.sum_comp τ (fun i => (p i)^2)]
    ring
  rw [h,show ∀ x y : ℝ, 1-x-(1-y)=y-x by intros; ring,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mixing_gain_nonnegative {α : Type*} [Fintype α] (p : α → ℝ)
    (σ τ : Equiv.Perm α) (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    (1-∑ i, (p i)^2) ≤ (1-∑ i, (r*p (σ i)+(1-r)*p (τ i))^2) := by
  rw [← sub_nonneg,mixing_gain]
  exact mul_nonneg (mul_nonneg hr (by linarith)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Axiom
