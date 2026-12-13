import Axiom.NumberTheory

namespace Axiom

-- Modular distance expressed without a choice of nearest integer.
def RunnerClear (t v δ : ℝ) : Prop := ∀ z : ℤ, δ ≤ |t*v-(z : ℝ)|

def LonelyRunnerRelative : Prop :=
  ∀ (k : ℕ) (v : Fin k → ℝ), (∀ i, 0 < v i) →
    ∃ t : ℝ, 0 < t ∧ ∀ i, RunnerClear t (v i) (1/((k : ℝ)+1))

theorem middle_third_clear (x : ℝ) (hl : 1/3 ≤ x) (hu : x ≤ 2/3) (z : ℤ) :
    (1/3 : ℝ) ≤ |x-(z : ℝ)| := by
  by_cases hz : z ≤ 0
  · have h : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    exact le_trans (by linarith : 1/3 ≤ x-(z : ℝ)) (le_abs_self _)
  · have hz' : 1 ≤ z := by omega
    have h : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz'
    exact le_trans (by linarith : 1/3 ≤ -(x-(z : ℝ))) (neg_le_abs _)

-- Pick a multiple of 1/(u+v). The two positions are complementary mod 1.
theorem ordered_two_runners (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) :
    ∃ t : ℝ, 0 < t ∧ RunnerClear t u (1/3) ∧ RunnerClear t v (1/3) := by
  have hs : 0 < u+v := by linarith
  have hk : ∃ k : ℤ, (u+v)/3 ≤ (k : ℝ)*u ∧ (k : ℝ)*u ≤ 2*(u+v)/3 := by
    by_cases h : v ≤ 2*u
    · refine ⟨1, ?_⟩
      push_cast
      constructor <;> linarith
    · let q := ((u+v)/3)/u
      have hl := (div_le_iff₀ hu).mp (show ((u+v)/3)/u ≤ (⌈q⌉ : ℝ) from Int.le_ceil q)
      have hr := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one q) hu
      have he : q*u = (u+v)/3 := div_mul_cancel₀ _ hu.ne'
      exact ⟨⌈q⌉,hl,by linarith⟩
  obtain ⟨k,hl,hr⟩ := hk
  let t : ℝ := (k : ℝ)/(u+v)
  have he : t*(u+v) = (k : ℝ) := div_mul_cancel₀ _ hs.ne'
  have hb : 1/3 ≤ t*u ∧ t*u ≤ 2/3 := by
    unfold t
    rw [div_mul_eq_mul_div]
    exact ⟨(le_div_iff₀ hs).mpr (by linarith), (div_le_iff₀ hs).mpr (by linarith)⟩
  have ht : 0 < t := by
    by_contra! h
    linarith [hb.1, mul_nonpos_of_nonpos_of_nonneg h hu.le]
  refine ⟨t, ht, middle_third_clear _ hb.1 hb.2, ?_⟩
  intro z
  have h := middle_third_clear _ hb.1 hb.2 (k-z)
  rw [show t*v-(z : ℝ) = -(t*u-((k-z : ℤ) : ℝ)) by push_cast; linarith, abs_neg]
  exact h

theorem two_runners (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    ∃ t : ℝ, 0 < t ∧ RunnerClear t u (1/3) ∧ RunnerClear t v (1/3) := by
  rcases le_total u v with h | h
  · exact ordered_two_runners u v hu h
  · obtain ⟨t,ht,hv',hu'⟩ := ordered_two_runners v u hv h
    exact ⟨t,ht,hu',hv'⟩

-- Arbitrary number of relative speeds of the form v, 2v, ..., kv.
theorem harmonic_runners (k : ℕ) (v : ℝ) (hv : 0 < v) :
    ∃ t : ℝ, 0 < t ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k →
      RunnerClear t ((j : ℝ)*v) (1/((k : ℝ)+1)) := by
  have hp : (0 : ℝ) < k+1 := by positivity
  refine ⟨1/(((k : ℝ)+1)*v),by positivity,?_⟩
  intro j hj hjk z
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  rw [show 1/(((k : ℝ)+1)*v)*((j : ℝ)*v)=(j : ℝ)/((k : ℝ)+1) by
    field_simp]
  by_cases hz : z ≤ 0
  · have h : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    refine le_trans ?_ (le_abs_self _)
    linarith [div_le_div_of_nonneg_right hj' hp.le]
  · have hz' : 1 ≤ z := by omega
    have h : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz'
    have hb : (j : ℝ)/((k : ℝ)+1) + 1/((k : ℝ)+1) ≤ 1 := by
      rw [← add_div,div_le_iff₀ hp]
      linarith
    refine le_trans ?_ (neg_le_abs _)
    linarith

end Axiom
