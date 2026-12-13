import Axiom.FairDivision

namespace Axiom.Economics

-- Cut with one common nonnegative valuation. One exceptional agent has
-- an arbitrary nonnegative valuation and takes a favourite whole bundle.
-- The other agents may rescale their common valuation, even by zero.
theorem efx_one_outlier {n m : ℕ} (r : Fin n) (v : Fin n → Fin m → ℝ)
    (w : Fin m → ℝ) (hw : ∀ g, 0 ≤ w g) (hr : ∀ g, 0 ≤ v r g)
    (hprop : ∀ i, i ≠ r → ∃ c : ℝ, 0 ≤ c ∧ ∀ g, v i g = c*w g) :
    ∃ b, EFX v b := by
  obtain ⟨a,ha⟩ := efx_identical (show 0 < n by have := r.isLt; omega) w hw
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (bundleValue v a r) ⟨r, Finset.mem_univ _⟩
  let σ := Equiv.swap k r
  let b := fun g => σ (a g)
  have he (i j : Fin n) : bundleValue v b i (σ j) = bundleValue v a i j := by
    simp [bundleValue,b,σ.injective.eq_iff]
  refine ⟨b, (efx_iff_bundle_gap v b).mpr ?_⟩
  intro i j g hg
  obtain ⟨l,rfl⟩ := σ.surjective j
  have hag : a g = l := σ.injective hg
  rw [he]
  by_cases hi : i = r
  · subst i
    have hu : bundleValue v b r r = bundleValue v a r k := by
      simpa [σ] using he r k
    rw [hu]
    exact (hk l (Finset.mem_univ _)).trans (le_add_of_nonneg_right (hr g))
  obtain ⟨c,hc,hval⟩ := hprop i hi
  obtain ⟨p,hp⟩ := σ.surjective i
  have hu : bundleValue v b i i = bundleValue v a i p :=
    (congrArg (bundleValue v b i) hp.symm).trans (he i p)
  have hv (j : Fin n) :
      bundleValue v a i j = c*bundleValue (fun _ => w) a p j := by
    simp only [bundleValue,funext hval,Finset.mul_sum]
  rw [hu,hv,hv,hval,← mul_add]
  exact mul_le_mul_of_nonneg_left ((efx_iff_bundle_gap _ a).mp ha p l g hag) hc

theorem efx_two_agents {m : ℕ} (v : Fin 2 → Fin m → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ b, EFX v b := by
  apply efx_one_outlier 1 v (v 0) (hv 0) (hv 1)
  intro i hi
  have he : i = 0 := by fin_cases i <;> simp_all
  exact ⟨1,by norm_num,fun g => by rw [he,one_mul]⟩

end Axiom.Economics
