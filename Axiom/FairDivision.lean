import Axiom.Economics

namespace Axiom.Economics

variable {n m : ℕ}

-- Loads and whole-bundle EFX restricted to the goods already assigned.
noncomputable def loadOn (v : Fin n → Fin m → ℝ) (s : Finset (Fin m))
    (a : Fin m → Fin n) (i j : Fin n) : ℝ :=
  (s.filter (fun g => a g = j)).sum (v i)

def GoodOn (v : Fin n → Fin m → ℝ) (s : Finset (Fin m)) (a : Fin m → Fin n) : Prop :=
  ∀ i j g, g ∈ s → a g = j → loadOn v s a i j ≤ loadOn v s a i i + v i g

-- In a finite nonempty functional graph choose a minimal nonempty
-- forward-invariant set. Its image is itself, so moving on that set and
-- fixing everything else gives a permutation.
theorem cycle_permutation (hn : 0 < n) (f : Fin n → Fin n) :
    ∃ σ : Equiv.Perm (Fin n), (∀ j, σ j = j ∨ σ j = f j) ∧ (∃ j, σ j = f j) := by
  classical
  let C := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun s => s.Nonempty ∧ s.image f ⊆ s)
  have hc : C.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.subset_univ _⟩⟩
    exact ⟨⟨0,hn⟩, Finset.mem_univ _⟩
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image C Finset.card hc
  obtain ⟨hne,hsub⟩ := (Finset.mem_filter.mp hs).2
  have hi : s.image f ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.image f, ?_⟩
    exact Finset.image_mono f hsub
  have he : s.image f = s := Finset.eq_of_subset_of_card_le hsub (hmin _ hi)
  let p := fun j => if j ∈ s then f j else j
  have hp : Function.Surjective p := by
    intro j
    by_cases hj : j ∈ s
    · obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp (show j ∈ s.image f by rw [he]; exact hj)
      exact ⟨i, by simp [p,hi,hij]⟩
    · exact ⟨j, by simp [p,hj]⟩
  have hbij : Function.Bijective p := ⟨Finite.injective_iff_surjective.mpr hp,hp⟩
  refine ⟨Equiv.ofBijective p hbij, ?_, ?_⟩
  · intro j
    change p j = j ∨ p j = f j
    by_cases hj : j ∈ s <;> simp [p,hj]
  · obtain ⟨j,hj⟩ := hne
    exact ⟨j, show p j = f j by simp [p,hj]⟩

-- Maximize the sum of own utilities over the finite set of partial
-- EFX assignments. If each bundle were strictly envied, a rotation would
-- preserve EFX and strictly improve the sum.
theorem unenvied_assignment (hn : 0 < n) (v : Fin n → Fin m → ℝ)
    (s : Finset (Fin m)) (hex : ∃ a, GoodOn v s a) :
    ∃ a, GoodOn v s a ∧ ∃ r, ∀ i, loadOn v s a i r ≤ loadOn v s a i i := by
  classical
  let C := (Finset.univ : Finset (Fin m → Fin n)).filter (GoodOn v s)
  have hc : C.Nonempty := by
    obtain ⟨a,ha⟩ := hex
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  let W := fun a => ∑ i, loadOn v s a i i
  obtain ⟨a,hac,hmax⟩ := Finset.exists_max_image C W hc
  have ha := (Finset.mem_filter.mp hac).2
  refine ⟨a,ha,?_⟩
  by_contra! h
  choose f hf using h
  obtain ⟨σ,hσ,⟨j,hj⟩⟩ := cycle_permutation hn f
  let b := fun g => σ (a g)
  have he (i r : Fin n) : loadOn v s b i (σ r) = loadOn v s a i r := by
    simp [loadOn,b,σ.injective.eq_iff]
  have hw (i : Fin n) : loadOn v s a i i ≤ loadOn v s b i i := by
    obtain ⟨r,rfl⟩ := σ.surjective i
    rw [he]
    rcases hσ r with hr | hr
    · rw [hr]
    · rw [hr]
      exact (hf r).le
  have hb : GoodOn v s b := by
    rintro i r g hg rfl
    change loadOn v s b i (σ (a g)) ≤ _
    rw [he]
    exact (ha i (a g) g hg rfl).trans (add_le_add (hw i) le_rfl)
  have hlt : W a < W b := by
    apply Finset.sum_lt_sum (fun i _ => hw i)
    refine ⟨σ j, Finset.mem_univ _, ?_⟩
    rw [he, hj]
    exact hf j
  exact (not_lt_of_ge (hmax b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩))) hlt

-- Only the added good has to be weakly last for each agent.
theorem efx_append_minimum (hn : 0 < n) (v : Fin n → Fin m → ℝ)
    (s : Finset (Fin m)) (g : Fin m) (hg : g ∉ s) (hv : ∀ i, 0 ≤ v i g)
    (hlast : ∀ i h, h ∈ s → v i g ≤ v i h) (hex : ∃ a, GoodOn v s a) :
    ∃ b, GoodOn v (insert g s) b := by
  obtain ⟨a,ha,r,hr⟩ := unenvied_assignment hn v s hex
  let b := fun h => if h = g then r else a h
  have he (i j : Fin n) : loadOn v (insert g s) b i j =
      utilityUpdate (loadOn v s a) (fun k => v k g) r i j := by
    have hs : s.filter (fun x => b x = j) = s.filter (fun x => a x = j) := by
      ext x
      by_cases hx : x = g
      · subst x
        simp [hg]
      · simp [b,hx]
    have hne : g ∉ s.filter (fun x => a x = j) := by simp [hg]
    unfold loadOn utilityUpdate
    rw [Finset.filter_insert,hs]
    by_cases hj : j = r
    · subst j
      simp [b,Finset.sum_insert,hne,add_comm]
    · simp [b,hj,Ne.symm hj]
  refine ⟨b,?_⟩
  intro i j h hh hb
  rw [he,he]
  refine ranked_efx_step (loadOn v s a) v (fun k x => x ∈ s ∧ a x = k) r g hv
    (fun i j x hx => ha i j x hx.1 hx.2) hr (fun i _ x hx => hlast i x hx.1) i j h ?_
  rcases Finset.mem_insert.mp hh with h' | h'
  · subst h
    exact Or.inr ⟨by simpa [b] using hb.symm,rfl⟩
  · have hne : h ≠ g := by rintro rfl; contradiction
    exact Or.inl ⟨h',by simpa [b,hne] using hb⟩

-- A common least good exists in every nonempty subset. Ties and zeros are allowed.
def CommonMinimum (v : Fin n → Fin m → ℝ) : Prop :=
  ∀ s : Finset (Fin m), s.Nonempty → ∃ g ∈ s, ∀ i h, h ∈ s → v i g ≤ v i h

theorem efx_common_minimum (hn : 0 < n) (v : Fin n → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g) (ho : CommonMinimum v) :
    ∃ a, EFX v a := by
  have aux (s : Finset (Fin m)) : ∃ a, GoodOn v s a := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨g,hg,hmin⟩ := ho s hs
        have h := efx_append_minimum hn v (s.erase g) g (Finset.notMem_erase _ _)
          (fun i => hv i g) (fun i x hx => hmin i x (Finset.mem_of_mem_erase hx))
          (ih _ (Finset.erase_ssubset hg))
        rwa [Finset.insert_erase hg] at h
      · exact ⟨fun _ => ⟨0,hn⟩, fun _ _ g hg _ => (hs ⟨g,hg⟩).elim⟩
  obtain ⟨a,ha⟩ := aux Finset.univ
  exact ⟨a, (efx_iff_bundle_gap v a).mpr (fun i j g hg => ha i j g (Finset.mem_univ g) hg)⟩

theorem efx_identical (hn : 0 < n) (w : Fin m → ℝ) (hw : ∀ g, 0 ≤ w g) :
    ∃ a : Fin m → Fin n, EFX (fun _ => w) a := by
  apply efx_common_minimum hn _ (fun _ => hw)
  intro s hs
  obtain ⟨g,hg,hmin⟩ := Finset.exists_min_image s w hs
  exact ⟨g,hg,fun _ => hmin⟩

end Axiom.Economics
