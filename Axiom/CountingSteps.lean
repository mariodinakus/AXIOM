import Axiom.FiniteSieve

namespace Axiom.ResearchCases

-- Subtract all duplicated positions of one distinguished congruence
-- class in the period. Each position of that class is charged at most once.
def hitsIn {k : ℕ} (m a : Fin k → ℕ) (L : ℕ) (i : Fin k) : Finset ℕ :=
  (Finset.range (L / m i)).image (fun q => q * m i + a i)

theorem cover_overlap {k : ℕ} (m a : Fin k → ℕ) (L : ℕ)
    (hd : ∀ i, m i ∣ L) (hc : OddDistinctCover m a) (i : Fin k) :
    L + (hitsIn m a L i ∩ (Finset.univ.erase i).biUnion (hitsIn m a L)).card ≤
      ∑ j, L / m j := by
  let B := hitsIn m a L
  let S := (Finset.univ.erase i).biUnion B
  have hs : Finset.range L ⊆ B i ∪ S := by
    intro x hx
    obtain ⟨j,hj⟩ := hc.2.2 x
    have hm : 0 < m j := lt_trans Nat.zero_lt_one (hc.1 j).1
    have hq : x / m j < L / m j := by
      rw [Nat.div_lt_iff_lt_mul hm,Nat.div_mul_cancel (hd j)]
      exact Finset.mem_range.mp hx
    have hh : x ∈ B j := by
      refine Finset.mem_image.mpr ⟨x / m j,Finset.mem_range.mpr hq,?_⟩
      rw [← hj,Nat.mul_comm]
      exact Nat.div_add_mod x (m j)
    by_cases h : j=i
    · subst j
      exact Finset.mem_union.mpr (Or.inl hh)
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩,hh⟩))
  have hb (j : Fin k) : (B j).card ≤ L / m j :=
    Finset.card_image_le.trans (Finset.card_range _).le
  have hL : L ≤ (B i ∪ S).card := by simpa only [Finset.card_range] using Finset.card_le_card hs
  calc
    _ ≤ (B i ∪ S).card + (B i ∩ S).card := Nat.add_le_add_right hL _
    _ = (B i).card + S.card := Finset.card_union_add_card_inter _ _
    _ ≤ L / m i + ∑ j ∈ Finset.univ.erase i, L / m j :=
      Nat.add_le_add (hb i) (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum (fun j _ => hb j)))
    _ = _ := Finset.add_sum_erase _ (fun j => L / m j) (Finset.mem_univ _)

theorem pascal_left_mono (n k l : ℕ) (hk : k ≤ l) (hl : l ≤ n/2) :
    n.choose k ≤ n.choose l := by
  induction l, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

-- A relative increment cap limits how far apart the two indices can be.
-- No consecutive-index assumption appears here.
theorem pascal_gap (n k l r : ℕ) (hk : k < l) (hl : l ≤ n/2)
    (hr : r*(n.choose l-n.choose k) < n.choose k) :
    r*(l-k)*(n+1-2*l) < l := by
  have step (i : ℕ) (hki : k ≤ i) (hi : i < l) :
      n.choose k*(n+1-2*l) ≤ (n.choose (i+1)-n.choose i)*l := by
    have h₁ := pascal_left_mono n k i hki (by omega)
    have h₂ : n.choose i ≤ n.choose (i+1) := Nat.choose_le_succ_of_lt_half_left (by omega)
    calc
      _ ≤ n.choose i*(n+1-2*(i+1)) := Nat.mul_le_mul h₁ (by omega)
      _ = (n.choose (i+1)-n.choose i)*(i+1) := by
        have h := Nat.choose_succ_right_eq n i
        have he : n-i = (n+1-2*(i+1))+(i+1) := by omega
        rw [he,Nat.mul_add (n.choose i) _ _] at h
        rw [Nat.sub_mul]
        omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have bound (j : ℕ) (hj : k ≤ j) (hjl : j ≤ l) :
      (j-k)*(n.choose k*(n+1-2*l)) ≤ (n.choose j-n.choose k)*l := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have h := Nat.add_le_add (ih (by omega)) (step j hj (by omega))
      have ha := pascal_left_mono n k j hj (by omega)
      have hb := pascal_left_mono n j (j+1) (by omega) (by omega)
      rw [← Nat.add_mul,show n.choose j - n.choose k + (n.choose (j+1)-n.choose j) =
        n.choose (j+1)-n.choose k by omega] at h
      rw [show j.succ-k=j-k+1 by omega,add_mul,one_mul]
      exact h
  have h := Nat.mul_le_mul_left r (bound l hk.le le_rfl)
  have he : n.choose k*(r*(l-k)*(n+1-2*l)) < n.choose k*l := by
    calc
      _ = r*((l-k)*(n.choose k*(n+1-2*l))) := by ring
      _ ≤ _ := h
      _ = r*(n.choose l-n.choose k)*l := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hr (by omega)
  exact lt_of_not_ge (fun hle => (not_lt_of_ge (Nat.mul_le_mul_left _ hle)) he)

theorem pascal_nonconsecutive_bounds (n a b c d δ : ℕ)
    (ha : a ≤ n/2) (hb : b ≤ n/2) (hc : c ≤ n/2) (hd : d ≤ n/2) (hδ : 0 < δ)
    (e₁ : n.choose b=n.choose a+δ) (e₂ : n.choose c=n.choose b+δ)
    (e₃ : n.choose d=n.choose c+δ) :
    a < b ∧ b < c ∧ c < d ∧ (c-b)*(n+1-2*c) < c ∧ 2*(d-c)*(n+1-2*d) < d := by
  have hp := Nat.choose_pos (show a ≤ n by omega)
  have hab : a < b := by by_contra! h; have := pascal_left_mono n b a h ha; omega
  have hbc : b < c := by by_contra! h; have := pascal_left_mono n c b h hb; omega
  have hcd : c < d := by by_contra! h; have := pascal_left_mono n d c h hc; omega
  exact ⟨hab,hbc,hcd,by simpa using pascal_gap n b c 1 hbc hc (by omega),
    pascal_gap n c d 2 hcd hd (by omega)⟩

end Axiom.ResearchCases
