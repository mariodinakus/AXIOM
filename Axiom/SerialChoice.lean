import Axiom.FairDivision

namespace Axiom.Economics

variable {n m : ℕ}

-- Agents in S pick one favourite remaining good. The designated agent
-- r gets the last two. The invariant records a witness in each observer's
-- bundle dominating each good that belongs to a pair.
set_option maxHeartbeats 1000000 in
theorem serial_choice (v : Fin n → Fin m → ℝ) (r : Fin n)
    (S : Finset (Fin n)) (G : Finset (Fin m)) (hr : r ∉ S)
    (hsize : G.card = S.card+2) :
    ∃ a : Fin m → Fin n,
      (∀ h ∈ G, a h ∈ insert r S) ∧
      (∀ j, (G.filter (fun h => a h = j)).card ≤ 2) ∧
      ∀ i ∈ insert r S, ∀ h ∈ G, ∀ g ∈ G, h ≠ g → a h = a g →
        ∃ p ∈ G, a p = i ∧ v i h ≤ v i p := by
  induction S using Finset.induction_on generalizing G with
  | empty =>
    simp only [Finset.card_empty,zero_add] at hsize
    refine ⟨fun _ => r, fun _ _ => Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro j
      exact le_trans (Finset.card_filter_le _ _) hsize.le
    · intro i hi h hh g _ _ _
      have he : i=r := by simpa using hi
      exact ⟨h,hh,he.symm,le_rfl⟩
  | @insert x S hx ih =>
    have hrx : r ≠ x := fun he => hr (Finset.mem_insert.mpr (Or.inl he))
    have hrS : r ∉ S := fun h => hr (Finset.mem_insert_of_mem h)
    rw [Finset.card_insert_of_notMem hx] at hsize
    obtain ⟨p,hp,hbest⟩ := Finset.exists_max_image G (v x)
      (Finset.card_pos.mp (by omega))
    obtain ⟨a,ha,hcard,hdom⟩ := ih (G.erase p) hrS (by rw [Finset.card_erase_of_mem hp]; omega)
    let b := fun h => if h=p then x else a h
    have hother (h : Fin m) (hh : h ∈ G) (hne : h ≠ p) : a h ≠ x := by
      have ht := ha h (Finset.mem_erase.mpr ⟨hne,hh⟩)
      intro he
      rw [he] at ht
      exact (show x ∉ insert r S by simp [hx,hrx.symm]) ht
    have hsingle (h : Fin m) (hh : h ∈ G) : b h = x ↔ h=p := by
      by_cases he : h=p
      · simp [b,he]
      · simp [b,he,hother h hh he]
    refine ⟨b,?_,?_,?_⟩
    · intro h hh
      by_cases he : h=p
      · simp [b,he]
      · have ht := ha h (Finset.mem_erase.mpr ⟨he,hh⟩)
        rw [show b h = a h by simp [b,he]]
        simp only [Finset.mem_insert] at ht ⊢
        tauto
    · intro j
      by_cases hj : j=x
      · subst j
        have he : G.filter (fun h => b h = x) = {p} := by
          ext h
          by_cases hh : h ∈ G
          · simp [hh,hsingle h hh]
          · have hn : h ≠ p := by rintro rfl; contradiction
            simp [hh,hn]
        simp [he]
      · have he : G.filter (fun h => b h = j) =
            (G.erase p).filter (fun h => a h = j) := by
          ext h
          by_cases hh : h=p
          · subst h
            simp [b,hj.symm]
          · simp [b,hh]
        rw [he]
        exact hcard j
    · intro i hi h hh g hg hne he
      have hn : h ≠ p := by
        intro ht
        have ht' := (hsingle g hg).mp (he.symm.trans ((hsingle h hh).mpr ht))
        exact hne (ht.trans ht'.symm)
      have gn : g ≠ p := fun gt => hn ((hsingle h hh).mp (he.trans ((hsingle g hg).mpr gt)))
      by_cases hi' : i=x
      · subst i
        exact ⟨p,hp,by simp [b],hbest h hh⟩
      · have him : i ∈ insert r S := by
          simp only [Finset.mem_insert] at hi ⊢
          tauto
        obtain ⟨q,hq,haq,hval⟩ := hdom i him h (Finset.mem_erase.mpr ⟨hn,hh⟩)
          g (Finset.mem_erase.mpr ⟨gn,hg⟩) hne (by simpa [b,hn,gn] using he)
        obtain ⟨hqp,hqG⟩ := Finset.mem_erase.mp hq
        exact ⟨q,hqG,by simp [b,hqp,haq],hval⟩

theorem efx_one_extra (hn : 0 < n) (hm : m = n+1)
    (v : Fin n → Fin m → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ a, EFX v a := by
  let r : Fin n := ⟨0,hn⟩
  let S := (Finset.univ : Finset (Fin n)).erase r
  have hs : (Finset.univ : Finset (Fin m)).card = S.card+2 := by
    simp [S,Finset.card_erase_of_mem]
    <;> omega
  obtain ⟨a,_,hcard,hdom⟩ := serial_choice v r S Finset.univ (Finset.notMem_erase _ _) hs
  refine ⟨a,efx_small_bundle_certificate v a hv ?_⟩
  intro i j g hg
  let B := Finset.univ.filter (fun x => a x = j)
  have he : Finset.univ.filter (fun h => a h = j ∧ h ≠ g) = B.erase g := by
    ext h
    simp [B,and_comm]
  rw [he]
  by_cases hem : B.erase g = ∅
  · exact Or.inl hem
  have hgB : g ∈ B := by simp [B,hg]
  have hone : (B.erase g).card = 1 := by
    have hc : B.card ≤ 2 := hcard j
    have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hem)
    rw [Finset.card_erase_of_mem hgB] at hp ⊢
    omega
  obtain ⟨h,hh⟩ := Finset.card_eq_one.mp hone
  have hmem : h ∈ B.erase g := by rw [hh]; simp
  obtain ⟨hne,hB⟩ := Finset.mem_erase.mp hmem
  have hah : a h = j := (Finset.mem_filter.mp hB).2
  have hi : i ∈ insert r S := by simp [S]
  obtain ⟨p,_,hap,hval⟩ := hdom i hi h (Finset.mem_univ _) g (Finset.mem_univ _) hne
    (hah.trans hg.symm)
  refine Or.inr ⟨h,hh,hval.trans ?_⟩
  unfold bundleValue
  exact Finset.single_le_sum (f := v i) (fun u _ => hv i u)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ p,hap⟩)

theorem efx_up_to_one_extra (hn : 0 < n) (hm : m ≤ n+1)
    (v : Fin n → Fin m → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ a, EFX v a := by
  by_cases h : m ≤ n
  · exact efx_small_goods n m h v hv
  · exact efx_one_extra hn (by omega) v hv

end Axiom.Economics
