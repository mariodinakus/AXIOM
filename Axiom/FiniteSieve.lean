import Axiom.ResearchCases

namespace Axiom.ResearchCases

-- A distinct odd cover must cover [0,L) by images of sets of size L/m_i.
-- The resulting counting obstruction works for every positive common period.
theorem cover_density {k : ℕ} (m a : Fin k → ℕ) (L : ℕ)
    (hd : ∀ i, m i ∣ L) (hc : OddDistinctCover m a) :
    L ≤ ∑ i, L / m i := by
  let B := fun i => (Finset.range (L / m i)).image (fun q => q * m i + a i)
  have hs : Finset.range L ⊆ Finset.univ.biUnion B := by
    intro x hx
    obtain ⟨i,hi⟩ := hc.2.2 x
    have hm : 0 < m i := lt_trans Nat.zero_lt_one (hc.1 i).1
    have hq : x / m i < L / m i := by
      rw [Nat.div_lt_iff_lt_mul hm, Nat.div_mul_cancel (hd i)]
      exact Finset.mem_range.mp hx
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨x / m i,Finset.mem_range.mpr hq,?_⟩
    rw [← hi, Nat.mul_comm]
    exact Nat.div_add_mod x (m i)
  calc
    L = (Finset.range L).card := (Finset.card_range _).symm
    _ ≤ (Finset.univ.biUnion B).card := Finset.card_le_card hs
    _ ≤ ∑ i, (B i).card := Finset.card_biUnion_le
    _ ≤ ∑ i, L / m i := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.card_image_le.trans (Finset.card_range _).le

def primeWindow (n m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun k => Nat.Prime (n+1+k))).card

def primePrefix (m : ℕ) : ℕ :=
  ((Finset.range (m+1)).filter Nat.Prime).card

theorem prime_window_six (n m : ℕ) (hn : 3 ≤ n) :
    primeWindow n m ≤ wheelSixCount ((n+1)%6) m := by
  rw [← wheel_six_periodic]
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨hr,?_⟩
  have h₂ : ¬ 2 ∣ (n+1+k) := fun h => by
    have := (Nat.dvd_prime hp).mp h
    omega
  have h₃ : ¬ 3 ∣ (n+1+k) := fun h => by
    have := (Nat.dvd_prime hp).mp h
    omega
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem prime_window_11_to_14 (n m : ℕ) (hn : m ≤ n) (hl : 11 ≤ m) (hu : m ≤ 14) :
    primeWindow n m < primePrefix m := by
  have h := wheel_six_small_intervals ⟨(n+1)%6, Nat.mod_lt _ (by decide)⟩
  change wheelSixCount ((n+1)%6) 11 ≤ 4 ∧ wheelSixCount ((n+1)%6) 12 ≤ 4 ∧
    wheelSixCount ((n+1)%6) 13 ≤ 5 ∧ wheelSixCount ((n+1)%6) 14 ≤ 5 at h
  have c : primePrefix 11 = 5 ∧ primePrefix 12 = 5 ∧
      primePrefix 13 = 6 ∧ primePrefix 14 = 6 := by decide
  apply lt_of_le_of_lt (prime_window_six n m (by omega))
  interval_cases m <;> omega

end Axiom.ResearchCases
