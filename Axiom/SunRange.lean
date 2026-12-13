import Axiom.SunTransfer

namespace Axiom.ResearchCases

-- Sufficient local conditions in Sotomayor Pimentel (v5), Section 5.
-- We use consecutive integer fourth powers in place of real intervals.
def SunGate (n t : ℕ) : Prop :=
  n%2=1 ∨ (n%4=2 ∧ t%2=1) ∨ (n%8=4 ∧ t%2=0) ∨
    (n%32=8 ∧ t%4=0) ∨ (n%32=24 ∧ t%4=2)

instance (n t : ℕ) : Decidable (SunGate n t) := by unfold SunGate; infer_instance

def SunBad (m : ℕ) : Prop := ∃ i j : ℕ, m=4^i*(8*j+7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sun_gate_avoids (n t : ℕ) (hg : SunGate n t) (ht : t^4 ≤ 26*n) :
    ¬ SunBad (26*n-t^4) := by
  have check : ∀ a b : Fin 128, SunGate a.val b.val →
      let r := (26*a.val+128-b.val^4%128)%128
      r%8≠7 ∧ r%32≠28 ∧ r≠112 ∧ r%64≠0 := by decide
  have hr : SunGate (n%128) (t%128) := by unfold SunGate at *; omega
  have hh := check ⟨n%128,by omega⟩ ⟨t%128,by omega⟩ hr
  change let r := (26*(n%128)+128-(t%128)^4%128)%128
         r%8≠7 ∧ r%32≠28 ∧ r≠112 ∧ r%64≠0 at hh
  rw [← Nat.pow_mod] at hh
  have he : (26*(n%128)+128-t^4%128)%128 = (26*n-t^4)%128 := by omega
  rw [he] at hh
  dsimp only at hh
  rintro ⟨i,j,h⟩
  rcases i with _|i
  · norm_num at h
    omega
  rcases i with _|i
  · norm_num at h
    omega
  rcases i with _|i
  · norm_num at h
    omega
  have hd : 64 ∣ 26*n-t^4 := by
    refine ⟨4^i*(8*j+7),?_⟩
    rw [h,show i.succ.succ.succ=i+3 by omega,pow_add]
    ring
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sun_choose_step (n a : ℕ) (hn : ¬ 16 ∣ n) :
    ∃ t, a < t ∧ t ≤ a+(if n%2=1 then 3 else 12) ∧ SunGate n t ∧ (n+t^4)%3≠2 := by
  have check : ∀ i : Fin 96, ∀ j : Fin 12, i.val%16≠0 → ∃ k : Fin 12,
      let b := j.val+k.val+1
      (k.val+1 ≤ if i.val%2=1 then 3 else 12) ∧ SunGate i.val b ∧
        ((i.val%3=2 ∧ b%3≠0) ∨ (i.val%3≠2 ∧ b%3=0)) := by decide
  obtain ⟨k,hk⟩ := check ⟨n%96,by omega⟩ ⟨a%12,by omega⟩ (show (n%96)%16≠0 by omega)
  change let b := a%12+k.val+1
         (k.val+1 ≤ if n%96%2=1 then 3 else 12) ∧ SunGate (n%96) b ∧
          ((n%96%3=2 ∧ b%3≠0) ∨ (n%96%3≠2 ∧ b%3=0)) at hk
  dsimp only at hk
  refine ⟨a+k.val+1,by omega,?_,?_,?_⟩
  · split_ifs at * <;> omega
  · unfold SunGate at *
    omega
  · rw [Nat.add_mod,Nat.pow_mod]
    rcases (show (a+k.val+1)%3=0 ∨ (a+k.val+1)%3=1 ∨ (a+k.val+1)%3=2 by omega) with h|h|h <;>
      rw [h] <;> norm_num <;> omega

set_option maxHeartbeats 1500000 in
theorem sun_integer_interval (n : ℕ) (hn : 16900000000 ≤ n) :
    ∃ a : ℕ, (if n%2=1 then 50 else 49)*n ≤ 2*(a+1)^4 ∧
      (a+(if n%2=1 then 3 else 12))^4 ≤ 26*n := by
  let c : ℕ := if n%2=1 then 50 else 49
  have hc : 49*n ≤ c*n ∧ c*n ≤ 50*n := by unfold c; split <;> omega
  have ex : ∃ t : ℕ, c*n ≤ 2*t^4 := by
    refine ⟨c*n+1,?_⟩
    generalize c*n = z
    linarith only [Nat.zero_le z,Nat.zero_le (z^2),Nat.zero_le (z^3),Nat.zero_le (z^4)]
  have he := Nat.find_spec ex
  have hm : 802 < Nat.find ex := by
    by_contra! h
    have := Nat.pow_le_pow_left h 4
    norm_num at this
    omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by omega)
  have hlo : 2*a^4 < c*n := lt_of_not_ge (Nat.find_min ex (show a < Nat.find ex by omega))
  refine ⟨a,by rw [ha] at he; exact he,?_⟩
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show 802 ≤ a by omega)
  unfold c at hlo
  split_ifs at hlo ⊢ <;>
    linarith only [hlo,Nat.zero_le z,Nat.zero_le (z^2),Nat.zero_le (z^3),Nat.zero_le (z^4)]

theorem sun_large_choice (n : ℕ) (hn : 16900000000 ≤ n) (hd : ¬ 16 ∣ n) :
    ∃ t : ℕ, SunWindow n t ∧ t^4 ≤ 26*n ∧ ¬ SunBad (26*n-t^4) := by
  obtain ⟨a,hlo,hhi⟩ := sun_integer_interval n hn
  obtain ⟨t,ht,hu,hg,h3⟩ := sun_choose_step n a hd
  have hh := (Nat.pow_le_pow_left hu 4).trans hhi
  have hl := Nat.pow_le_pow_left (show a+1 ≤ t by omega) 4
  refine ⟨t,⟨?_,?_⟩,hh,sun_gate_avoids n t hg hh⟩
  · rw [← pow_mul]
    change 25*(n:ℤ) ≤ (t:ℤ)^4 ∨ (2 ∣ (n:ℤ) ∧ 49*(n:ℤ) ≤ 2*(t:ℤ)^4)
    split at hlo
    · left
      exact_mod_cast (show 25*n ≤ t^4 by omega)
    · right
      exact ⟨by omega,by exact_mod_cast (show 49*n ≤ 2*t^4 by omega)⟩
  · rw [← pow_mul]
    change ((n:ℤ)+(t:ℤ)^4)%3≠2
    exact_mod_cast h3

end Axiom.ResearchCases
