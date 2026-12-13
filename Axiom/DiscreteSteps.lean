import Axiom.IntegerCertificates
import Axiom.Runners

namespace Axiom

-- A complete integer reformulation of the remaining prime cases.
theorem egyptian_pair_iff (n : ℕ) (hn : 0 < n) :
    Egyptian n ↔ ∃ x d : ℕ, 0 < x ∧ 0 < d ∧ n+d=4*x ∧ ResidualPair (n*x) d := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    have H : 4*x*y*z = n*y*z+n*x*(y+z) := by
      have hq : (4:ℚ)*x*y*z = (n:ℚ)*y*z+(n:ℚ)*x*(y+z) := by
        have hn' : (n:ℚ) ≠ 0 := by positivity
        have hx' : (x:ℚ) ≠ 0 := by positivity
        have hy' : (y:ℚ) ≠ 0 := by positivity
        have hz' : (z:ℚ) ≠ 0 := by positivity
        field_simp at h
        linarith
      exact_mod_cast hq
    have hpos : n < 4*x := by
      by_contra! hle
      have hlt : 0 < n*x*(y+z) := by positivity
      have hle' := Nat.mul_le_mul_right z (Nat.mul_le_mul_right y hle)
      omega
    let d := 4*x-n
    have hd : 0 < d := by unfold d; omega
    have he : n+d=4*x := by unfold d; omega
    refine ⟨x,d,hx,hd,he,(residual_pair_iff _ _ (Nat.mul_pos hn hx) hd).mpr
      ⟨y,z,hy,hz,?_⟩⟩
    rw [← he] at H
    linarith
  · rintro ⟨x,d,hx,hd,he,hp⟩
    exact egyptian_from_pair _ _ _ hn hx hd he hp

theorem straus_integer_mordell :
    ErdosStraus ↔ ∀ p : ℕ, Nat.Prime p → MordellClass p →
      ∃ x d : ℕ, 0 < x ∧ 0 < d ∧ p+d=4*x ∧ ResidualPair (p*x) d := by
  rw [straus_prime_mordell_equivalence]
  exact ⟨fun h p hp hm => (egyptian_pair_iff p hp.pos).mp (h p hp hm),
    fun h p hp hm => (egyptian_pair_iff p hp.pos).mpr (h p hp hm)⟩

theorem cuboid_odd_leg (a b x : ℕ) (ha : a%2=1) (h : a^2+b^2=x^2) : 4 ∣ b := by
  have sq (n : ℕ) :
      (n%2=1 ∧ n^2%8=1) ∨ (n%4=0 ∧ n^2%8=0) ∨ (n%4=2 ∧ n^2%8=4) := by
    rw [show n%2=n%8%2 by omega,show n%4=n%8%4 by omega,Nat.pow_mod]
    have hn : n%8 < 8 := by omega
    interval_cases (n%8) <;> decide
  have ha' := sq a
  have hb' := sq b
  have hx' := sq x
  omega

theorem cuboid_odd_edge (a b c x y z : ℕ) (ha : a%2=1)
    (hx : a^2+b^2=x^2) (hy : a^2+c^2=y^2) (hz : b^2+c^2=z^2) :
    4 ∣ b ∧ 4 ∣ c ∧ (8 ∣ b ∨ 8 ∣ c) := by
  obtain ⟨u,hu⟩ := cuboid_odd_leg a b x ha hx
  obtain ⟨v,hv⟩ := cuboid_odd_leg a c y ha hy
  refine ⟨⟨u,hu⟩,⟨v,hv⟩,?_⟩
  have hw : 4 ∣ z := by
    have h₂ : z^2%16=0 := by rw [← hz,hu,hv]; ring_nf; omega
    rw [Nat.pow_mod] at h₂
    have hm : z%16 < 16 := by omega
    have he : z%16%4=0 := by interval_cases (z%16) <;> norm_num at *
    omega
  obtain ⟨w,hw⟩ := hw
  rw [hu,hv,hw] at hz
  have hh : u^2+v^2=w^2 := by linarith
  by_cases h : u%2=1
  · have := cuboid_odd_leg _ _ _ h hh
    omega
  · omega

-- All positive integral multiples of a common speed except multiples of
-- the denominator. The numerator may be much larger than the runner count.
theorem residue_runners (k : ℕ) (v : ℝ) (hv : 0 < v) :
    ∃ t : ℝ, 0 < t ∧ ∀ j : ℤ, ¬ ((k:ℤ)+1) ∣ j →
      RunnerClear t ((j:ℝ)*v) (1/((k:ℝ)+1)) := by
  have hp : (0 : ℝ) < k+1 := by positivity
  refine ⟨1/(((k:ℝ)+1)*v),by positivity,?_⟩
  intro j hj z
  have hn : j-((k:ℤ)+1)*z ≠ 0 := fun h => hj ⟨z,sub_eq_zero.mp h⟩
  have he : 1 ≤ |j-((k:ℤ)+1)*z| := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact le_trans (by omega) (neg_le_abs _)
    · exact le_trans (by omega) (le_abs_self _)
  rw [show 1/(((k:ℝ)+1)*v)*((j:ℝ)*v)-(z:ℝ)=
      ((j:ℝ)-((k:ℝ)+1)*z)/((k:ℝ)+1) by field_simp; ring,
    abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (by exact_mod_cast he) hp.le

-- Three disjoint pairs of non-returning length-two endpoints plus a root.
theorem powerCycle_or_seven {n : ℕ} (adj : Fin n → Fin n → Prop)
    (hs : ∀ i j, adj i j ↔ adj j i) (hi : ∀ i, ¬ adj i i)
    (hm : ∀ i, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ adj i a ∧ adj i b ∧ adj i c)
    (o : Fin n) : PowerCycle adj ∨ 7 ≤ n := by
  classical
  by_cases hc : PowerCycle adj
  · exact Or.inl hc
  right
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc'⟩ := hm o
  let f : Fin 3 → Fin n := ![a,b,c]
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f,hab,hac,hbc,hab.symm,hac.symm,hbc.symm]
  have ho (i : Fin 3) : adj (f i) o := by
    apply (hs _ _).mpr
    fin_cases i <;> simp [f,ha,hb,hc']
  have aux (i : Fin 3) : ∃ g : Fin 2 → Fin n, Function.Injective g ∧
      ∀ j, g j ≠ o ∧ adj (f i) (g j) := by
    obtain ⟨x,y,z,hxy,hxz,hyz,hx,hy,hz⟩ := hm (f i)
    have pair : ∃ x y, x≠y ∧ x≠o ∧ y≠o ∧ adj (f i) x ∧ adj (f i) y := by
      by_cases hxo : x=o
      · subst x
        exact ⟨y,z,hyz,hxy.symm,hxz.symm,hy,hz⟩
      by_cases hyo : y=o
      · subst y
        exact ⟨x,z,hxz,hxo,hyz.symm,hx,hz⟩
      exact ⟨x,y,hxy,hxo,hyo,hx,hy⟩
    obtain ⟨p,q,hpq,hpo,hqo,hp,hq⟩ := pair
    refine ⟨![p,q],?_,?_⟩
    · intro j k
      fin_cases j <;> fin_cases k <;> simp [hpq,hpq.symm]
    · intro j
      fin_cases j <;> simp [hpo,hqo,hp,hq]
  choose g hg hg' using aux
  let F : Option (Fin 3 × Fin 2) → Fin n
    | none => o
    | some (i,j) => g i j
  have hF : Function.Injective F := by
    rintro (_|⟨i,j⟩) (_|⟨k,l⟩) he
    · rfl
    · exact ((hg' k l).1 he.symm).elim
    · exact ((hg' i j).1 he).elim
    · change g i j = g k l at he
      by_cases hik : i=k
      · subst k
        rw [hg i he]
      have hkl := (hg' k l).2
      rw [← he] at hkl
      exact (hc (powerCycle_common_neighbours adj hs hi (f i) (f k) (g i j) o
        (fun h => hik (hf h)) (hg' i j).1 (hg' i j).2 (ho i) hkl (ho k))).elim
  simpa using Fintype.card_le_of_injective F hF

end Axiom
