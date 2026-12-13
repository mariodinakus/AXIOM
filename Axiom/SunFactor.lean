import Axiom.SunTransfer

namespace Axiom.ResearchCases

-- A compressed alternative to Appendix C of doi:10.5281/zenodo.22718412.
-- Permute the three free coordinates to align parity first. The same
-- fourteen right factors then suffice for all norm-zero inputs modulo 13.
def SunRows (m s u v w a b c d : ℤ) : Prop :=
  (a*s-b*u-c*v-d*w)%m=0 ∧ (b*s+a*u+d*v-c*w)%m=0 ∧
  (c*s-d*u+a*v+b*w)%m=0 ∧ (d*s+c*u-b*v+a*w)%m=0

instance (m s u v w a b c d : ℤ) : Decidable (SunRows m s u v w a b c d) := by
  unfold SunRows
  infer_instance

def SunTable (s u v w : ℤ) : Prop :=
  SunRows 13 s u v w 1 (-5) 0 0 ∨
  SunRows 13 s u v w 1 (-3) (-4) 0 ∨
  SunRows 13 s u v w 1 (-3) 0 (-4) ∨
  SunRows 13 s u v w 1 (-3) 0 4 ∨
  SunRows 13 s u v w 1 (-3) 4 0 ∨
  SunRows 13 s u v w 1 3 (-4) 0 ∨
  SunRows 13 s u v w 1 3 0 (-4) ∨
  SunRows 13 s u v w 1 3 0 4 ∨
  SunRows 13 s u v w 1 3 4 0 ∨
  SunRows 13 s u v w 1 5 0 0 ∨
  SunRows 13 s u v w 3 (-3) (-2) (-2) ∨
  SunRows 13 s u v w 3 (-3) (-2) 2 ∨
  SunRows 13 s u v w 3 (-3) 2 (-2) ∨
  SunRows 13 s u v w 3 (-3) 2 2

instance (s u v w : ℤ) : Decidable (SunTable s u v w) := by unfold SunTable; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sun_check_thirteen : ∀ i j k l : Fin 13,
    (i.val^2+j.val^2+k.val^2+l.val^2)%13=0 →
      SunTable i.val j.val k.val l.val := by decide

theorem sun_residue_table (s u v w n : ℤ) (hn : s^2+u^2+v^2+w^2=26*n) :
    SunTable (s%13) (u%13) (v%13) (w%13) := by
  let f (x : ℤ) : Fin 13 := ⟨(x%13).toNat,by omega⟩
  have hf (x : ℤ) : ((f x).val:ℤ)=x%13 := by simp [f, Int.toNat_of_nonneg (by omega : 0 ≤ x%13)]
  have red (x : ℤ) : x%13 ≡ x [ZMOD 13] := by unfold Int.ModEq; omega
  have h : ((s%13)^2+(u%13)^2+(v%13)^2+(w%13)^2)%13=0 := by
    have hc := ((((red s).pow 2).add ((red u).pow 2)).add ((red v).pow 2)).add ((red w).pow 2)
    unfold Int.ModEq at hc
    omega
  have h' : ((f s).val^2+(f u).val^2+(f v).val^2+(f w).val^2)%13=0 := by
    rw [← hf s,← hf u,← hf v,← hf w] at h
    exact_mod_cast h
  simpa only [hf] using sun_check_thirteen (f s) (f u) (f v) (f w) h'

theorem sun_rows_lift (s u v w a b c d : ℤ)
    (h : SunRows 13 (s%13) (u%13) (v%13) (w%13) a b c d)
    (he : SunRows 2 s u v w a b c d) :
    SunRows 26 s u v w a b c d := by
  have m (x y : ℤ) : x*(y%13) ≡ x*y [ZMOD 13] :=
    (Int.ModEq.refl x).mul (show y%13 ≡ y [ZMOD 13] by unfold Int.ModEq; omega)
  have f (x y : ℤ) (hx : x%13=0) (hy : y%2=0) (hc : x ≡ y [ZMOD 13]) :
      y%26=0 := by
    unfold Int.ModEq at hc
    omega
  exact ⟨f _ _ h.1 he.1 ((((m a s).sub (m b u)).sub (m c v)).sub (m d w)),
    f _ _ h.2.1 he.2.1 ((((m b s).add (m a u)).add (m d v)).sub (m c w)),
    f _ _ h.2.2.1 he.2.2.1 ((((m c s).sub (m d u)).add (m a v)).add (m b w)),
    f _ _ h.2.2.2 he.2.2.2 ((((m d s).add (m c u)).sub (m b v)).add (m a w))⟩

set_option maxHeartbeats 1600000 in
theorem sun_factor (s u v w n a b c d : ℤ) (hn : s^2+u^2+v^2+w^2=26*n)
    (hd : a^2+b^2+c^2+d^2=26)
    (hr : SunRows 26 s u v w a b c d) :
    ∃ x y z q : ℤ, x^2+y^2+z^2+q^2=n ∧ a*x+b*y+c*z+d*q=s := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hr
  obtain ⟨x,hx⟩ := Int.dvd_of_emod_eq_zero h₁
  obtain ⟨y,hy⟩ := Int.dvd_of_emod_eq_zero h₂
  obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero h₃
  obtain ⟨q,hq⟩ := Int.dvd_of_emod_eq_zero h₄
  refine ⟨x,y,z,q,?_,?_⟩
  · apply mul_left_cancel₀ (by decide : (26:ℤ)^2 ≠ 0)
    calc
      _ = (26*x)^2+(26*y)^2+(26*z)^2+(26*q)^2 := by ring
      _ = (a^2+b^2+c^2+d^2)*(s^2+u^2+v^2+w^2) := by rw [← hx,← hy,← hz,← hq]; ring
      _ = _ := by rw [hd,hn]; ring
  · apply mul_left_cancel₀ (by decide : (26:ℤ) ≠ 0)
    linear_combination s*hd - a*hx - b*hy - c*hz - d*hq

set_option maxHeartbeats 5000000 in
theorem sun_aligned (s u v w n : ℤ) (hn : s^2+u^2+v^2+w^2=26*n)
    (hs : s%2=u%2) (hv : v%2=w%2) : SunClass n s := by
  have aux (a b c d : ℤ) (hd : a^2+b^2+c^2+d^2=26)
      (h : SunRows 13 (s%13) (u%13) (v%13) (w%13) a b c d)
      (he : SunRows 2 s u v w a b c d) :=
    sun_factor s u v w n a b c d hn hd (sun_rows_lift _ _ _ _ _ _ _ _ h he)
  have h := sun_residue_table s u v w n hn
  unfold SunTable at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · obtain ⟨x,y,z,q,hm,hl⟩ := aux 1 (-5) 0 0 (by decide) h (by unfold SunRows; omega)
    exact Or.inr ⟨-y,x,z,q,by linarith,Or.inl (by linarith)⟩
  · obtain ⟨x,y,z,q,hm,hl⟩ := aux 1 (-3) (-4) 0 (by decide) h (by unfold SunRows; omega)
    exact Or.inl ⟨x,-y,-z,q,by linarith,by linarith⟩
  · obtain ⟨x,y,z,q,hm,hl⟩ := aux 1 (-3) 0 (-4) (by decide) h (by unfold SunRows; omega)
    exact Or.inl ⟨x,-y,-q,z,by linarith,by linarith⟩
  · obtain ⟨x,y,z,q,hm,hl⟩ := aux 1 (-3) 0 4 (by decide) h (by unfold SunRows; omega)
    exact Or.inl ⟨x,-y,q,z,by linarith,by linarith⟩
  · obtain ⟨x,y,z,q,hm,hl⟩ := aux 1 (-3) 4 0 (by decide) h (by unfold SunRows; omega)
    exact Or.inl ⟨x,-y,z,q,by linarith,by linarith⟩
  · obtain ⟨x,y,z,q,hm,hl⟩ := aux 1 3 (-4) 0 (by decide) h (by unfold SunRows; omega)
    exact Or.inl ⟨x,y,-z,q,by linarith,by linarith⟩
  · obtain ⟨x,y,z,q,hm,hl⟩ := aux 1 3 0 (-4) (by decide) h (by unfold SunRows; omega)
    exact Or.inl ⟨x,y,-q,z,by linarith,by linarith⟩
  · obtain ⟨x,y,z,q,hm,hl⟩ := aux 1 3 0 4 (by decide) h (by unfold SunRows; omega)
    exact Or.inl ⟨x,y,q,z,by linarith,by linarith⟩
  · obtain ⟨x,y,z,q,hm,hl⟩ := aux 1 3 4 0 (by decide) h (by unfold SunRows; omega)
    exact Or.inl ⟨x,y,z,q,by linarith,by linarith⟩
  · obtain ⟨x,y,z,q,hm,hl⟩ := aux 1 5 0 0 (by decide) h (by unfold SunRows; omega)
    exact Or.inr ⟨y,x,z,q,by linarith,Or.inl (by linarith)⟩
  · obtain ⟨x,y,z,q,hm,hl⟩ := aux 3 (-3) (-2) (-2) (by decide) h (by unfold SunRows; omega)
    exact Or.inr ⟨x,-y,-z,-q,by linarith,Or.inr (by linarith)⟩
  · obtain ⟨x,y,z,q,hm,hl⟩ := aux 3 (-3) (-2) 2 (by decide) h (by unfold SunRows; omega)
    exact Or.inr ⟨x,-y,-z,q,by linarith,Or.inr (by linarith)⟩
  · obtain ⟨x,y,z,q,hm,hl⟩ := aux 3 (-3) 2 (-2) (by decide) h (by unfold SunRows; omega)
    exact Or.inr ⟨x,-y,z,-q,by linarith,Or.inr (by linarith)⟩
  · obtain ⟨x,y,z,q,hm,hl⟩ := aux 3 (-3) 2 2 (by decide) h (by unfold SunRows; omega)
    exact Or.inr ⟨x,-y,z,q,by linarith,Or.inr (by linarith)⟩

theorem sun_three_to_class (s u v w n : ℤ) (hn : s^2+u^2+v^2+w^2=26*n) :
    SunClass n s := by
  have he := sun_even_dot s u v w (by rw [hn]; exact ⟨13*n,by ring⟩)
  by_cases hu : s%2=u%2
  · exact sun_aligned s u v w n hn hu (by omega)
  by_cases hv : s%2=v%2
  · exact sun_aligned s v u w n (by linarith) hv (by omega)
  exact sun_aligned s w u v n (by linarith) (by omega) (by omega)

end Axiom.ResearchCases
