import Axiom.SunPositive

namespace Axiom.ResearchCases

-- Norm-26 transfer. Sotomayor Pimentel, doi:10.5281/zenodo.22718412,
-- Lemma 3.2. The two classes use the same arithmetic alternative.
def SunClass (n s : ℤ) : Prop :=
  SunSigned n s ∨ ∃ u v r h : ℤ, u^2+v^2+r^2+h^2=n ∧
    (5*u+v=s ∨ 3*u+3*v+2*r+2*h=s)

set_option maxHeartbeats 1500000 in
theorem sun_mod_three (a b c : ℤ) (hs : (2*a^2+b^2+c^2)%3 ≠ 2) :
    3 ∣ a+b ∨ 3 ∣ a-b ∨ 3 ∣ a+c ∨ 3 ∣ a-c := by
  have residue (x : ℤ) : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  have sq (x : ℤ) : x^2%3 = ((x%3)*(x%3))%3 := by rw [pow_two,Int.mul_emod]
  have ha := sq a
  have hb := sq b
  have hc := sq c
  rcases residue a with ra|ra|ra <;> rcases residue b with rb|rb|rb <;>
    rcases residue c with rc|rc|rc <;> rw [ra] at ha <;> rw [rb] at hb <;>
    rw [rc] at hc <;> norm_num at ha hb hc <;> omega

set_option maxHeartbeats 1500000 in
theorem sun_transfer_B (n s u v r h : ℤ) (hn : u^2+v^2+r^2+h^2=n)
    (hl : 5*u+v=s) (hs : (n+s^2)%3≠2) : SunSigned n s := by
  have hm : (2*(u+v)^2+r^2+h^2)%3≠2 := by
    have e : n+s^2=2*(u+v)^2+r^2+h^2+3*(8*u^2+2*u*v) := by
      rw [← hn,← hl]
      ring
    omega
  rcases sun_mod_three (u+v) r h hm with hp|hp|hp|hp
  · obtain ⟨k,hk⟩ : 3 ∣ u-2*v+r := by omega
    refine ⟨-(r-k),v+2*k,u-k,h,?_,by omega⟩
    linear_combination hn - 2*k*hk
  · obtain ⟨k,hk⟩ : 3 ∣ u-2*v-r := by omega
    refine ⟨r+k,v+2*k,u-k,h,?_,by omega⟩
    linear_combination hn - 2*k*hk
  · obtain ⟨k,hk⟩ : 3 ∣ u-2*v+h := by omega
    refine ⟨-(h-k),v+2*k,u-k,r,?_,by omega⟩
    linear_combination hn - 2*k*hk
  · obtain ⟨k,hk⟩ : 3 ∣ u-2*v-h := by omega
    refine ⟨h+k,v+2*k,u-k,r,?_,by omega⟩
    linear_combination hn - 2*k*hk

set_option maxHeartbeats 1500000 in
theorem sun_transfer_C (n s u v r h : ℤ) (hn : u^2+v^2+r^2+h^2=n)
    (hl : 3*u+3*v+2*r+2*h=s) (hs : (n+s^2)%3≠2) : SunSigned n s := by
  have hm : (2*(r-h)^2+u^2+v^2)%3≠2 := by
    have e : n+s^2=2*(r-h)^2+u^2+v^2+
        3*(3*(u+v)^2+4*(u+v)*(r+h)+r^2+h^2+4*r*h) := by
      rw [← hn,← hl]
      ring
    omega
  rcases sun_mod_three (r-h) u v hm with hp|hp|hp|hp
  · obtain ⟨k,hk⟩ : 3 ∣ -u+h+2*r := by omega
    refine ⟨h-k,v,u+k,r-2*k,?_,by omega⟩
    linear_combination hn - 2*k*hk
  · obtain ⟨k,hk⟩ : 3 ∣ -u+r+2*h := by omega
    refine ⟨r-k,v,u+k,h-2*k,?_,by omega⟩
    linear_combination hn - 2*k*hk
  · obtain ⟨k,hk⟩ : 3 ∣ -v+h+2*r := by omega
    refine ⟨h-k,u,v+k,r-2*k,?_,by omega⟩
    linear_combination hn - 2*k*hk
  · obtain ⟨k,hk⟩ : 3 ∣ -v+r+2*h := by omega
    refine ⟨r-k,u,v+k,h-2*k,?_,by omega⟩
    linear_combination hn - 2*k*hk

theorem sun_transfer (n s : ℤ) (hs : (n+s^2)%3≠2)
    (hc : SunClass n s) : SunSigned n s := by
  rcases hc with ha | ⟨u,v,r,h,hn,hb|hd⟩
  · exact ha
  · exact sun_transfer_B n s u v r h hn hb hs
  · exact sun_transfer_C n s u v r h hn hd hs

def SunWindow (n t : ℕ) : Prop :=
  (25*(n:ℤ) ≤ ((t:ℤ)^2)^2 ∨ (2 ∣ (n:ℤ) ∧ 49*(n:ℤ) ≤ 2*((t:ℤ)^2)^2)) ∧
  ((n:ℤ)+((t:ℤ)^2)^2)%3 ≠ 2

theorem sun_window_rep (n t : ℕ) (hw : SunWindow n t)
    (hc : SunClass n ((t:ℤ)^2)) : SunRep n := by
  have hr := sun_transfer _ _ hw.2 hc
  rcases hw.1 with h|⟨he,h⟩
  · exact sun_sign_25 n t h hr
  · exact sun_sign_even n t he h hr

end Axiom.ResearchCases
