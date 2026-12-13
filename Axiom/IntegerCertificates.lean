import Axiom.NumberTheory
import Axiom.Graphs
import Axiom.ResearchCases

namespace Axiom

-- Integer certificate for splitting the residual d/N into two unit fractions.
-- Both divisibility tests are necessary (N and d need not be coprime).
def ResidualPair (N d : ℕ) : Prop :=
  ∃ a b : ℕ, a*b = N^2 ∧ d ∣ N+a ∧ d ∣ N+b

theorem residual_pair_iff (N d : ℕ) (hN : 0 < N) (hd : 0 < d) :
    ResidualPair N d ↔ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ d*y*z = N*(y+z) := by
  constructor
  · rintro ⟨a,b,hab,⟨y,hy⟩,⟨z,hz⟩⟩
    have hpos : 0 < y := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hy; omega)
    have hpos' : 0 < z := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hz; omega)
    refine ⟨y,z,hpos,hpos',mul_left_cancel₀ hd.ne' ?_⟩
    calc
      d * (d*y*z) = (d*y)*(d*z) := by ring
      _ = (N+a)*(N+b) := by rw [← hy,← hz]
      _ = N*((N+a)+(N+b)) := by nlinarith
      _ = d*(N*(y+z)) := by rw [hy,hz]; ring
  · rintro ⟨y,z,hy,hz,he⟩
    have h₁ : N ≤ d*y := by
      by_contra! h
      have hh := Nat.mul_lt_mul_of_pos_right h hz
      nlinarith
    have h₂ : N ≤ d*z := by
      by_contra! h
      have hh := Nat.mul_lt_mul_of_pos_right h hy
      nlinarith
    let a := d*y-N
    let b := d*z-N
    have ha : N+a = d*y := Nat.add_sub_of_le h₁
    have hb : N+b = d*z := Nat.add_sub_of_le h₂
    refine ⟨a,b,?_,⟨y,ha⟩,⟨z,hb⟩⟩
    have ht : (N+a)*(N+b) = N*((N+a)+(N+b)) := by
      rw [ha,hb]
      calc
        (d*y)*(d*z) = d*(d*y*z) := by ring
        _ = N*(d*y+d*z) := by rw [he]; ring
    nlinarith

theorem egyptian_from_pair (n x d : ℕ) (hn : 0 < n) (hx : 0 < x)
    (hd : 0 < d) (he : n+d = 4*x) (hp : ResidualPair (n*x) d) : Egyptian n := by
  obtain ⟨y,z,hy,hz,hf⟩ := (residual_pair_iff (n*x) d (Nat.mul_pos hn hx) hd).mp hp
  refine ⟨x,y,z,hx,hy,hz,straus_factor_certificate n x y z d
    (by exact_mod_cast hn) (by exact_mod_cast hx) (by exact_mod_cast hy)
    (by exact_mod_cast hz) ?_ ?_⟩
  · have hh : (n : ℚ)+d=4*x := by exact_mod_cast he
    linarith
  · exact_mod_cast hf

-- Nonzero squares mod 5 have two possible residues. Three edges
-- coprime to 5 would give a repeated residue, impossible on a face.
theorem square_mod_five (a : ℕ) : a^2%5=0 ∨ a^2%5=1 ∨ a^2%5=4 := by
  rw [Nat.pow_mod]
  have h : a%5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases (a%5) <;> decide

set_option maxHeartbeats 1500000 in
theorem cuboid_five (a b c x y z : ℕ)
    (hab : a^2+b^2=x^2) (hac : a^2+c^2=y^2) (hbc : b^2+c^2=z^2) :
    a%5=0 ∨ b%5=0 ∨ c%5=0 := by
  have h (u : ℕ) : u%5=0 ∨ u^2%5=1 ∨ u^2%5=4 := by
    rw [Nat.pow_mod]
    have hm : u%5 < 5 := Nat.mod_lt _ (by decide)
    interval_cases (u%5) <;> decide
  have hx := square_mod_five x
  have hy := square_mod_five y
  have hz := square_mod_five z
  rw [← hab,Nat.add_mod] at hx
  rw [← hac,Nat.add_mod] at hy
  rw [← hbc,Nat.add_mod] at hz
  have ha := h a
  have hb := h b
  have hc := h c
  omega

-- A pair of vertices with two different common neighbours suffices.
set_option maxHeartbeats 1500000 in
theorem powerCycle_common_neighbours {n : ℕ} (adj : Fin n → Fin n → Prop)
    (hs : ∀ i j, adj i j ↔ adj j i) (hi : ∀ i, ¬ adj i i)
    (a b x y : Fin n) (hab : a ≠ b) (hxy : x ≠ y)
    (hax : adj a x) (hay : adj a y) (hbx : adj b x) (hby : adj b y) :
    PowerCycle adj := by
  have ax : a ≠ x := by rintro rfl; exact hi _ hax
  have ay : a ≠ y := by rintro rfl; exact hi _ hay
  have bx : b ≠ x := by rintro rfl; exact hi _ hbx
  have by' : b ≠ y := by rintro rfl; exact hi _ hby
  let f : Fin 4 → Fin n := ![a,x,b,y]
  refine ⟨2,by decide,f,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,hab,hab.symm,hxy,hxy.symm,ax,ax.symm,ay,ay.symm,bx,bx.symm,by',by'.symm]
  · have hxb := (hs b x).mp hbx
    have hya := (hs a y).mp hay
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h <;> simp [f,hax,hxb,hby,hya]

namespace ResearchCases

-- Consecutive triples in Pascal's triangle have an exact curvature condition.
set_option maxHeartbeats 1000000 in
theorem pascal_consecutive_condition (n k : ℕ) (hk : k+2 ≤ n)
    (hap : n.choose k + n.choose (k+2) = 2*n.choose (k+1)) :
    ((n : ℤ)-2*k-1)^2 = 3*n-4*k-1 := by
  have h₁ : (n.choose (k+1) : ℤ)*(k+1) = n.choose k*((n : ℤ)-k) := by
    have h := congrArg (fun t : ℕ => (t : ℤ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub (show k ≤ n by omega)] at h
    exact h
  have h₂ : (n.choose (k+2) : ℤ)*(k+2) = n.choose (k+1)*((n : ℤ)-k-1) := by
    have h := congrArg (fun t : ℕ => (t : ℤ)) (Nat.choose_succ_right_eq n (k+1))
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at h
    push_cast at h
    convert h using 1 <;> ring
  have he : (n.choose k : ℤ) + n.choose (k+2) = 2*n.choose (k+1) := by exact_mod_cast hap
  have hp : (0 : ℤ) < n.choose (k+1) := by exact_mod_cast Nat.choose_pos (show k+1 ≤ n by omega)
  apply mul_left_cancel₀ hp.ne'
  linear_combination ((k : ℤ)+2)*h₁ - ((n : ℤ)-k)*h₂ + ((n : ℤ)-k)*((k : ℤ)+2)*he

-- All rows at once. The general target also permits gaps between indices.
theorem pascal_no_four_consecutive (n k : ℕ) (hk : k+3 ≤ n) :
    ¬ (n.choose k + n.choose (k+2) = 2*n.choose (k+1) ∧
       n.choose (k+1) + n.choose (k+3) = 2*n.choose (k+2)) := by
  rintro ⟨h₁,h₂⟩
  have ha := pascal_consecutive_condition n k (by omega) h₁
  have hb := pascal_consecutive_condition n (k+1) hk h₂
  push_cast at hb
  have he : (n : ℤ)-2*k-1 = 2 := by nlinarith
  rw [he] at ha
  have hn : (0 : ℤ) ≤ k := by positivity
  linarith

end ResearchCases
end Axiom
