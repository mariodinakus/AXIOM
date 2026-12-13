import Mathlib
namespace Axiom

-- Classical perfect cuboid equations; all lengths strictly positive.
def PerfectCuboid : Prop :=
  ∃ a b c x y z w : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    a^2+b^2=x^2 ∧ a^2+c^2=y^2 ∧ b^2+c^2=z^2 ∧ a^2+b^2+c^2=w^2

-- Known obstruction: the sum of two odd squares cannot be a square.
theorem square_mod_four (n : ℕ) : n^2 % 4 = 0 ∨ n^2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have h : n % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases (n % 4) <;> decide

theorem no_two_odd_squares (a b c : ℕ) (ha : a % 4 = 1 ∨ a % 4 = 3)
    (hb : b % 4 = 1 ∨ b % 4 = 3) : a^2 + b^2 ≠ c^2 := by
  intro h
  have ha' : a^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    rcases ha with ha | ha <;> rw [ha] <;> decide
  have hb' : b^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    rcases hb with hb | hb <;> rw [hb] <;> decide
  have hh := congrArg (fun n : ℕ => n % 4) h
  change (a^2 + b^2) % 4 = c^2 % 4 at hh
  rw [Nat.add_mod, ha', hb'] at hh
  rcases square_mod_four c with hc | hc <;> omega

-- Rational form of Erdős–Straus, with positive integer denominators.
def Egyptian (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

def ErdosStraus : Prop := ∀ n : ℕ, 2 ≤ n → Egyptian n

-- Standard families: 4/(2k) = 1/k+1/(2k)+1/(2k).
theorem straus_even (k : ℕ) (hk : 0 < k) : Egyptian (2*k) := by
  refine ⟨k, 2*k, 2*k, hk, by omega, by omega, ?_⟩
  have hq : (k : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  push_cast
  field_simp
  <;> ring

-- 4/(3k) = 1/k + 1/(6k) + 1/(6k).
theorem straus_multiple_three (k : ℕ) (hk : 0 < k) : Egyptian (3*k) := by
  refine ⟨k, 6*k, 6*k, hk, by omega, by omega, ?_⟩
  have hq : (k : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  push_cast
  field_simp
  <;> ring

-- One relative runner; full conjecture has multiple simultaneous constraints.
theorem one_runner (v : ℝ) (hv : v ≠ 0) : ∃ t : ℝ, t*v = 1/2 := by
  refine ⟨1/(2*v), ?_⟩
  field_simp
  <;> ring


-- Classical residue class n = 3 mod 4.
theorem straus_three_mod_four (k : ℕ) : Egyptian (4*k+3) := by
  refine ⟨k+1, 2*(k+1)*(4*k+3), 2*(k+1)*(4*k+3), by omega, by positivity, by positivity, ?_⟩
  push_cast
  have h₁ : (k : ℚ)+1 ≠ 0 := by positivity
  have h₂ : 4*(k : ℚ)+3 ≠ 0 := by positivity
  field_simp
  <;> ring

-- A solution propagates to all positive multiples.
theorem straus_scale (n k : ℕ) (hk : 0 < k) (h : Egyptian n) : Egyptian (n*k) := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := h
  refine ⟨x*k,y*k,z*k,Nat.mul_pos hx hk,Nat.mul_pos hy hk,Nat.mul_pos hz hk,?_⟩
  simp only [Nat.cast_mul, ← div_div]
  rw [he, add_div, add_div]

-- A perfect cuboid cannot have even two odd edges.
theorem cuboid_first_pair_obstruction (a b x : ℕ) (h : a^2+b^2=x^2) :
    ¬ ((a % 4 = 1 ∨ a % 4 = 3) ∧ (b % 4 = 1 ∨ b % 4 = 3)) := by
  rintro ⟨ha,hb⟩
  exact no_two_odd_squares a b x ha hb h

-- A single runner at positive time (absolute speed formulation).
theorem one_runner_positive (v : ℝ) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t*|v| = 1/2 := by
  have ha : 0 < |v| := abs_pos.mpr hv
  refine ⟨1/(2*|v|), by positivity, ?_⟩
  have hn : |v| ≠ 0 := ne_of_gt ha
  field_simp
  <;> ring


-- Standard constructive congruence reductions; not new solutions.
theorem straus_two_mod_three (k : ℕ) : Egyptian (3*k+2) := by
  refine ⟨k+1, 3*k+2, (k+1)*(3*k+2), by omega, by omega, by positivity, ?_⟩
  push_cast
  have h₁ : (k : ℚ)+1 ≠ 0 := by positivity
  have h₂ : 3*(k : ℚ)+2 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem straus_five_mod_eight (k : ℕ) : Egyptian (8*k+5) := by
  refine ⟨2*(k+1), (k+1)*(8*k+5), 2*(k+1)*(8*k+5), by positivity, by positivity, by positivity, ?_⟩
  push_cast
  have h₁ : (k : ℚ)+1 ≠ 0 := by positivity
  have h₂ : 8*(k : ℚ)+5 ≠ 0 := by positivity
  field_simp
  <;> ring

-- All residue classes except 1 mod 24 are covered.
theorem straus_outside_one_mod_24 (n : ℕ) (hn : 2 ≤ n) (hr : n % 24 ≠ 1) :
    Egyptian n := by
  by_cases h₂ : n % 2 = 0
  · have h : n = 2*(n/2) := by omega
    rw [h]
    exact straus_even _ (by omega)
  by_cases h₃ : n % 3 = 0
  · have h : n = 3*(n/3) := by omega
    rw [h]
    exact straus_multiple_three _ (by omega)
  by_cases h₄ : n % 3 = 2
  · have h : n = 3*(n/3)+2 := by omega
    rw [h]
    exact straus_two_mod_three _
  by_cases h₅ : n % 4 = 3
  · have h : n = 4*(n/4)+3 := by omega
    rw [h]
    exact straus_three_mod_four _
  by_cases h₆ : n % 8 = 5
  · have h : n = 8*(n/8)+5 := by omega
    rw [h]
    exact straus_five_mod_eight _
  omega

theorem straus_remaining_class :
    ErdosStraus ↔ (∀ n : ℕ, 2 ≤ n → n % 24 = 1 → Egyptian n) := by
  constructor
  · intro h n hn _
    exact h n hn
  · intro h n hn
    by_cases hr : n % 24 = 1
    · exact h n hn hr
    · exact straus_outside_one_mod_24 n hn hr

theorem square_mod_three (n : ℕ) : n^2 % 3 = 0 ∨ n^2 % 3 = 1 := by
  rw [Nat.pow_mod]
  have h : n % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases (n % 3) <;> decide

theorem cuboid_pair_mod_three (a b c : ℕ) (ha : a % 3 ≠ 0)
    (hb : b % 3 ≠ 0) : a^2+b^2 ≠ c^2 := by
  intro he
  have ha' : a^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have h : a % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases (a % 3) <;> omega
  have hb' : b^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have h : b % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases (b % 3) <;> omega
  have hh := congrArg (fun x : ℕ => x % 3) he
  change (a^2+b^2)%3 = c^2%3 at hh
  rw [Nat.add_mod,ha',hb'] at hh
  rcases square_mod_three c with hc | hc <;> omega


-- Classical congruence families modulo 120.
theorem straus_73_mod_120 (k : ℕ) : Egyptian (120*k+73) := by
  refine ⟨2*(18*k+11), 5*(18*k+11)*(120*k+73), 10*(18*k+11), by positivity, by positivity, by positivity, ?_⟩
  push_cast
  have h₁ : 18*(k : ℚ)+11 ≠ 0 := by positivity
  have h₂ : 120*(k : ℚ)+73 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem straus_97_mod_120 (k : ℕ) : Egyptian (120*k+97) := by
  refine ⟨5*(6*k+5), 2*(6*k+5)*(120*k+97), 10*(6*k+5)*(120*k+97), by positivity, by positivity, by positivity, ?_⟩
  push_cast
  have h₁ : 6*(k : ℚ)+5 ≠ 0 := by positivity
  have h₂ : 120*(k : ℚ)+97 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem straus_25_mod_120 (k : ℕ) : Egyptian (120*k+25) := by
  have h : Egyptian (5*(24*k+5)) := straus_scale 5 _ (by positivity) (straus_five_mod_eight 0)
  convert h using 1 <;> omega

theorem straus_outside_two_mod_120 (n : ℕ) (hn : 2 ≤ n)
    (h₁ : n % 120 ≠ 1) (h₂ : n % 120 ≠ 49) : Egyptian n := by
  by_cases h : n % 24 = 1
  · have hc : n % 120 = 25 ∨ n % 120 = 73 ∨ n % 120 = 97 := by omega
    rcases hc with h25 | h73 | h97
    · have he : n = 120*(n/120)+25 := by omega
      rw [he]
      exact straus_25_mod_120 _
    · have he : n = 120*(n/120)+73 := by omega
      rw [he]
      exact straus_73_mod_120 _
    · have he : n = 120*(n/120)+97 := by omega
      rw [he]
      exact straus_97_mod_120 _
  · exact straus_outside_one_mod_24 n hn h

theorem straus_remaining_mod_120 :
    ErdosStraus ↔ (∀ n : ℕ, 2 ≤ n → (n % 120 = 1 ∨ n % 120 = 49) → Egyptian n) := by
  constructor
  · intro h n hn _
    exact h n hn
  · intro h n hn
    by_cases h₁ : n % 120 = 1
    · exact h n hn (Or.inl h₁)
    by_cases h₂ : n % 120 = 49
    · exact h n hn (Or.inr h₂)
    exact straus_outside_two_mod_120 n hn h₁ h₂

-- In a cuboid, at least two edges must be multiples of three.
theorem cuboid_two_multiples_three (a b c x y z : ℕ)
    (hxy : a^2+b^2=x^2) (hxz : a^2+c^2=y^2) (hyz : b^2+c^2=z^2) :
    (a%3=0 ∧ b%3=0) ∨ (a%3=0 ∧ c%3=0) ∨ (b%3=0 ∧ c%3=0) := by
  by_cases ha : a%3=0
  · by_cases hb : b%3=0
    · exact Or.inl ⟨ha,hb⟩
    · have hc : c%3=0 := by
        by_contra hc
        exact cuboid_pair_mod_three b c z hb hc hyz
      exact Or.inr (Or.inl ⟨ha,hc⟩)
  · have hb : b%3=0 := by
      by_contra hb
      exact cuboid_pair_mod_three a b x ha hb hxy
    have hc : c%3=0 := by
      by_contra hc
      exact cuboid_pair_mod_three a c y ha hc hxz
    exact Or.inr (Or.inr ⟨hb,hc⟩)


-- Additional classical identities for the Mordell reduction.
theorem straus_three_mod_seven (k : ℕ) : Egyptian (7*k+3) := by
  refine ⟨2*k+1, 2*(7*k+3), 2*(7*k+3)*(2*k+1), by positivity, by positivity, by positivity, ?_⟩
  push_cast
  have h₁ : 2*(k : ℚ)+1 ≠ 0 := by positivity
  have h₂ : 7*(k : ℚ)+3 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem straus_five_mod_seven (k : ℕ) : Egyptian (7*k+5) := by
  refine ⟨2*(k+1), 2*(7*k+5), (7*k+5)*(k+1), by positivity, by positivity, by positivity, ?_⟩
  push_cast
  have h₁ : (k : ℚ)+1 ≠ 0 := by positivity
  have h₂ : 7*(k : ℚ)+5 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem straus_six_mod_seven (k : ℕ) : Egyptian (7*k+6) := by
  refine ⟨2*k+2, 2*(7*k+6), (7*k+6)*(2*k+2), by positivity, by positivity, by positivity, ?_⟩
  push_cast
  have h₁ : 2*(k : ℚ)+2 ≠ 0 := by positivity
  have h₂ : 7*(k : ℚ)+6 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem straus_multiple_seven (k : ℕ) (hk : 0 < k) : Egyptian (7*k) :=
  straus_scale 7 k hk (straus_three_mod_four 1)

def MordellClass (n : ℕ) : Prop :=
  n%840=1 ∨ n%840=121 ∨ n%840=169 ∨ n%840=289 ∨ n%840=361 ∨ n%840=529

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem straus_outside_mordell (n : ℕ) (hn : 2 ≤ n) (hr : ¬ MordellClass n) :
    Egyptian n := by
  by_cases h0 : n%7=0
  · have he : n=7*(n/7) := by omega
    rw [he]
    exact straus_multiple_seven _ (by omega)
  by_cases h3 : n%7=3
  · have he : n=7*(n/7)+3 := by omega
    rw [he]
    exact straus_three_mod_seven _
  by_cases h5 : n%7=5
  · have he : n=7*(n/7)+5 := by omega
    rw [he]
    exact straus_five_mod_seven _
  by_cases h6 : n%7=6
  · have he : n=7*(n/7)+6 := by omega
    rw [he]
    exact straus_six_mod_seven _
  have h120 : n%840%120=n%120 := Nat.mod_mod_of_dvd _ (by decide)
  have h7 : n%840%7=n%7 := Nat.mod_mod_of_dvd _ (by decide)
  unfold MordellClass at hr
  have cert : ∀ r : Fin 840,
      (r.val%120=1 ∨ r.val%120=49) →
      r.val%7≠0 → r.val%7≠3 → r.val%7≠5 → r.val%7≠6 →
      r.val=1 ∨ r.val=121 ∨ r.val=169 ∨ r.val=289 ∨ r.val=361 ∨ r.val=529 := by
    decide
  have hc : ¬ (n%120=1 ∨ n%120=49) := by
    intro he
    have he' : n%840%120=1 ∨ n%840%120=49 := by
      rw [h120]
      exact he
    have hf := cert ⟨n%840, Nat.mod_lt _ (by decide)⟩ he'
      (by change n%840%7 ≠ 0; rw [h7]; exact h0)
      (by change n%840%7 ≠ 3; rw [h7]; exact h3)
      (by change n%840%7 ≠ 5; rw [h7]; exact h5)
      (by change n%840%7 ≠ 6; rw [h7]; exact h6)
    exact hr hf
  exact straus_outside_two_mod_120 n hn (fun h => hc (Or.inl h)) (fun h => hc (Or.inr h))

theorem straus_mordell_equivalence :
    ErdosStraus ↔ (∀ n : ℕ, 2 ≤ n → MordellClass n → Egyptian n) := by
  constructor
  · intro h n hn _
    exact h n hn
  · intro h n hn
    by_cases hr : MordellClass n
    · exact h n hn hr
    · exact straus_outside_mordell n hn hr

-- Explicit factor-pair certificate useful in searching the hard classes.
-- Polynomial form avoids subtraction in natural arithmetic.
theorem straus_factor_certificate (n x y z d : ℚ)
    (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hd : d=4*x-n) (hf : d*y*z=n*x*(y+z)) :
    4/n=1/x+1/y+1/z := by
  have hn' := ne_of_gt hn
  have hx' := ne_of_gt hx
  have hy' := ne_of_gt hy
  have hz' := ne_of_gt hz
  field_simp
  rw [hd] at hf
  nlinarith [hf]


-- Positive multiples inherit solutions; it suffices to treat the primes
-- in the six remaining Mordell classes.
theorem straus_prime_mordell_equivalence :
    ErdosStraus ↔ (∀ p : ℕ, Nat.Prime p → MordellClass p → Egyptian p) := by
  constructor
  · intro h p hp _
    exact h p hp.two_le
  · intro h n hn
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    obtain ⟨k,hk⟩ := hpn
    have hkpos : 0 < k := by
      by_contra hnpos
      have hkzero : k = 0 := by omega
      simp [hkzero] at hk
      omega
    have hep : Egyptian p := by
      by_cases hr : MordellClass p
      · exact h p hp hr
      · exact straus_outside_mordell p hp.two_le hr
    rw [hk]
    exact straus_scale p k hkpos hep


-- Two relative runners with speeds v and 2v: an exact witness at t=1/(3v).
-- Distance to every integer is at least one third for both positions.
theorem third_integer_distance (z : ℤ) :
    (1/3 : ℝ) ≤ |(1/3 : ℝ)-(z : ℝ)| ∧
    (1/3 : ℝ) ≤ |(2/3 : ℝ)-(z : ℝ)| := by
  by_cases hz : z ≤ 0
  · have h : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    rw [abs_of_nonneg (by linarith : 0 ≤ (1/3 : ℝ)-(z : ℝ)),
      abs_of_nonneg (by linarith : 0 ≤ (2/3 : ℝ)-(z : ℝ))]
    constructor <;> linarith
  · have hz' : 1 ≤ z := by omega
    have h : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz'
    rw [abs_of_nonpos (by linarith : (1/3 : ℝ)-(z : ℝ) ≤ 0),
      abs_of_nonpos (by linarith : (2/3 : ℝ)-(z : ℝ) ≤ 0)]
    constructor <;> linarith

theorem harmonic_two_runners (v : ℝ) (hv : 0 < v) :
    ∃ t : ℝ, 0 < t ∧ ∀ z : ℤ,
      (1/3 : ℝ) ≤ |t*v-(z : ℝ)| ∧
      (1/3 : ℝ) ≤ |t*(2*v)-(z : ℝ)| := by
  refine ⟨1/(3*v),by positivity,?_⟩
  have hn := ne_of_gt hv
  have h₁ : 1/(3*v)*v = 1/3 := by field_simp
  have h₂ : 1/(3*v)*(2*v) = 2/3 := by field_simp
  intro z
  rw [h₁,h₂]
  exact third_integer_distance z

end Axiom
