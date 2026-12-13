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


-- A perfect cuboid has at most one odd edge.
theorem cuboid_at_most_one_odd (a b c x y z : ℕ)
    (hab : a^2+b^2=x^2) (hac : a^2+c^2=y^2) (hbc : b^2+c^2=z^2) :
    ¬ (a % 2 = 1 ∧ b % 2 = 1) ∧ ¬ (a % 2 = 1 ∧ c % 2 = 1) ∧
      ¬ (b % 2 = 1 ∧ c % 2 = 1) := by
  have odd4 : ∀ n : ℕ, n % 2 = 1 → n % 4 = 1 ∨ n % 4 = 3 := by omega
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨h₁, h₂⟩
  · exact no_two_odd_squares a b x (odd4 a h₁) (odd4 b h₂) hab
  · exact no_two_odd_squares a c y (odd4 a h₁) (odd4 c h₂) hac
  · exact no_two_odd_squares b c z (odd4 b h₁) (odd4 c h₂) hbc

-- Classical residue class n = 2 mod 3:
-- 4/(3k+2) = 1/(3k+2) + 1/(k+1) + 1/((3k+2)(k+1)).
theorem straus_two_mod_three (k : ℕ) : Egyptian (3*k+2) := by
  refine ⟨3*k+2, k+1, (3*k+2)*(k+1), by omega, by omega, by positivity, ?_⟩
  push_cast
  have h₁ : (k : ℚ)+1 ≠ 0 := by positivity
  have h₂ : 3*(k : ℚ)+2 ≠ 0 := by positivity
  field_simp
  ring

-- Classical residue class n = 5 mod 8:
-- 4/(8k+5) = 1/(2k+2) + 1/((8k+5)(k+1)) + 1/(2(8k+5)(k+1)).
theorem straus_five_mod_eight (k : ℕ) : Egyptian (8*k+5) := by
  refine ⟨2*k+2, (8*k+5)*(k+1), 2*(8*k+5)*(k+1), by omega, by positivity,
    by positivity, ?_⟩
  push_cast
  have h₁ : (k : ℚ)+1 ≠ 0 := by positivity
  have h₂ : 8*(k : ℚ)+5 ≠ 0 := by positivity
  field_simp
  ring

-- Every n ≥ 2 outside the class 1 mod 24 has an elementary decomposition.
theorem straus_not_one_mod_24 (n : ℕ) (hn : 2 ≤ n) (h : n % 24 ≠ 1) :
    Egyptian n := by
  by_cases h2 : n % 2 = 0
  · have e : n = 2*(n/2) := by omega
    rw [e]; exact straus_even _ (by omega)
  by_cases h3 : n % 3 = 0
  · have e : n = 3*(n/3) := by omega
    rw [e]; exact straus_multiple_three _ (by omega)
  by_cases h4 : n % 4 = 3
  · have e : n = 4*(n/4)+3 := by omega
    rw [e]; exact straus_three_mod_four _
  by_cases h5 : n % 3 = 2
  · have e : n = 3*(n/3)+2 := by omega
    rw [e]; exact straus_two_mod_three _
  by_cases h6 : n % 8 = 5
  · have e : n = 8*(n/8)+5 := by omega
    rw [e]; exact straus_five_mod_eight _
  omega

-- Reduction (known): Erdős–Straus is equivalent to its prime cases p ≡ 1 mod 24.
-- This is a reformulation, not a proof of the conjecture.
theorem erdos_straus_iff_primes_one_mod_24 :
    ErdosStraus ↔ ∀ p : ℕ, p.Prime → p % 24 = 1 → Egyptian p := by
  constructor
  · intro h p hp _
    exact h p hp.two_le
  · intro h n hn
    have hp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    have hdvd := Nat.minFac_dvd n
    have hpos : 0 < n / Nat.minFac n :=
      Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
    have e : n = Nat.minFac n * (n / Nat.minFac n) :=
      (Nat.mul_div_cancel' hdvd).symm
    rw [e]
    apply straus_scale _ _ hpos
    by_cases h24 : Nat.minFac n % 24 = 1
    · exact h _ hp h24
    · exact straus_not_one_mod_24 _ hp.two_le h24

-- Lonely runner with the true circle metric (distance to nearest integer):
-- a single nonzero relative speed reaches the maximal distance 1/2.
noncomputable def distNearest (x : ℝ) : ℝ := |x - round x|

theorem one_runner_nearest (v : ℝ) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ distNearest (t*v) = 1/2 := by
  refine ⟨1/(2*|v|), by positivity, ?_⟩
  rcases lt_or_gt_of_ne hv with h | h
  · have hv' : 1/(2*|v|)*v = -1/2 := by
      rw [abs_of_neg h]; field_simp
    rw [hv', distNearest, round_eq]
    norm_num
  · have hv' : 1/(2*|v|)*v = 1/2 := by
      rw [abs_of_pos h]; field_simp
    rw [hv', distNearest, round_eq]
    norm_num

end Axiom
