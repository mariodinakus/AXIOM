import Axiom.Sprint11

namespace Axiom.Sprint13

-- The two congruences modulo 13 determine the entire inverse lattice
-- modulo 13; parity is the only additional condition modulo 2.
theorem inverse_mod13 (a b c d : ℤ)
    (h₁ : (a-3*b-4*c)%13=0) (h₂ : (3*a+b-4*d)%13=0) :
    (4*a+c+3*d)%13=0 ∧ (4*b-3*c+d)%13=0 := by
  constructor <;> omega

theorem inverse_mod26 (a b c d : ℤ)
    (h₁ : (a-3*b-4*c)%13=0) (h₂ : (3*a+b-4*d)%13=0)
    (hp : a%2=b%2) (hq : c%2=d%2) :
    (a-3*b-4*c)%26=0 ∧ (3*a+b-4*d)%26=0 ∧
    (4*a+c+3*d)%26=0 ∧ (4*b-3*c+d)%26=0 := by
  obtain ⟨h₃,h₄⟩ := inverse_mod13 a b c d h₁ h₂
  exact ⟨by omega,by omega,by omega,by omega⟩

-- Exact integer additive valuations; no numerical approximations.
def efVal : Fin 3 → Fin 5 → ℕ :=
  ![![11,2,10,17,14],![5,5,2,4,12],![6,7,10,10,20]]

def efLoad {m : ℕ} (a : Fin m → Fin 3)
    (v : Fin 3 → Fin m → ℕ) (i j : Fin 3) : ℕ :=
  ∑ g : Fin m, if a g=j then v i g else 0

abbrev efOK {m : ℕ} (a : Fin m → Fin 3)
    (v : Fin 3 → Fin m → ℕ) : Prop :=
  ∀ i : Fin 3, ∀ g : Fin m,
    efLoad a v i (a g) ≤ efLoad a v i i + v i g

def efVal4 (i : Fin 3) (g : Fin 4) : ℕ :=
  efVal i ⟨g.val, by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem efx_no_fixed_order_extension :
    ∀ a b c d e : Fin 3,
      efOK (![a,b,c,d] : Fin 4 → Fin 3) efVal4 →
      ¬ efOK (![a,b,c,d,e] : Fin 5 → Fin 3) efVal := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem efx_complete_witness :
    efOK (![0,1,0,1,2] : Fin 5 → Fin 3) efVal := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem efx_partial_witness :
    efOK (![0,1,0,2] : Fin 4 → Fin 3) efVal4 := by
  decide

-- The two-state stochastic update contracts the difference geometrically.
theorem twoState_iterate (a b : ℝ) (x y : ℕ → ℝ)
    (hx : ∀ t, x (t+1) = Axiom.Sprint11.twoState a b (x t))
    (hy : ∀ t, y (t+1) = Axiom.Sprint11.twoState a b (y t)) (t : ℕ) :
    x t-y t=(1-a-b)^t*(x 0-y 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hx t,hy t,Axiom.Sprint11.twoState_error,ih,pow_succ]
    ring

end Axiom.Sprint13
