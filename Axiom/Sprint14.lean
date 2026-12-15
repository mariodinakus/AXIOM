import Axiom.Sprint13

namespace Axiom.Sprint14

open Axiom.Sprint13

-- Exact recourse lower bound for the fixed partial allocation in Sprint 13.
def changes4 (a b c d : Fin 3) : ℕ :=
  (if a = 1 then 0 else 1) + (if b = 0 then 0 else 1) +
  (if c = 0 then 0 else 1) + (if d = 2 then 0 else 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem efx_two_recourse_partial :
    efOK (![1,0,0,2] : Fin 4 → Fin 3) efVal4 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem efx_two_recourse_required :
    ∀ a b c d e : Fin 3,
      efOK (![a,b,c,d,e] : Fin 5 → Fin 3) efVal →
      2 ≤ changes4 a b c d := by decide

theorem efx_two_recourse_attained :
    efOK (![0,2,0,2,1] : Fin 5 → Fin 3) efVal ∧
    changes4 0 2 0 2 = 2 := by decide

-- Quaternion rotation numerators, with integer squared-norm factor.
def rotX (a b c d x y z : ℤ) :=
  (a^2+b^2-c^2-d^2)*x+2*(b*c-a*d)*y+2*(b*d+a*c)*z

def rotY (a b c d x y z : ℤ) :=
  2*(b*c+a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d-a*b)*z

def rotZ (a b c d x y z : ℤ) :=
  2*(b*d-a*c)*x+2*(c*d+a*b)*y+(a^2-b^2-c^2+d^2)*z

theorem quaternion_rotation_norm (a b c d x y z : ℤ) :
    rotX a b c d x y z ^ 2 + rotY a b c d x y z ^ 2 +
      rotZ a b c d x y z ^ 2 =
    (a^2+b^2+c^2+d^2)^2*(x^2+y^2+z^2) := by
  unfold rotX rotY rotZ
  ring

-- The inverse rotation is given by the conjugate quaternion.
theorem quaternion_inverse_x (a b c d x y z : ℤ) :
    rotX a (-b) (-c) (-d) (rotX a b c d x y z)
      (rotY a b c d x y z) (rotZ a b c d x y z) =
    (a^2+b^2+c^2+d^2)^2*x := by
  unfold rotX rotY rotZ
  ring

theorem quaternion_inverse_y (a b c d x y z : ℤ) :
    rotY a (-b) (-c) (-d) (rotX a b c d x y z)
      (rotY a b c d x y z) (rotZ a b c d x y z) =
    (a^2+b^2+c^2+d^2)^2*y := by
  unfold rotX rotY rotZ
  ring

theorem quaternion_inverse_z (a b c d x y z : ℤ) :
    rotZ a (-b) (-c) (-d) (rotX a b c d x y z)
      (rotY a b c d x y z) (rotZ a b c d x y z) =
    (a^2+b^2+c^2+d^2)^2*z := by
  unfold rotX rotY rotZ
  ring

end Axiom.Sprint14
