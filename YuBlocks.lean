module

public import YuResult

/-!
# The four summands in Figure 1 of Yu

All matrices are padded to four slim slots and three fat slots.
The two tables are the slim adjacency and the slim-to-fat incidence.
-/

@[expose] public section
namespace Yu
noncomputable section
open Finset Matrix

inductive Shape where
  | h2 | h5 | h7 | h9
open Shape

def slots : Shape → ℕ
  | h2 => 1
  | h5 | h7 => 3
  | h9 => 4

def slim : Shape → Fin 4 → Fin 4 → ℝ
  | h2 => ![![0,0,0,0], ![0,0,0,0], ![0,0,0,0], ![0,0,0,0]]
  | h5 => ![![0,0,0,0], ![0,0,1,0], ![0,1,0,0], ![0,0,0,0]]
  | h7 => ![![0,1,1,0], ![1,0,1,0], ![1,1,0,0], ![0,0,0,0]]
  | h9 => ![![0,1,0,1], ![1,0,0,0], ![0,0,0,1], ![1,0,1,0]]

def inc : Shape → Fin 4 → Fin 3 → ℝ
  | h2 => ![![1,1,0], ![0,0,0], ![0,0,0], ![0,0,0]]
  | h5 => ![![1,0,0], ![1,0,0], ![1,0,0], ![0,0,0]]
  | h7 => ![![0,1,0], ![1,0,0], ![1,0,0], ![0,0,0]]
  | h9 => ![![1,0,0], ![0,1,0], ![0,1,0], ![0,0,1]]

def shared (q : Shape) (i j : Fin 4) : ℝ :=
  ∑ z, inc q i z * inc q j z

def threshold : ℝ := 1 + Real.sqrt 2

def block (q : Shape) (i j : Fin 4) : ℝ :=
  (if i = j then threshold else 0) + slim q i j - shared q i j

theorem row_mass (q : Shape) (i : Fin 4) (hi : i.val < slots q) :
    0 < shared q i i := by
  cases q <;> fin_cases i <;> norm_num [slots] at hi
  all_goals norm_num [shared, inc, Fin.sum_univ_succ]

theorem path (a b c : ℝ) :
    0 ≤ Real.sqrt 2 * (a^2 + b^2 + c^2) + 2*a*(b+c) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  apply nonneg_of_mul_nonneg_left _ (show 0 < Real.sqrt 2 by positivity)
  nlinarith only [sq_nonneg (Real.sqrt 2*a+b+c),sq_nonneg (b-c),
    congrArg (· * (a^2+b^2+c^2)) hs, congrArg (· * a^2) hs]

theorem cycle (a b c d : ℝ) :
    0 ≤ Real.sqrt 2 * (a^2+b^2+c^2+d^2) + 2*(a*b+a*d-b*c+c*d) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  apply nonneg_of_mul_nonneg_left _ (show 0 < Real.sqrt 2 by positivity)
  nlinarith only [sq_nonneg (Real.sqrt 2*a+b+d),sq_nonneg (Real.sqrt 2*c-b+d),
    congrArg (· * (a^2+b^2+c^2+d^2)) hs, congrArg (· * (a^2+c^2)) hs]

set_option maxHeartbeats 1500000 in
theorem block_nonneg (q : Shape) (x : Fin 4 → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * block q i j * x j := by
  have hr : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hz (i : Fin 4) : 0 ≤ (1+Real.sqrt 2) * x i ^ 2 := by positivity
  cases q <;> norm_num [block, threshold, shared, slim, inc, Fin.sum_univ_succ]
  · linarith only [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (x 0)),hz 1,hz 2,hz 3]
  · linarith only [path (-x 0) (x 1) (x 2),hz 3]
  · linarith only [path (x 0) (x 1) (x 2),hz 3]
  · linarith only [cycle (x 0) (x 1) (x 2) (x 3)]

end
end Yu
