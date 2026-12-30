module

public import YuCap
public import Mathlib.Analysis.Real.Sqrt

/-!
# Every possible fat neighbor at vertex 4 gives a negative direction

Sixteen small integer vectors suffice to handle all 256 choices.
-/

@[expose] public section
namespace Yu

def tests : List (Cap ℤ) :=
  [⟨4, -2, -2, -5, 4, 4, -2, -2, 2⟩,
   ⟨1, -1, 1, -1, 2, 0, -1, 1, 1⟩,
   ⟨-1, 2, 0, 2, -1, 0, 1, 0, 0⟩,
   ⟨2, -1, -1, -2, 2, 2, 0, -1, 0⟩,
   ⟨-2, 1, 2, 3, -1, -2, 1, 0, 0⟩,
   ⟨1, -1, 0, -1, 2, 0, -1, 1, 0⟩,
   ⟨0, -1, 1, 0, 1, 0, 0, 0, 0⟩,
   ⟨0, 2, -1, 0, 0, 1, 2, -1, 0⟩,
   ⟨-1, 1, 1, 1, -1, -1, 1, 1, -1⟩,
   ⟨-2, 0, 2, 3, 0, -3, -1, 2, 0⟩,
   ⟨0, 0, 0, 0, 1, 1, 0, 0, 1⟩,
   ⟨-1, 0, 0, 1, 0, 0, 1, 1, -1⟩,
   ⟨-1, 1, 0, 1, 0, -1, 0, 1, 1⟩,
   ⟨-2, 1, 2, 1, 0, -2, 0, 1, 0⟩,
   ⟨3, 0, -2, -1, 3, 1, -1, 0, 1⟩,
   ⟨5, -1, -4, -7, 7, 5, -3, -2, 2⟩]

def bits (a b c d f g h i : Bool) : Cap ℤ :=
  ⟨a.toNat,b.toNat,c.toNat,d.toNat,1,f.toNat,g.toNat,h.toNat,i.toNat⟩

def fails (c x : Cap ℤ) : Bool :=
  decide (29 * norm2 x + 12 * adj x < 12 * dot c x ^ 2)

set_option maxHeartbeats 10000000 in
theorem all_columns : ∀ a b c d f g h i : Bool,
    tests.any (fails (bits a b c d f g h i)) = true := by
  decide +kernel

noncomputable def lift (v : Cap ℤ) : Cap ℝ :=
  ⟨v.a,v.b,v.c,v.d,v.e,v.f,v.g,v.h,v.i⟩

theorem obstruction (a b c d f g h i : Bool) :
    ∃ x : Cap ℝ, (1 + Real.sqrt 2) * norm2 x + adj x <
      dot (lift (bits a b c d f g h i)) x ^ 2 := by
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp (all_columns a b c d f g h i)
  let w := bits a b c d f g h i
  have hw : 29 * norm2 x + 12 * adj x < 12 * dot w x ^ 2 := of_decide_eq_true hx
  have hr : 29 * norm2 (lift x) + 12 * adj (lift x) < 12 * dot (lift w) (lift x) ^ 2 := by
    unfold norm2 adj dot at hw
    simp only [lift, norm2, adj, dot]
    exact_mod_cast hw
  refine ⟨lift x, ?_⟩
  have hs : 12 * (1 + Real.sqrt 2) < 29 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  change (1 + Real.sqrt 2) * norm2 (lift x) + adj (lift x) < dot (lift w) (lift x) ^ 2
  linarith only [hr, mul_le_mul_of_nonneg_right hs.le (mass (lift x))]

end Yu
