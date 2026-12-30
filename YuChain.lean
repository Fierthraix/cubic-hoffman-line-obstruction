module

public import YuObstruction

/-!
# Quadratic forms on arbitrary chains of linked triangle pairs

The right end consists of a sequence of cells and a final cap.
Each adjacent pair contributes twice the product at their ports.
-/

@[expose] public section
namespace Yu

structure Cell where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

noncomputable def Cell.size (x : Cell) :=
  x.a^2+x.b^2+x.c^2+x.d^2+x.e^2+x.f^2

noncomputable def Cell.form (x : Cell) :=
  2*(x.a*x.b+x.a*x.c+x.b*x.c+x.d*x.e+x.d*x.f+x.e*x.f+x.b*x.e+x.c*x.f)

theorem Cell.bound (x : Cell) :
    0 ≤ 43*x.size + 18*(x.form - x.a^2 - x.d^2) := by
  have h : 43*x.size + 18*(x.form - x.a^2 - x.d^2) =
      7*x.size + 18*((x.a+x.b+x.c)^2 + (x.d+x.e+x.f)^2 +
        (x.b+x.e)^2 + (x.c+x.f)^2) := by
    unfold size form
    ring
  rw [h]
  unfold size
  positivity

/-- Treat the empty list as a right cap with its port exposed. -/
noncomputable def cost (r : Cap ℝ) (s : ℝ) : List Cell → ℝ
  | [] => s*norm2 r + adj r
  | x :: xs => s*x.size + x.form + 2*x.d*(match xs with
      | [] => r.i
      | y::_ => y.a) + cost r s xs

noncomputable def port (r : Cap ℝ) : List Cell → ℝ
  | [] => r.i
  | x::_ => x.a

noncomputable def shift (l r : Cap ℝ) (s : ℝ) (xs : List Cell) : ℝ :=
  s*norm2 l + adj l + 2*l.i*port r xs + cost r s xs

theorem cost_cons (r : Cap ℝ) (s : ℝ) (x : Cell) (xs : List Cell) :
    cost r s (x::xs) = s*x.size + x.form + 2*x.d*port r xs + cost r s xs := by
  cases xs <;> rfl

theorem tail_bound (r : Cap ℝ) (xs : List Cell) :
    (port r xs)^2 ≤ cost r (43/18) xs := by
  induction xs with
  | nil =>
    rw [cost, port]
    linarith only [lower r]
  | cons x xs ih =>
    rw [cost_cons, port]
    linarith only [x.bound, ih, sq_nonneg (x.d + port r xs)]

theorem chain_bound (l r : Cap ℝ) (xs : List Cell) : 0 ≤ shift l r (43/18) xs := by
  unfold shift
  linarith only [lower l, tail_bound r xs, sq_nonneg (l.i + port r xs)]

noncomputable def emptyCell : Cell := ⟨0,0,0,0,0,0⟩
noncomputable def emptyCap : Cap ℝ := ⟨0,0,0,0,0,0,0,0,0⟩

theorem zeros (k : ℕ) (s : ℝ) :
    port emptyCap (List.replicate k emptyCell) = 0 ∧
    cost emptyCap s (List.replicate k emptyCell) = 0 := by
  induction k with
  | zero => simp [port, cost, norm2, dot, adj, emptyCap]
  | succ k ih =>
    rw [List.replicate_succ, cost_cons, port, ih.2]
    simp [emptyCell, Cell.form, Cell.size]

theorem supported (k : ℕ) (l : Cap ℝ) (s : ℝ) :
    shift l emptyCap s (List.replicate k emptyCell) = s * norm2 l + adj l := by
  simp [shift, (zeros k s).1, (zeros k s).2]

theorem chain_upper (k : ℕ) :
    shift negative emptyCap 2 (List.replicate k emptyCell) < 0 := by
  rw [supported, add_comm]
  exact upper

/-- Any additional fat columns contribute a nonnegative term `residual`
on vectors supported on the left cap. -/
theorem no_extension (k : ℕ) (a b c d f g h i : Bool)
    (residual : Cap ℝ → ℝ) (hr : ∀ x, 0 ≤ residual x) :
    ¬ ∀ x, dot (lift (bits a b c d f g h i)) x ^ 2 + residual x ≤
      shift x emptyCap (1 + Real.sqrt 2) (List.replicate k emptyCell) := by
  obtain ⟨x, hx⟩ := obstruction a b c d f g h i
  intro h'
  specialize h' x
  rw [supported] at h'
  exact hx.not_ge ((le_add_of_nonneg_right (hr x)).trans h')

end Yu
