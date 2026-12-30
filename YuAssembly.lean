module

public import YuModels

/-!
# Arbitrarily long connected cubic chains as Mathlib simple graphs
-/

@[expose] public section
namespace Yu
noncomputable section
open Finset Sum SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V]

def Right (k : ℕ) (B : Piece V) (b : V) : Prop :=
  Fintype.card V = 9 + 6*k ∧
  (∀ j, (B.nbr j).card = if j = b then 2 else 3) ∧
  ∀ x : V → ℝ, (x b)^2 ≤ quadratic B (43/18) x

theorem start : Right 0 capPiece 8 := by
  refine ⟨by simp, (by intro i; rw [cap_degree]; by_cases h : i = 8 <;> simp [h]), fun x => ?_⟩
  rw [cap_form]
  have h := lower (toCap x)
  change 0 ≤ 43 * norm2 (toCap x) + 18 * (adj (toCap x) - (x 8)^2) at h
  linarith only [h]

theorem extend {k : ℕ} (B : Piece V) (b : V) (hb : Right k B b) :
    Right (k+1) (link cellPiece B 3 b) (inl 0) := by
  obtain ⟨n,d,f⟩ := hb
  refine ⟨by simp [n]; omega, ?_, fun x => ?_⟩
  · rintro (i | j)
    · rw [size_left, cell_degree]
      by_cases h : i = 0
      · simp [h]
      · by_cases h' : i = 3 <;> simp [h, h']
    · rw [size_right, d]
      by_cases h : j = b <;> simp [h]
  · rw [joined, cell_form]
    have hy := Cell.bound (toCell (x ∘ inl))
    let v := toCell (x ∘ inl)
    change 0 ≤ 43*v.size + 18*(v.form - (x (inl 0))^2 - (x (inl 3))^2) at hy
    have hz : x (inr b)^2 ≤ quadratic B (43/18) (x ∘ inr) := f (x ∘ inr)
    linarith only [hy, hz, sq_nonneg (x (inl 3) + x (inr b))]

theorem tail_exists (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (B : Piece V) (b : V), Right k B b := by
  induction k with
  | zero => exact ⟨_, inferInstance, _, _, start⟩
  | succ k ih =>
    obtain ⟨W, inst, B,b,hb⟩ := ih
    exact ⟨_,inferInstance,_,_,extend B b hb⟩

theorem complete_degree {k : ℕ} (B : Piece V) (b : V) (hb : Right k B b) :
    ∀ i, ((link capPiece B 8 b).nbr i).card = 3 := by
  rintro (i | j)
  · rw [size_left, cap_degree]
    by_cases h : i = 8 <;> simp [h]
  · rw [size_right, hb.2.1]
    by_cases h : j = b <;> simp [h]

theorem complete_lower {k : ℕ} (B : Piece V) (b : V) (hb : Right k B b)
    (x : Fin 9 ⊕ V → ℝ) : 0 ≤ quadratic (link capPiece B 8 b) (43/18) x := by
  rw [joined, cap_form]
  let v := toCap (x ∘ inl)
  have hy := lower v
  change 0 ≤ 43*norm2 v + 18*(adj v - (x (inl 8))^2) at hy
  have hz : x (inr b)^2 ≤ quadratic B (43/18) (x ∘ inr) := hb.2.2 (x ∘ inr)
  linarith only [hy,hz,sq_nonneg (x (inl 8) + x (inr b))]

def pad (V : Type) (x : Cap ℝ) : Fin 9 ⊕ V → ℝ :=
  Sum.elim ![x.a,x.b,x.c,x.d,x.e,x.f,x.g,x.h,x.i] (fun _ => 0)

theorem padded (B : Piece V) (b : V) (s : ℝ) (x : Cap ℝ) :
    quadratic (link capPiece B 8 b) s (pad V x) = s*norm2 x + adj x := by
  rw [joined, cap_form]
  have h : toCap (pad V x ∘ inl) = x := rfl
  have z : quadratic B s (pad V x ∘ inr) = 0 := by simp [quadratic, pad]
  rw [h, z, show pad V x (inr b) = 0 from rfl]
  ring

end
end Yu
