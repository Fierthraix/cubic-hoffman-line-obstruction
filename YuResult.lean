module

public import YuSpectrum

/-!
# Infinite cubic family with no fat Hoffman extension

The condition on a binary incidence matrix is precisely nonnegativity
of the special quadratic form shifted by 1 + √2, with no zero rows.
-/

@[expose] public section
namespace Yu
noncomputable section
open Finset Sum SimpleGraph Matrix
open scoped Classical

variable {V : Type} [Fintype V]

def FatExtension (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (C : V → Fin m → Bool), (∀ i, ∃ j, C i j = true) ∧
    ∀ x : V → ℝ, (∑ j, (∑ i, x i * ((C i j).toNat : ℝ))^2) ≤
      star x ⬝ᵥ (algebraMap ℝ (Matrix V V ℝ) (1 + Real.sqrt 2) + G.adjMatrix ℝ) *ᵥ x

theorem one_column (A : Piece V) (h : FatExtension A.graph) (v : V) :
    ∃ c : V → Bool, c v = true ∧
      ∀ x, (∑ i, x i * ((c i).toNat : ℝ))^2 ≤ quadratic A (1 + Real.sqrt 2) x := by
  obtain ⟨m,C,rows,hc⟩ := h
  obtain ⟨j,hj⟩ := rows v
  refine ⟨fun i => C i j,hj,fun x => ?_⟩
  rw [← matrix_form]
  exact (single_le_sum (f := fun j => (∑ i, x i * ((C i j).toNat : ℝ))^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans (hc x)

theorem no_fat (B : Piece V) (b : V) : ¬ FatExtension (link capPiece B 8 b).graph := by
  intro h
  obtain ⟨c,h4,hc⟩ := one_column _ h (inl 4)
  let w := fun i => c (inl i)
  obtain ⟨x,hx⟩ := obstruction (w 0) (w 1) (w 2) (w 3) (w 5) (w 6) (w 7) (w 8)
  have hd : (∑ i, pad V x i * ((c i).toNat : ℝ)) =
      dot (lift (bits (w 0) (w 1) (w 2) (w 3) (w 5) (w 6) (w 7) (w 8))) x := by
    rw [Fintype.sum_sum_type]
    simp [Fin.sum_univ_succ, w, h4, pad, dot, lift, bits]
    ring
  specialize hc (pad V x)
  rw [padded, hd] at hc
  exact hx.not_ge hc

/-- The order is strictly increasing with k. -/
theorem cubic_examples (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = 18+6*k ∧ G.Connected ∧ G.IsRegularOfDegree 3 ∧
      InWindow G ∧ ¬ FatExtension G := by
  obtain ⟨V, inst, B,b,hb⟩ := tail_exists k
  let A := link capPiece B 8 b
  refine ⟨Fin 9 ⊕ V,inferInstance,A.graph,?_,A.connected,?_,
    spectrum_interval B b hb,no_fat B b⟩
  · simp [hb.1]
    omega
  · intro i
    rw [← card_neighborFinset_eq_degree, neighbors]
    exact complete_degree B b hb i

end
end Yu
