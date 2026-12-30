module

public import YuAssembly
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Spectral bounds for the graph with two caps
-/

@[expose] public section
namespace Yu
noncomputable section
open Finset Sum SimpleGraph Matrix
open scoped Classical

variable {V : Type} [Fintype V]

theorem neighbors (A : Piece V) (i : V) : A.graph.neighborFinset i = A.nbr i := by
  ext j
  rw [mem_neighborFinset]
  rfl

theorem matrix_form (A : Piece V) (s : ℝ) (x : V → ℝ) :
    star x ⬝ᵥ (algebraMap ℝ (Matrix V V ℝ) s + A.graph.adjMatrix ℝ) *ᵥ x =
      quadratic A s x := by
  rw [Algebra.algebraMap_eq_smul_one, add_mulVec, smul_mulVec, one_mulVec, star_trivial]
  unfold quadratic dotProduct
  apply sum_congr rfl
  intro i _
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, adjMatrix_mulVec_apply, neighbors]
  ring

theorem spectral_test (A : Piece V) (s : ℝ) :
    (∀ x, 0 ≤ quadratic A s x) ↔
    ∀ μ ∈ spectrum ℝ (A.graph.adjMatrix ℝ), -s ≤ μ := by
  let M := A.graph.adjMatrix ℝ
  let S := algebraMap ℝ (Matrix V V ℝ) s + M
  have hm : S.IsHermitian := by
    unfold S M
    rw [Algebra.algebraMap_eq_smul_one]
    exact (isHermitian_one.smul (show IsSelfAdjoint s from star_trivial s)).add
      (A.graph.isHermitian_adjMatrix ℝ)
  have hq : (∀ x, 0 ≤ quadratic A s x) ↔ S.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec, and_iff_right hm]
    simp only [S,M,matrix_form]
  rw [hq, hm.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro h μ hμ
    have h' : μ + s ∈ spectrum ℝ S := spectrum.add_mem_add_iff.mpr hμ
    rw [hm.spectrum_real_eq_range_eigenvalues] at h'
    obtain ⟨i, hi⟩ := h'
    have hp : 0 ≤ hm.eigenvalues i := h i
    linarith
  · intro h i
    have he : hm.eigenvalues i - s ∈ spectrum ℝ M := by
      rw [← spectrum.add_mem_add_iff (s := s), sub_add_cancel]
      exact hm.eigenvalues_mem_spectrum_real i
    change 0 ≤ hm.eigenvalues i
    linarith [h _ he]

def InWindow (G : SimpleGraph V) : Prop :=
  ∃ μ : ℝ, IsLeast (spectrum ℝ (G.adjMatrix ℝ)) μ ∧ -(43/18) ≤ μ ∧ μ < -2

theorem in_window [Nonempty V] (A : Piece V)
    (hl : ∀ x, 0 ≤ quadratic A (43/18) x) (hneg : ¬∀ x, 0 ≤ quadratic A 2 x) :
    InWindow A.graph := by
  have hlo := (spectral_test A (43/18)).mp hl
  rw [spectral_test] at hneg
  push Not at hneg
  obtain ⟨ν,hν,hn⟩ := hneg
  let m := A.graph.isHermitian_adjMatrix ℝ
  obtain ⟨i,_,hi⟩ := exists_min_image univ m.eigenvalues univ_nonempty
  have hmin : IsLeast (spectrum ℝ (A.graph.adjMatrix ℝ)) (m.eigenvalues i) := by
    refine ⟨m.eigenvalues_mem_spectrum_real i, ?_⟩
    intro x hx
    rw [m.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨j, rfl⟩ := hx
    exact hi j (mem_univ j)
  exact ⟨_,hmin,hlo _ hmin.1,(hmin.2 hν).trans_lt hn⟩

theorem spectrum_interval {k : ℕ} (B : Piece V) (b : V) (hb : Right k B b) :
    InWindow (link capPiece B 8 b).graph := by
  refine in_window _ (complete_lower B b hb) ?_
  intro h
  have hn := h (pad V negative)
  rw [padded, add_comm] at hn
  exact upper.not_ge hn

end
end Yu
