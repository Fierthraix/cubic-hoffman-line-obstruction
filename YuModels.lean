module

public import YuPiece
public import Mathlib.Tactic.FinCases

/-!
# Finite simple graph models of the two pieces
-/

@[expose] public section
namespace Yu
noncomputable section
open Finset Sum

def capNbr (i : Fin 9) : Finset (Fin 9) :=
  ![{1,2,3}, {0,2,4}, {0,1,5}, {0,4,5}, {1,3,6}, {2,3,7}, {4,7,8}, {5,6,8}, {6,7}] i

def capPiece : Piece (Fin 9) where
  nbr := capNbr
  symm := by decide
  free := by decide
  conn := by
    intro p h
    have h1 : p 0 = p 1 := h _ _ (by decide)
    have h2 : p 0 = p 2 := h _ _ (by decide)
    have h3 : p 0 = p 3 := h _ _ (by decide)
    have h4 : p 0 = p 4 := h1.trans (h _ _ (by decide))
    have h5 : p 0 = p 5 := h2.trans (h _ _ (by decide))
    have h6 : p 0 = p 6 := h4.trans (h _ _ (by decide))
    have h7 : p 0 = p 7 := h5.trans (h _ _ (by decide))
    have h8 : p 0 = p 8 := h6.trans (h _ _ (by decide))
    have all (i : Fin 9) : p 0 = p i := by
      fin_cases i
      · rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
      · exact h8
    exact fun i j => (all i).symm.trans (all j)

def toCap (x : Fin 9 → ℝ) : Cap ℝ := ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8⟩

set_option maxHeartbeats 1500000 in
theorem cap_form (s : ℝ) (x : Fin 9 → ℝ) :
    quadratic capPiece s x = s * norm2 (toCap x) + adj (toCap x) := by
  simp [quadratic, capPiece, capNbr, Fin.sum_univ_succ, toCap, norm2, dot, adj]
  ring

def cellNbr (i : Fin 6) : Finset (Fin 6) :=
  ![{1,2}, {0,2,4}, {0,1,5}, {4,5}, {1,3,5}, {2,3,4}] i

def cellPiece : Piece (Fin 6) where
  nbr := cellNbr
  symm := by decide
  free := by decide
  conn := by
    intro p h
    have h1 : p 0 = p 1 := h _ _ (by decide)
    have h2 : p 0 = p 2 := h _ _ (by decide)
    have h4 : p 0 = p 4 := h1.trans (h _ _ (by decide))
    have h3 : p 0 = p 3 := h4.trans (h _ _ (by decide))
    have h5 : p 0 = p 5 := h2.trans (h _ _ (by decide))
    have all (i : Fin 6) : p 0 = p i := by
      fin_cases i
      · rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
    exact fun i j => (all i).symm.trans (all j)

def toCell (x : Fin 6 → ℝ) : Cell := ⟨x 0, x 1, x 2, x 3, x 4, x 5⟩

set_option maxHeartbeats 1500000 in
theorem cell_form (s : ℝ) (x : Fin 6 → ℝ) :
    quadratic cellPiece s x = s * (toCell x).size + (toCell x).form := by
  simp [quadratic, cellPiece, cellNbr, Fin.sum_univ_succ, toCell, Cell.form, Cell.size]
  ring

theorem cap_degree : ∀ i, (capPiece.nbr i).card = if i = 8 then 2 else 3 := by decide

theorem cell_degree : ∀ i, (cellPiece.nbr i).card = if i = 0 ∨ i = 3 then 2 else 3 := by
  decide

end
end Yu
