module

public import YuChain
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Joining two finite graphs at prescribed vertices

Neighbors are stored as finite sets. Constancy of every predicate
that is constant along edges expresses connectedness.
-/

@[expose] public section
open Finset Sum SimpleGraph
namespace Yu
noncomputable section
open scoped Classical

structure Piece (V : Type) where
  nbr : V → Finset V
  symm : ∀ a b, b ∈ nbr a → a ∈ nbr b
  free : ∀ a, a ∉ nbr a
  conn : ∀ p : V → Prop, (∀ a b, b ∈ nbr a → p a = p b) → ∀ a b, p a = p b

variable {V W : Type}

def Piece.graph (A : Piece V) : SimpleGraph V where
  Adj a b := b ∈ A.nbr a
  symm := ⟨A.symm⟩
  loopless := ⟨A.free⟩

theorem Piece.connected (A : Piece V) [Nonempty V] : A.graph.Connected := by
  constructor
  intro u v
  have h : ∀ a b, b ∈ A.nbr a → A.graph.Reachable u a = A.graph.Reachable u b := by
    intro a b hab
    have hr : A.graph.Reachable a b := Adj.reachable (show A.graph.Adj a b from hab)
    exact propext ⟨fun ha => ha.trans hr, fun hb => hb.trans hr.symm⟩
  rw [← A.conn (A.graph.Reachable u) h u v]

variable (A : Piece V) (B : Piece W) (a : V) (b : W)

def link : Piece (V ⊕ W) where
  nbr
    | inl i => (A.nbr i).disjSum (if i = a then {b} else ∅)
    | inr j => (if j = b then {a} else ∅ : Finset V).disjSum (B.nbr j)
  symm := by
    rintro (i|j) (k|l)
    · simpa using A.symm i k
    · by_cases hi : i = a <;> by_cases hl : l = b <;> simp [hi,hl]
    · by_cases hj : j = b <;> by_cases hk : k = a <;> simp [hj,hk]
    · simpa using B.symm j l
  free := by
    rintro (i|j)
    · simpa using A.free i
    · simpa using B.free j
  conn := by
    intro p h
    have ha := A.conn (fun i => p (inl i)) (fun i k hik => h _ _ (inl_mem_disjSum.mpr hik))
    have hb := B.conn (fun j => p (inr j)) (fun j l hjl => h _ _ (inr_mem_disjSum.mpr hjl))
    have he : p (inl a) = p (inr b) := h _ _ (by simp)
    rintro (i|j) (k|l)
    · exact ha i k
    · exact (ha i a).trans (he.trans (hb b l))
    · exact (hb j b).trans (he.symm.trans (ha a k))
    · exact hb j l

theorem size_left (i : V) : ((link A B a b).nbr (inl i)).card =
    (A.nbr i).card + if i = a then 1 else 0 := by
  by_cases h : i = a <;> simp [link, h]

theorem size_right (j : W) : ((link A B a b).nbr (inr j)).card =
    (B.nbr j).card + if j = b then 1 else 0 := by
  by_cases h : j = b <;> simp [link, h, Nat.add_comm]

variable [Fintype V] [Fintype W]

def quadratic (A : Piece V) (s : ℝ) (x : V → ℝ) : ℝ :=
  ∑ i, (s * (x i)^2 + x i * ∑ j ∈ A.nbr i, x j)

theorem joined (s : ℝ) (x : V ⊕ W → ℝ) : quadratic (link A B a b) s x =
    quadratic A s (x ∘ inl) + quadratic B s (x ∘ inr) + 2*x (inl a)*x (inr b) := by
  unfold quadratic
  rw [Fintype.sum_sum_type]
  have single {T : Type} (c : Prop) [Decidable c] (i : T) (w : T → ℝ) :
      (∑ j ∈ if c then {i} else ∅, w j) = if c then w i else 0 := by
    by_cases h : c <;> simp [h]
  simp [link, sum_disjSum, single, mul_add, add_assoc, sum_add_distrib,
    mul_ite]
  ring

end
end Yu
