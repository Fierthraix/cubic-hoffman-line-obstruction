module

public import YuPull

/-!
# Induced slim subgraphs of sums of H₂, H₅, H₇ and H₉

Each summand is given three distinct fat labels, including unused
slots. Labels may coincide across different summands. The injection
into slim slots allows omission of arbitrary vertices. Adjacency
between different summands equals the number of shared fat labels.
-/

@[expose] public section
namespace Yu
noncomputable section
open Finset Matrix SimpleGraph
open scoped Classical

variable {V : Type} {m n : ℕ}

def common (C : V → Fin m → Bool) (i j : V) : ℝ :=
  ∑ z, ((C i z).toNat : ℝ) * (C j z).toNat

def row (q : Fin n → Shape) (label : Fin n → Fin 3 ↪ Fin m)
    (a : Fin n × Fin 4) : Fin m → ℝ :=
  push (label a.1) (inc (q a.1) a.2)

def IsLine (G : SimpleGraph V) : Prop :=
  ∃ (n m : ℕ) (q : Fin n → Shape) (label : Fin n → Fin 3 ↪ Fin m)
    (p : V ↪ Fin n × Fin 4) (C : V → Fin m → Bool),
    (∀ i, (p i).2.val < slots (q (p i).1)) ∧
    (∀ i z, ((C i z).toNat : ℝ) = row q label (p i) z) ∧
    ∀ i j, G.adjMatrix ℝ i j = if (p i).1 = (p j).1 then
      slim (q (p i).1) (p i).2 (p j).2 else common C i j

theorem same_row (q : Fin n → Shape) (label : Fin n → Fin 3 ↪ Fin m)
    (a b : Fin n × Fin 4) (h : a.1 = b.1) :
    ∑ z, row q label a z * row q label b z = shared (q a.1) a.2 b.2 := by
  unfold row
  rw [regroup, ← h]
  apply sum_congr rfl
  intro i _
  simp [push]

variable [Fintype V]

theorem energy_common (C : V → Fin m → Bool) (x : V → ℝ) :
    energy (common C) x = ∑ z, (∑ i, x i * ((C i z).toNat : ℝ))^2 := by
  simp only [energy,common,mul_sum,sum_mul,sq]
  calc
    _ = ∑ i, ∑ z, ∑ j, x i * (((C i z).toNat : ℝ) * (C j z).toNat) * x j := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring

theorem energy_matrix (M : Matrix V V ℝ) (x : V → ℝ) :
    energy M x = star x ⬝ᵥ M *ᵥ x := by
  simp only [energy, star_trivial, dotProduct, mulVec, mul_sum, mul_assoc]

theorem compatible (G : SimpleGraph V) (h : IsLine G) : FatExtension G := by
  obtain ⟨n,m,q,label,p,C,legal,rows,edges⟩ := h
  have within (i j : V) (hij : (p i).1 = (p j).1) :
      common C i j = shared (q (p i).1) (p i).2 (p j).2 := by
    simp only [common,rows]
    exact same_row _ _ _ _ hij
  refine ⟨m,C,?_,?_⟩
  · intro i
    have hp := row_mass (q (p i).1) (p i).2 (legal i)
    rw [← within i i rfl] at hp
    by_contra! bad
    simp [common,bad] at hp
  · intro x
    let M := algebraMap ℝ (Matrix V V ℝ) threshold + G.adjMatrix ℝ
    have eq (i j : V) : M i j - common C i j = blocks q (p i) (p j) := by
      simp only [M,Matrix.add_apply,Algebra.algebraMap_eq_smul_one,Matrix.smul_apply,
        Matrix.one_apply,smul_eq_mul,edges,blocks]
      by_cases h : (p i).1 = (p j).1
      · have h' : i = j ↔ (p i).2 = (p j).2 :=
          ⟨by rintro rfl; rfl,fun e => p.injective (Prod.ext h e)⟩
        simp [h,within i j h,block,h']
      · have h' : i ≠ j := by rintro rfl; exact h rfl
        simp [h,h']
    have hs := restricted q p x
    have he : energy (fun i j => blocks q (p i) (p j)) x =
        energy M x - energy (common C) x := by
      simp only [energy, ← eq, mul_sub,sub_mul,sum_sub_distrib]
    rw [he,energy_matrix,energy_common] at hs
    exact sub_nonneg.mp hs

theorem question_5_2_ii (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = 18+6*k ∧ G.Connected ∧ G.IsRegularOfDegree 3 ∧
      InWindow G ∧ ¬ IsLine G := by
  obtain ⟨V,inst,G,n,h,d,s,e⟩ := cubic_examples k
  exact ⟨V,inst,G,n,h,d,s,fun l => e (compatible G l)⟩

end
end Yu
