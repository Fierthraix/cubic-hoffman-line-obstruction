module

public import YuBlocks

/-!
# Restricting a block sum of quadratic forms
-/

@[expose] public section
namespace Yu
noncomputable section
open Finset
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W]

def push (p : V → W) (x : V → ℝ) (k : W) : ℝ := ∑ i, if p i = k then x i else 0

theorem regroup (p : V → W) (x : V → ℝ) (f : W → ℝ) :
    ∑ k, push p x k * f k = ∑ i, x i * f (p i) := by
  simp only [push, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

def energy (K : W → W → ℝ) (x : W → ℝ) : ℝ := ∑ i, ∑ j, x i * K i j * x j

theorem transfer (p : V → W) (K : W → W → ℝ) (x : V → ℝ) :
    energy K (push p x) = energy (fun i j => K (p i) (p j)) x := by
  have alt {U : Type} [Fintype U] (B : U → U → ℝ) (v : U → ℝ) :
      energy B v = ∑ i, v i * ∑ j, v j * B i j := by
    simp only [energy,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [alt, alt, regroup p x (fun i => ∑ j, push p x j * K i j)]
  apply sum_congr rfl
  intro i _
  rw [regroup p x (K (p i))]

def blocks {n : ℕ} (q : Fin n → Shape) (a b : Fin n × Fin 4) : ℝ :=
  if a.1 = b.1 then block (q a.1) a.2 b.2 else 0

theorem blocks_nonneg {n : ℕ} (q : Fin n → Shape) (x : Fin n × Fin 4 → ℝ) :
    0 ≤ energy (blocks q) x := by
  have h : energy (blocks q) x =
      ∑ a, ∑ i, ∑ j, x (a,i) * block (q a) i j * x (a,j) := by
    simp [energy, Fintype.sum_prod_type, blocks, mul_ite, ite_mul, sum_ite_irrel]
  rw [h]
  exact sum_nonneg fun a _ => block_nonneg _ (fun i => x (a,i))

theorem restricted {n : ℕ} (q : Fin n → Shape) (p : V → Fin n × Fin 4) (x : V → ℝ) :
    0 ≤ energy (fun i j => blocks q (p i) (p j)) x := by
  rw [← transfer]
  exact blocks_nonneg _ _

end
end Yu
