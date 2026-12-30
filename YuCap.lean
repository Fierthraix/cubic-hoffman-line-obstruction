module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# A nine-vertex obstruction for Yu's Question 5.2(ii)

Letters a through i correspond in order to vertices 0 through 8.
The two triangles abc, ghi have seven additional edges
ad, be, cf, de, df, eg, fh. Vertex i is the unique port.
-/

@[expose] public section
namespace Yu

structure Cap (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  f : α
  g : α
  h : α
  i : α

variable {α : Type} [CommRing α]

def dot (x y : Cap α) : α :=
  x.a*y.a + x.b*y.b + x.c*y.c + x.d*y.d + x.e*y.e + x.f*y.f +
  x.g*y.g + x.h*y.h + x.i*y.i

def norm2 (x : Cap α) : α := dot x x

def adj (x : Cap α) : α :=
  2 * (x.a*x.b + x.b*x.c + x.a*x.c + x.g*x.h + x.h*x.i + x.g*x.i +
    x.a*x.d + x.b*x.e + x.c*x.f + x.d*x.e + x.d*x.f + x.e*x.g + x.f*x.h)

theorem mass (x : Cap ℝ) : 0 ≤ norm2 x := by
  have h : norm2 x =
      x.a^2 + x.b^2 + x.c^2 + x.d^2 + x.e^2 + x.f^2 + x.g^2 + x.h^2 + x.i^2 := by
    unfold norm2 dot
    ring
  rw [h]
  positivity

set_option maxHeartbeats 2000000 in
theorem lower (x : Cap ℝ) :
    0 ≤ 43 * norm2 x + 18 * (adj x - x.i^2) := by
  have h : 43 * norm2 x + 18 * (adj x - x.i^2) =
    (43) * (x.a + (18/43)*x.b + (18/43)*x.c + (18/43)*x.d)^2 +
    (1525/43) * (x.b + (18/61)*x.c + (-324/1525)*x.d + (774/1525)*x.e)^2 +
    (1975/61) * (x.c + (-324/1975)*x.d + (-324/1975)*x.e + (1098/1975)*x.f)^2 +
    (65161/1975) * (x.d + (41382/65161)*x.e + (41382/65161)*x.f)^2 +
    (32069443/1629025) * (x.e + (-16866468/32069443)*x.f + (29322450/32069443)*x.g)^2 +
    (456697369/32069443) * (x.f + (303596424/456697369)*x.g + (577249974/456697369)*x.h)^2 +
    (9247487335/456697369) * (x.g + (551163402/1849497467)*x.h + (8220552642/9247487335)*x.i)^2 +
    (34123907825/1849497467) * (x.h + (10946142/15983095)*x.i)^2 +
    (5516263/15983095) * (x.i)^2 := by
    unfold norm2 dot adj
    ring
  rw [h]
  positivity

noncomputable def negative : Cap ℝ := ⟨-2,1,1,2,-2,-2,0,0,0⟩

theorem upper : adj negative + 2 * norm2 negative < 0 := by
  norm_num [negative, adj, norm2, dot]

end Yu
