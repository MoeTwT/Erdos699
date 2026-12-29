module

public import Erdos699.EightJetPrefix
public import Erdos699.EightJetSevenApply
public import Erdos699.JetParallel
import Mathlib.Tactic.NormNum

/-!
# A saturated triple after reduction modulo seven

At degree 25 no line in the three chosen directions is overloaded. The
first three horizontal lines all have mass 25. Their first moments are
45, 51 and 62, with nonzero second difference modulo seven. A horizontal
factor is therefore compulsory and the strict line test resumes.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid.Seven
open Forced Finset

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def orders25 : Fin 34 → ℕ :=
  ![7,6,6,2,3,2,5,7,7,5,5,4,5,4,5,0,3,1,
   1,3,0,0,2,8,5,8,2,0,0,2,7,7,2,0]

private def strip (b : Fin 7) := univ.filter (fun i => hit7 (0,b) i = true)

private theorem on_strip (b : Fin 7) (i : Fin 34) :
    hit7 (0,b) i = true ↔ pts (ZMod 7) i 1 = 0*pts (ZMod 7) i 0 + b.val := by
  change _ ↔ (y (src i) : ZMod 7) = 0*(x (src i) : ZMod 7)+b.val
  rw [zero_mul,zero_add,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt b.isLt]
  simp [hit7]

private def mass (b : Fin 7) := ∑ i ∈ strip b, orders25 i
private def first (b : Fin 7) := ∑ i ∈ strip b, orders25 i * x (src i)

private theorem moments25 :
    mass 0 = 25 ∧ mass 1 = 25 ∧ mass 2 = 25 ∧
      first 0 = 45 ∧ first 1 = 51 ∧ first 2 = 62 := by decide +kernel

theorem forced25 {F : Plane (ZMod 7)} (hd : F.totalDegree ≤ 25)
    (hm : ∀ i, F ∈ pointIdeal (pts (ZMod 7) i) ^ orders25 i) :
    graphLine 1 0 (0 : ZMod 7) 0 ∣ F := by
  obtain ⟨A,B,C,h⟩ := parallel_moments 1 0 (by decide) 0 F 25 hd (by decide)
    (pts (ZMod 7)) distinct orders25 hm
  have eq (b : Fin 7) (hs : mass b = 25) :
      (first b : ZMod 7)*A = B+(b.val : ZMod 7)*C ∧
        (A = 0 → graphLine 1 0 (0 : ZMod 7) b.val ∣ F) := by
    have hi (i) (hi : i ∈ strip b) := (on_strip b i).mp (mem_filter.mp hi).2
    simpa only [first,Nat.cast_sum,Nat.cast_mul,
      show ∀ i, pts (ZMod 7) i 0 = (x (src i) : ZMod 7) from fun _ => rfl] using h b.val (strip b) hi hs
  obtain ⟨m0,m1,m2,f0,f1,f2⟩ := moments25
  have h0 := (eq 0 m0).1
  have h1 := (eq 1 m1).1
  have h2 := (eq 2 m2).1
  rw [f0] at h0
  rw [f1] at h1
  rw [f2] at h2
  have he : ((45:ZMod 7)+62-2*51)*A = 0 := by
    norm_num only [Fin.val_zero,Fin.val_one,Fin.val_ofNat,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]
      at h0 h1 h2
    rw [show ((2 : Fin 7).val : ZMod 7) = 2 by decide] at h2
    rw [sub_mul,add_mul,mul_assoc,h0,h2,h1]
    ring
  have ha := (mul_eq_zero.mp he).resolve_left (by decide)
  exact (eq 0 m0).2 ha

private def schedule24 : List Direction :=
  [(0,1),(0,2),(0,4),(0,3),(1,0),(1,6),(1,3),(0,0),
   (0,1),(0,4),(0,2),(0,3),(0,0),(0,4),(0,1),(0,2),
   (1,0),(1,6),(1,3),(1,4),(1,0),(1,6),(1,1),(0,2),
   (2,0)]

private theorem checked24 :
    passes hit7 schedule24 24 (fun i => orders25 i - if hit7 (0,0) i then 1 else 0) = true := by
  decide +kernel

theorem zero25 {F : Plane (ZMod 7)} (hd : F.totalDegree ≤ 25)
    (hm : ∀ i, F ∈ pointIdeal (pts (ZMod 7) i) ^ orders25 i) : F = 0 := by
  by_contra hf
  obtain ⟨G,hg,he,hm'⟩ := residual_of_factor (by decide) (forced25 hd hm) (on_strip 0) hf hm
  exact hg (zero_of_passes distinct incidence checked24 (by omega) hm')

end Erdos699.JetCover.Grid.Seven
