module

public import Erdos699.EightJetForced
public import Erdos699.JetGrid
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Three directions in characteristic seven

Omit the two outer corners of row seven. The remaining 34 grid points
are pairwise distinct in characteristic seven. In this plane the diagonal
of intercept zero contains both the origin and the interior of row seven.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid.Seven
open Forced

set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def src (i : Fin 34) : Fin 36 := ⟨if i.val < 28 then i.val else i.val+1,by split <;> omega⟩

def pts (K : Type) [Field K] (i : Fin 34) := points K (src i)

abbrev Direction := Fin 3 × Fin 7

def hit7 (l : Direction) (i : Fin 34) : Bool :=
  let u := x (src i)
  let v := y (src i)
  decide ((if l.1 = 0 then v else if l.1 = 1 then u+v else u) % 7 = l.2.val)

theorem distinct : Function.Injective (pts (ZMod 7)) := by
  have small : ∀ i, x (src i) < 7 ∧ y (src i) < 7 := by decide +kernel
  intro i j h
  have hx : (x (src i) : ZMod 7) = x (src j) := congrFun h 0
  have hy : (y (src i) : ZMod 7) = y (src j) := congrFun h 1
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (small i).1,Nat.mod_eq_of_lt (small j).1] at hx
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (small i).2,Nat.mod_eq_of_lt (small j).2] at hy
  have he : src i = src j := points_injective ℚ (by simp [points,hx,hy])
  unfold src at he
  have hv := congrArg Fin.val he
  dsimp only at hv
  split_ifs at hv <;> omega

theorem incidence : table (pts (ZMod 7)) hit7 := by
  rintro ⟨d,b⟩
  have eq (a : ℕ) : a % 7 = b.val ↔ (a : ZMod 7) = b.val := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt b.isLt]
  by_cases h0 : d = 0
  · refine ⟨1,0,0,b.val,by decide,?_⟩
    intro i
    simp [hit7,h0,pts,points,eq]
  by_cases h1 : d = 1
  · refine ⟨0,1,-1,b.val,by decide,?_⟩
    intro i
    simp only [hit7,h1,show (1 : Fin 3) ≠ 0 by decide,ite_false,ite_true,decide_eq_true_eq,eq,Nat.cast_add]
    change (x (src i) : ZMod 7)+y (src i) = b.val ↔
      (x (src i) : ZMod 7) = -1 * (y (src i) : ZMod 7) + b.val
    rw [neg_one_mul,neg_add_eq_sub,eq_sub_iff_add_eq]
  · refine ⟨0,1,0,b.val,by decide,?_⟩
    intro i
    simp [hit7,h0,h1,pts,points,eq]

end Erdos699.JetCover.Grid.Seven
