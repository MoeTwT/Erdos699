module

public import Erdos699.EightEarlyFlipReverseMask
public import Erdos699.EightEarlyFlipReverseResidue

/-!
# Passing from a scaled floor mask to the residue criterion
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval.Reverse.Mask
open Erdos699.Seven.Analytic

theorem hit_eq {x y z r q : ℕ} (h : 0 < 2*(x+y+z)) :
    hit x y z (2*(x+y+z)*r) q = reverse (x*r) (y*r) (z*r) q := by
  let S := 2*(x+y+z)
  have hf (a : ℕ) : a*(S*r)/(S*q) = a*r/q := by
    rw [mul_left_comm,Nat.mul_div_mul_left _ _ h]
  change hit x y z (S*r) q = _
  simp only [hit,phases,other,reverse,floors,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,one_mul,add_zero,show 2*(x+y+z) = S by rfl,hf]
  simp only [Nat.mul_assoc,add_mul,Nat.sub_mul,add_assoc]

end Erdos699.Peaks.Eight.AP.Interval.Reverse.Mask
