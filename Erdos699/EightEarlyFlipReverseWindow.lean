module

public import Erdos699.EightEarlyFlipReverseMask
import all Erdos699.SevenFloorPackedSound
import all Erdos699.SevenFloorFast3
import all Erdos699.SevenFloorFast4
import all Erdos699.SevenFloorFast6

/-!
# Verifying a window of reverse floor comparisons
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval.Reverse.Mask
open Erdos699.Seven.Analytic
open Sweep Series Fast
open Fast6 (total ready span)
open Packed (charges)
set_option Elab.async false
set_option maxHeartbeats 2200000

noncomputable def window (P B : List Term) (C : List Tail) (x y z d w u v s t m k D : ℕ) : Bool :=
  let n := t-s
  let Q := 2^(w+1)
  let H := 2^w
  let V := phases x y z
  let a := geom Q n
  let L := total (w+1) k n s u v P
  let R := total (w+1) k n s u v B + charges Q n s u v C * a
  let X := (Fast4.quickFold (w+1) n s u v V + 2) * a
  let Y := Fast4.quickFold (w+1) n s u v (other x y z) * a
  span (w+1) k D u v t && decide (m + (C.map Tail.w).sum + d < H) &&
    (decide (0 < u) && decide (0 < v) && decide (floors V (t*u) v + 2 < H) &&
      decide (floors (other x y z) (t*u) v < H) && masks w n L R d X Y)

theorem window_sound {P B : List Term} {C : List Tail} {x y z d w u v s t r m k D : ℕ}
    (hr : ready P B r m D = true)
    (h : window P B C x y z d w u v s t m k D = true) : Covered P B C x y z d u v s t := by
  simp only [window, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [ready, Bool.and_eq_true] at hr
  obtain ⟨⟨hr,hP⟩,hB⟩ := hr
  obtain ⟨⟨hz,hδ⟩, ⟨⟨⟨⟨hu, hv⟩, hX⟩, hY⟩, hm⟩⟩ := h
  refine ⟨hu, hv, fun a ha hb => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  let n := t-s
  have hn : i < n := by unfold n; omega
  have hle (j : ℕ) (hj : j < n) : (s+j)*u ≤ t*u :=
    Nat.mul_le_mul_right u (by unfold n at hj; omega)
  have hQ : 1 < 2^(w+1) := Nat.one_lt_two_pow (by omega)
  have ht (j : ℕ) (hj : j < n) : s+j ≤ t := by unfold n at hj; omega
  have hR := (Fast6.total_eq hQ hv hz ht hB).add (Packed.charges_eq hQ hu n s v C)
  rw [enc_add] at hR
  have hA := (Fast4.quickFold_eq hQ n s u v (phases x y z)).add_right (2 * geom (2^(w+1)) n)
  rw [← add_mul, enc_const hQ n 2, enc_add] at hA
  have hS := Fast4.quickFold_eq hQ n s u v (other x y z)
  have hd (j : ℕ) :
      floors P ((s+j)*u) v ≤ floors B ((s+j)*u) v + m ∧
      floors B ((s+j)*u) v ≤ floors P ((s+j)*u) v + m := by
    obtain ⟨hp,hb'⟩ := Fast3.bounds hr ((s+j)*u) hv
    exact ⟨Nat.le_of_mul_le_mul_left (hp.1.trans hb'.2) hv,
      Nat.le_of_mul_le_mul_left (hb'.1.trans hp.2) hv⟩
  have he := Fast3.gap_le (d:=d) (Fast6.total_eq hQ hv hz ht hP) hR hA hS
    (fun j _ => by
      have hg := (hd j).1
      omega)
    (fun j _ => by
      have hg := (hd j).2
      have hc := Packed.costs_le C ((s+j)*u) v
      omega)
    (fun j hj => (Nat.add_le_add_right
      (Packed.floors_le _ (hle j hj) v) 2).trans_lt hX)
    (fun j hj => (Packed.floors_le _ (hle j hj) v).trans_lt hY) hm hn
  simp only [point,decide_eq_true_eq]
  exact he

end Erdos699.Peaks.Eight.AP.Interval.Reverse.Mask
