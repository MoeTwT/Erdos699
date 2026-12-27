module

public import Erdos699.NineCombine
public import Erdos699.FourteenEdgeLink
import all Erdos699.NineJoint
import all Erdos699.SevenJointPade

/-!
# Three prime powers on two nearby integers

Two coprime prime powers at the same position divide that term jointly.
Keep both of their clipped logarithms while using height exponent one.
Either of the two integers can carry the pair.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ProductBound
open Slots Nine Fourteen Erdos699.Seven.JointPade

set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

def Together (n p q : ℕ) := ∃ t < 9, top n 9 p ∣ n-t ∧ top n 9 q ∣ n-t

structure Data where
  seed : Seed
  u : Cost
  v : Cost
  w : Cost

def Data.fitsRight (d : Data) : Prop :=
  d.seed.numeric 1000000 1 100000000 d.w.base (d.u.base*d.v.base) (d.w.cap+(d.u.cap+d.v.cap)) ∧
  d.w.ok d.seed.H (d.seed.x+d.seed.z) (1000000*1) ∧
  d.u.ok d.seed.H (d.seed.x+d.seed.y) (1000000*1) ∧
  d.v.ok d.seed.H (d.seed.x+d.seed.y) (1000000*1)

instance (d : Data) : Decidable d.fitsRight := by
  unfold Data.fitsRight
  infer_instance

theorem estimateRight {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n)
    (d : Data) (he : Together n d.u.p d.v.p) (hpq : Nat.Coprime d.u.p d.v.p)
    (hr : d.fitsRight) (hc : d.seed.common) :
    min (low 9 1000000 n d.u.p) d.u.cap + min (low 9 1000000 n d.v.p) d.v.cap +
      min (low 9 1000000 n d.w.p) d.w.cap < d.seed.C := by
  obtain ⟨t,ht,hp,hq⟩ := he
  obtain ⟨s,hs,hw⟩ := locate (by decide : 1 ≤ 9) n d.w.p
  let r := d.seed
  obtain ⟨hr,hb,ha,hd⟩ := hr
  have hh : 1 < r.H := hr.2.2.2.2.2.2.2.2.2.1
  have hk : 0 < r.K := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn' : 0 < n := by clear hn; omega
  have hlog : r.H^(r.idx n 1) ≤ r.K*n^1 :=
    Nat.pow_log_le_self r.H (Nat.mul_pos hk (pow_pos hn' 1)).ne'
  have give := fun {u : Cost} {e : ℕ} (hu : u.ok r.H e (1000000*1)) =>
    Side.contributes (i:=9) (d:=1000000) (g:=1) (w:=1) hn' (by clear hn; omega) hk hlog hu
  obtain ⟨R,hR,hA,hX⟩ := give hb
  obtain ⟨S,hS,hB,hY⟩ := give ha
  obtain ⟨T,hT,hC,hZ⟩ := give hd
  simp only [one_mul, pow_one] at hR hS hT hX hY hZ
  have hprod : top n 9 d.u.p * top n 9 d.v.p ∣ n-t :=
    (hpq.pow _ _).mul_dvd_of_dvd_of_dvd hp hq
  have hm : S*T ∣ (d.u.base*d.v.base)^((r.x+r.y)*(r.idx n 1+1)+1) := by
    rw [mul_pow]
    exact mul_dvd_mul hB hC
  rw [Nat.add_comm]
  exact Seed.separate hn hr hc (X:=n-s) (Y:=n-t) (by clear hn; omega)
    (by clear hn; rw [pow_one]; omega) (by clear hn; omega) (by clear hn; omega)
    (hR.mul (hS.mul hT)) hA hm (hX.trans hw) ((mul_dvd_mul hY hZ).trans hprod)

def Data.fitsLeft (d : Data) : Prop :=
  d.seed.numeric 1000000 1 100000000 (d.u.base*d.v.base) d.w.base (d.u.cap+d.v.cap+d.w.cap) ∧
  d.w.ok d.seed.H (d.seed.x+d.seed.y) (1000000*1) ∧
  d.u.ok d.seed.H (d.seed.x+d.seed.z) (1000000*1) ∧
  d.v.ok d.seed.H (d.seed.x+d.seed.z) (1000000*1)

instance (d : Data) : Decidable d.fitsLeft := by
  unfold Data.fitsLeft
  infer_instance

theorem estimateLeft {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n)
    (d : Data) (he : Together n d.u.p d.v.p) (hpq : Nat.Coprime d.u.p d.v.p)
    (hr : d.fitsLeft) (hc : d.seed.common) :
    min (low 9 1000000 n d.u.p) d.u.cap + min (low 9 1000000 n d.v.p) d.v.cap +
      min (low 9 1000000 n d.w.p) d.w.cap < d.seed.C := by
  obtain ⟨t,ht,hp,hq⟩ := he
  obtain ⟨s,hs,hw⟩ := locate (by decide : 1 ≤ 9) n d.w.p
  let r := d.seed
  obtain ⟨hr,hb,ha,hd⟩ := hr
  have hh : 1 < r.H := hr.2.2.2.2.2.2.2.2.2.1
  have hk : 0 < r.K := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn' : 0 < n := by clear hn; omega
  have hlog : r.H^(r.idx n 1) ≤ r.K*n^1 :=
    Nat.pow_log_le_self r.H (Nat.mul_pos hk (pow_pos hn' 1)).ne'
  have give := fun {u : Cost} {e : ℕ} (hu : u.ok r.H e (1000000*1)) =>
    Side.contributes (i:=9) (d:=1000000) (g:=1) (w:=1) hn' (by clear hn; omega) hk hlog hu
  obtain ⟨R,hR,hA,hX⟩ := give hb
  obtain ⟨S,hS,hB,hY⟩ := give ha
  obtain ⟨T,hT,hC,hZ⟩ := give hd
  simp only [one_mul, pow_one] at hR hS hT hX hY hZ
  have hprod : top n 9 d.u.p * top n 9 d.v.p ∣ n-t :=
    (hpq.pow _ _).mul_dvd_of_dvd_of_dvd hp hq
  have hm : S*T ∣ (d.u.base*d.v.base)^((r.x+r.z)*(r.idx n 1+1)+1) := by
    rw [mul_pow]
    exact mul_dvd_mul hB hC
  exact Seed.separate hn hr hc (X:=n-t) (Y:=n-s) (by clear hn; omega)
    (by clear hn; rw [pow_one]; omega) (by clear hn; omega) (by clear hn; omega)
    ((hS.mul hT).mul hR) hm hA ((mul_dvd_mul hY hZ).trans hprod) (hX.trans hw)

end Erdos699.Peaks.Eight.ProductBound
