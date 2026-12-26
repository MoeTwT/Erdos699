module

public import Erdos699.NineTripleUpper
public import Erdos699.NineJoint
import all Erdos699.NineJoint

/-!
# A joint exponent inequality for a pair of linear forms and their difference
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Three
open Slots Erdos699.Seven Erdos699.Seven.JointPade

set_option maxHeartbeats 2400000

structure Data where
  a : Cost
  b : Cost
  c : Cost
  x : ℕ
  y : ℕ
  z : ℕ
  T : ℕ
  M : ℕ
  N : ℕ
  E : ℕ
  G : ℕ
  H : ℕ
  t : ℕ
  s : ℕ
  C : ℕ

namespace Data
def K (u : Data) := 8 * (u.c.base^2 * u.M^3 + u.b.base^2 * u.N^3)
def J (u : Data) := u.H * max u.E u.G
def caps (u : Data) := u.a.cap + u.b.cap + u.c.cap
def value (u : Data) (L : ℕ → ℕ) :=
  min (L u.a.p) u.a.cap + min (L u.b.p) u.b.cap + min (L u.c.p) u.c.cap

def numeric (u : Data) (d h : ℕ) : Prop :=
  let A := u.a.base
  let B := u.b.base
  let D := u.c.base
  A = B + D ∧ 0 < B ∧ 0 < D ∧ Nat.Coprime A D ∧ Nat.Coprime B D ∧
  u.y % 2 = 0 ∧ 0 < u.T ∧ u.T*A < u.M ∧ u.T*A < u.N ∧
  D^(u.y+u.z)*u.M^(u.x+u.y+u.z) ≤
    ((u.M-u.T*A)^u.y*(u.M-u.T*B)^u.z)*(u.T^u.x*u.E) ∧
  B^(u.x+u.y)*u.N^(u.z+u.x+u.y) ≤
    ((u.N-u.T*D)^u.x*(u.N-u.T*A)^u.y)*(u.T^u.z*u.G) ∧
  0 < u.E ∧ 1 < u.H ∧ 0 < d ∧ 0 < u.K ∧
  Bits.test u.H u.t 2 h ∧
  Bits.product u.J d 2 u.s u.H u.C 1 0 ∧
  Bits.product u.J d u.K u.caps 2 (u.s*u.t) 1 0 ∧
  u.a.ok u.H (u.x+u.z) d ∧ u.b.ok u.H (u.x+u.y) d ∧ u.c.ok u.H (u.y+u.z) d

instance (u : Data) (d h : ℕ) : Decidable (u.numeric d h) := by
  unfold numeric
  dsimp only
  infer_instance

private theorem supply {u : Data} {d n k v R : ℕ}
    (hd : 0 < d) (hh : 1 < u.H) (hk : 0 < u.K) (ht : u.t ≤ k)
    (hj : Bits.product u.J d 2 u.s u.H u.C 1 0)
    (hs : Bits.product u.J d u.K u.caps 2 (u.s*u.t) 1 0)
    (hv : Supply u.H u.K k d v u.caps R) (hlarge : u.C ≤ v)
    (hn : u.K*n < u.H^(k+1)) (he : 0 < u.E) :
    u.K*n*(max u.E u.G)^(k+1) < R := by
  have hj' : u.J^d * 2^u.s ≤ u.H^u.C := by
    simpa only [pow_zero, mul_one] using Bits.le_of_product hj
  have hs' : u.J^d * u.K^u.caps ≤ (2^u.s)^u.t := by
    simpa only [pow_zero, mul_one, pow_mul] using Bits.le_of_product hs
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hn
    (pow_pos (he.trans_le (le_max_left u.E u.G)) _)) ?_
  rw [← mul_pow]
  change u.J^(k+1) ≤ R
  apply (Nat.pow_le_pow_iff_left hd.ne').mp
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hk u.caps)
  calc
    _ = (u.J^d)^k * (u.J^d * u.K^u.caps) := by
      rw [pow_succ u.J k, mul_pow, ← pow_mul u.J, Nat.mul_comm k, pow_mul u.J, mul_assoc]
    _ ≤ (u.J^d)^k * (2^u.s)^k :=
      Nat.mul_le_mul_left _ (hs'.trans (Nat.pow_le_pow_right (by positivity) ht))
    _ = (u.J^d * 2^u.s)^k := (mul_pow _ _ _).symm
    _ ≤ (u.H^u.C)^k := Nat.pow_le_pow_left hj' _
    _ = (u.H^k)^u.C := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (u.H^k)^v := Nat.pow_le_pow_right (pow_pos (by omega : 0 < u.H) _) hlarge
    _ ≤ _ := hv

private theorem take {n H K e d k : ℕ} {c : Cost} (hn : 0 < n)
    (hH : 0 < H) (hK : 0 < K) (hk : H^k ≤ K*n) (hc : c.ok H e d) :
    ∃ R : ℕ, Supply H K k d (min (low 9 d n c.p) c.cap) c.cap R ∧
      R ∣ c.base^(e*(k+1)+1) ∧ R ∣ top n 9 c.p := by
  simpa only [Nat.mul_one, one_mul, pow_one] using
    Side.contributes (i:=9) (w:=1) (d:=d) (g:=1) hn hH hK
      (show H^k ≤ K*n^1 by simpa using hk) (show c.ok H e (d*1) by simpa using hc)

/-- The top powers may be attached to multiples of the three differences.
The integer scale in the comparison absorbs the factor of eight. -/
theorem sound {n d h Y Z s : ℕ} {X : ℤ} (u : Data) (hr : u.numeric d h) (hn : 2^h ≤ n)
    (hp : (top n 9 u.a.p : ℤ) ∣ X) (hq : top n 9 u.b.p ∣ Y) (hw : top n 9 u.c.p ∣ Z)
    (hy : 0 < Y) (hY : Y ≤ 8*n) (hZ : Z ≤ 8*n)
    (hs1 : s ≤ 1) (hsgn : (-1 : ℤ)^s * ((Y : ℤ) - X) = Z) :
    u.value (low 9 d n) < u.C := by
  obtain ⟨ha,hb,hc,hac,hbc,hev,hT,hM,hN,hR,hG,he,hh,hd,hK,ht,hj,hs,ua,ub,uc⟩ := hr
  have hn' : 0 < n := (pow_pos (by decide : 0 < 2) h).trans_le hn
  let k := Nat.log u.H (u.K*n)
  have ht' : u.t ≤ k :=
    Nat.le_log_of_pow_le hh ((Bits.le_of_test ht).trans (hn.trans (Nat.le_mul_of_pos_left _ hK)))
  have hk : u.H^k ≤ u.K*n := Nat.pow_log_le_self _ (Nat.mul_pos hK hn').ne'
  have hH : 0 < u.H := Nat.zero_lt_of_lt hh
  obtain ⟨P,vp,hpa,hpx⟩ := take hn' hH hK hk ua
  obtain ⟨Q,vq,hqb,hqy⟩ := take hn' hH hK hk ub
  obtain ⟨W,vw,hwd,hwz⟩ := take hn' hH hK hk uc
  have hcop : Nat.Coprime (P*Q) W :=
    (Nat.Coprime.of_dvd hpa hwd (hac.pow _ _)).mul_left
      (Nat.Coprime.of_dvd hqb hwd (hbc.pow _ _))
  have hsiz := Pade.Triple.upper (n:=n) (r:=k+1) ha hb hc hT hM hN hR hG
    hpa hqb hwd (dvd_trans (by exact_mod_cast hpx : (P : ℤ) ∣ (top n 9 u.a.p : ℤ)) hp) (hqy.trans hq) (hwz.trans hw) hcop hy hY hZ
    (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero hev)) hs1 hsgn
  by_contra! hv
  apply not_le_of_gt (supply (u:=u) hd hh hK ht' hj hs ((vp.mul vq).mul vw)
    hv (Nat.lt_pow_succ_log_self hh _) he)
  refine hsiz.trans ?_
  rw [K, mul_right_comm 8 _ n, mul_assoc (8*n), add_mul]
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left _ _) _))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _))

end Data
end Erdos699.Peaks.Nine.Three
