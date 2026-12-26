module

public import Erdos699.NineTriple
public import Erdos699.NineGainUpper
public import Erdos699.NineTriplePosition
public import Erdos699.NineJointCapacity
import all Erdos699.NineTriple

/-!
# Three prime powers with a common divisor of the three Padé forms

The numerical conditions use the reduced estimates E and G. A separate
hypothesis supplies the common factor at every required scale and sign.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Three
open Slots Erdos699.Seven Erdos699.Seven.JointPade

set_option maxHeartbeats 2800000
set_option exponentiation.threshold 1000000000

/-- The two equivalent orientations of the signed difference. -/
theorem sign_iff {X Y Z : ℤ} {s : ℕ} :
    (-1 : ℤ)^s * (Y - X) = Z ↔ X = Y - (-1 : ℤ)^s * Z := by
  have h : ((-1 : ℤ)^s)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  constructor
  · intro he
    rw [← he, ← mul_assoc, ← pow_two, h, one_mul]
    ring
  · intro he
    rw [he, sub_sub_cancel, ← mul_assoc, ← pow_two, h, one_mul]

namespace Data

def commonGain (u : Data) (L : ℕ) : Prop :=
  ∀ k s : ℕ, u.t ≤ k → s ≤ 1 →
    Pade.Triple.Common (u.x*k) (u.y*k+s) (u.z*k) (L^k) u.a.base u.b.base u.c.base

def gained (u : Data) (L d h : ℕ) : Prop :=
  let A := u.a.base
  let B := u.b.base
  let D := u.c.base
  0 < L ∧ A = B + D ∧ 0 < B ∧ 0 < D ∧ Nat.Coprime A D ∧ Nat.Coprime B D ∧
  u.y % 2 = 0 ∧ 0 < u.T ∧ u.T*A < u.M ∧ u.T*A < u.N ∧
  D^(u.y+u.z)*u.M^(u.x+u.y+u.z) ≤
    ((u.M-u.T*A)^u.y*(u.M-u.T*B)^u.z)*(u.T^u.x*(u.E*L)) ∧
  B^(u.x+u.y)*u.N^(u.z+u.x+u.y) ≤
    ((u.N-u.T*D)^u.x*(u.N-u.T*A)^u.y)*(u.T^u.z*(u.G*L)) ∧
  0 < u.E ∧ 1 < u.H ∧ 0 < d ∧ 0 < u.K ∧
  Bits.test u.H u.t 2 h ∧
  Bits.product u.J d 2 u.s u.H u.C 1 0 ∧
  Bits.product u.J d u.K u.caps 2 (u.s*u.t) 1 0 ∧
  u.a.ok u.H (u.x+u.z) d ∧ u.b.ok u.H (u.x+u.y) d ∧ u.c.ok u.H (u.y+u.z) d

instance (u : Data) (L d h : ℕ) : Decidable (u.gained L d h) := by
  unfold gained
  dsimp only
  infer_instance

/-- The top powers may be attached to multiples of the three differences.
The integer scale in the comparison absorbs the factor of eight. -/
theorem sound_gain {n d h Y Z s L : ℕ} {X : ℤ} (u : Data) (hr : u.gained L d h)
    (hcom : u.commonGain L) (hn : 2^h ≤ n)
    (hp : (top n 9 u.a.p : ℤ) ∣ X) (hq : top n 9 u.b.p ∣ Y) (hw : top n 9 u.c.p ∣ Z)
    (hy : 0 < Y) (hY : Y ≤ 8*n) (hZ : Z ≤ 8*n)
    (hs1 : s ≤ 1) (hsgn : X = (Y : ℤ) - (-1 : ℤ)^s * (Z : ℤ)) :
    u.value (low 9 d n) < u.C := by
  obtain ⟨hL,ha,hb,hc,hac,hbc,hev,hT,hM,hN,hR,hG,he,hh,hd,hK,ht,hj,hs,ua,ub,uc⟩ := hr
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
  have hsiz := Pade.Triple.upper_gain (L:=L) (n:=n) (r:=k+1) ha hb hc hT hM hN hR hG
    hpa hqb hwd (dvd_trans (by exact_mod_cast hpx : (P : ℤ) ∣ (top n 9 u.a.p : ℤ)) hp) (hqy.trans hq) (hwz.trans hw) hcop hy hY hZ
    (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero hev)) hs1 (sign_iff.mpr hsgn)
    hL (hcom (k+1) s (ht'.trans (Nat.le_succ _)) hs1)
  by_contra! hv
  apply not_le_of_gt (supply (u:=u) hd hh hK ht' hj hs ((vp.mul vq).mul vw)
    hv (Nat.lt_pow_succ_log_self hh _) he)
  refine hsiz.trans ?_
  rw [K, mul_right_comm 8 _ n, mul_assoc (8*n), add_mul]
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left _ _) _))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _))

/-- The first and third primes may coincide in position. In this case
their combined contribution is bounded by the capacity of that slot. -/
theorem any_positions_gain {n L : ℕ} (u : Data)
    (ha : u.a.p = 3) (hb : u.b.p = 2) (hc : u.c.p = 7)
    (hC : 1000000 + u.b.cap ≤ u.C) (hr : u.gained L 1000000 100000000)
    (hcom : u.commonGain L)
    (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    u.value (low 9 1000000 n) < u.C := by
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 9) n p
  by_cases he : pos 3 = pos 7
  · have hd' : ∀ p ∈ ({3,7} : Finset ℕ), top n 9 p ∣ n-pos 7 := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [← he]; exact hd 3
      · exact hd 7
    have hu := collision_low ((ht 7).trans_le hn9) (by decide : 0 < 1000000)
      (by decide : ∀ p ∈ ({3,7} : Finset ℕ), p.Prime) hd'
    rw [Finset.sum_pair (by decide : (3 : ℕ) ≠ 7)] at hu
    unfold Data.value
    rw [ha,hb,hc]
    clear hn
    omega
  obtain ⟨X,Y,Z,s,hX,hY,hZ,hY0,hY8,hZ8,hs,hsg⟩ :=
    Pade.Triple.positions hn9 (ht 3) (ht 2) (ht 7) he
  refine Data.sound_gain u hr hcom hn ?_ ?_ ?_ hY0 hY8 hZ8 hs (sign_iff.mp hsg)
  · rw [ha]
    exact dvd_trans (by exact_mod_cast hd 3 : (top n 9 3 : ℤ) ∣ (↑(n-pos 3) : ℤ)) hX
  · rw [hb]
    exact (hd 2).trans hY
  · rw [hc]
    exact (hd 7).trans hZ

end Data
end Erdos699.Peaks.Nine.Three
