module

public import Erdos699.EightBinomialP
public import Erdos699.EightBinomialFineGain
import all Erdos699.EightBinomialFineGain
import all Erdos699.EightEarlyAPTrimDivide
import all Erdos699.EightAPCost

/-!
# Arithmetic-progression rows with binomial height bounds

The two forms use the sharpened binomial estimates. The bound for the
common divisor discards one layer of prime powers at each prime.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval.Fine
open Erdos699.Seven.Four Erdos699.Seven.Analytic Slots Nine
open BinomialSharp (pc ph)
open Binomial (qc qh)

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

theorem lower {x y z G r i j a : ℕ} {p q M N c d : ℤ} (hb : Bound x y z G) (hr : 150000 ≤ r)
    (hi : x*r ≤ i) (hi' : i ≤ x*r+1) (hij : i+j=(x+y)*r)
    (h1 : (p:ℚ) = (F (half ((x+y+z)*r)) (-half (z*r)) i).eval (((M:ℚ)-1)/4))
    (h2 : (q:ℚ) = (N:ℚ) * (F (-half (z*r)) (half ((x+y+z)*r)) j).eval (((M:ℚ)-1)/4))
    (hne : d*q-c*p ≠ 0) (ha : a ∣ (d*q-c*p).natAbs)
    (hs : ∀ t : ℕ, t.Prime → 180 < t → ¬t ∣ a) :
    a * G^r ≤ (d*q-c*p).natAbs := by
  let f := shifted (x*r) (y*r) (z*r)
  have hR : 0 < r := by omega
  have hZ := Nat.mul_pos hb.2.2.1 hR
  have hS := Nat.mul_le_mul_right r hb.2.2.2.1
  have hU := Nat.mul_le_mul_right r (show 2 ≤ 2*(x+y+z) by have := hb.1;omega)
  have hf : ∀ l : ℕ, f l ≤ if l ≤ 2*(x+y+z)*r then 1 else 0 := by
    intro l
    unfold f shifted
    split
    next h =>
      rw [ite_eq_left]
      by_contra! h'
      rw [Nat.div_eq_of_lt (show 2*(x*r+y*r+z*r) < l by
        simpa only [Nat.mul_assoc 2,add_mul] using h'),
        Nat.div_eq_of_lt (show z*r < l by
          rw [Nat.mul_assoc 2,add_mul,add_mul] at h'
          omega)] at h
      exact (Nat.not_succ_le_zero _) h
    · exact Nat.zero_le _
  have hz := Int.natAbs_pos.mpr hne
  have hd : pack (2*(x+y+z)*r) f * a ∣ cost (r/20+1) (r/360+1) * (x*r+1) * (d*q-c*p).natAbs := by
    have hsq : 2*(x+y+z)*r ≤ (r/20+1)^2 := by
      calc
        _ ≤ 7200*(r/20+1) := by omega
        _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    have hcube : 2*(x+y+z)*r ≤ (r/360+1)^3 := by
      calc
        _ ≤ 360^2 * (r/360+1) := by omega
        _ ≤ _ := by
          rw [show (r/360+1)^3 = (r/360+1)^2 * (r/360+1) by rw [pow_succ]]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    apply all_dvd (by omega) hsq hcube (by omega) hz ha hs hf
    intro t e ht ht0 he hc hn
    rw [add_mul,add_mul] at h1 h2
    rw [add_mul] at hij
    have h := Trim.divide hZ hi hi' hij h1 h2 ht (by omega) he hc hn
    have hh := dvd_sub (dvd_mul_of_dvd_right h.2 d) (dvd_mul_of_dvd_right h.1 c)
    simpa using Int.natAbs_dvd_natAbs.mpr hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (cost_pos (r/20+1) (r/360+1)) (Nat.succ_pos (x*r)))
  rw [mul_comm a,← mul_assoc]
  exact (Nat.mul_le_mul_right a (gain hb hr)).trans
    (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (cost_pos _ _) (Nat.succ_pos _)) hz) hd)


def Check (s : OddSeed) (u : CostRow) (Y x y z G W : ℕ) : Prop :=
  150000 ≤ u.t ∧ s.good ∧ 0 < s.t ∧ (Y:ℤ) = s.y^2 ∧ 1 < Y ∧ Y ≤ 2401 ∧
  0 < s.a ∧ s.a ≤ 7 ∧ 0 < s.b ∧ s.b ≤ 7 ∧
  u.a = s.a ∧ u.b = s.b ∧ u.c = 2 ∧
  u.x = s.e*(2*(x+z)) ∧ u.y = s.f*(x+y) ∧ u.z = s.g*(x+y) ∧
  u.H * ((Y*(x+y+z))^(x+y+z)) ≤ u.J * G * (x^x * (Y*(y+z))^y * (x+Y*(y+z))^z) ∧
  (Y+(Y-1)*W)^(x+y+z) ≤ u.J * G * (W^y * (1+W)^x) ∧
  x ≤ y+z ∧ x+y+z ≤ Y*z ∧ W ≤ 1024 ∧ 0 < W

instance (s : OddSeed) (u : CostRow) (Y x y z G W : ℕ) :
    Decidable (Check s u Y x y z G W) := by
  unfold Check
  infer_instance

private theorem upper_constants {s : OddSeed} {u : CostRow} {Y x y z G W : ℕ}
    (hbnd : Bound x y z G) (hu : Check s u Y x y z G W) :
    u.H * pc Y x y z ≤ (u.J:ℚ)*G ∧ qc Y x y z W ≤ (u.J:ℚ)*G := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,hq,_,_,_,hW⟩ := hu
  have hx := hbnd.1
  have hy := hbnd.2.1
  constructor
  · rw [pc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast hp
  · rw [qc,div_le_iff₀ (by positivity)]
    exact_mod_cast hq

private def Result (u : CostRow) (r : ℕ) (c d : ℤ) : Prop :=
  ∃ p q : ℤ, (u.a:ℤ)^(u.x*r+1) ∣ q ∧
    (u.b:ℤ)^(u.y*r+1) ∣ p+q ∧ (u.c:ℤ)^(u.z*r+1) ∣ p-q ∧
    ∀ a : ℕ, a ∣ (d*q-c*p).natAbs → (∀ t : ℕ, t.Prime → 180 < t → ¬t ∣ a) →
      a < 2^40*u.J^r

private theorem forms {s : OddSeed} {u : CostRow} {Y x y z G W i j r : ℕ} {c d : ℤ}
    (hbnd : Bound x y z G) (hu : Check s u Y x y z G W) (hv : u.valid)
    (hr : u.t ≤ r) (hi : x*r ≤ i) (hi' : i ≤ x*r+1) (he : i+j=(x+y)*r)
    (hc : c.natAbs ≤ u.H^r) (hd : d.natAbs ≤ 7)
    (hn : (d:ℚ) * ((s.y:ℚ)^(2*((x+y+z)*r-j)+1) *
      (F (-half (z*r)) (half ((x+y+z)*r)) j).eval (s.t:ℚ)) -
      c * (F (half ((x+y+z)*r)) (-half (z*r)) i).eval (s.t:ℚ) ≠ 0) :
    Result u r c d := by
  obtain ⟨hp0,hq0⟩ := upper_constants hbnd hu
  obtain ⟨ht,hs,_,hy,hY,hB,_,_,_,_,h2,h3,h7,hx,hy',hz,_,_,hxy,hzY,hwW,hW⟩ := hu
  have hzr := Nat.mul_pos hbnd.2.2.1 (by omega : 0 < r)
  have hw : (0:ℚ) < W := by exact_mod_cast hW
  obtain ⟨p,q,hp,hq,ha,hb,hc'⟩ := odd_forms (A:=(x+y+z)*r) (D:=z*r) (m:=i) (k:=j)
    hs hzr (by rw [add_mul,he])
  have hne : d*q-c*p ≠ 0 := by
    intro h
    apply hn
    rw [← hp,← hq]
    exact_mod_cast h
  have he' := he
  rw [add_mul] at he'
  have hj : j ≤ y*r := by omega
  have ht' : (s.t:ℚ) = ((Y:ℚ)-1)/4 := by
    have hs' : (s.y:ℚ)^2 = 1+4*(s.t:ℚ) := by exact_mod_cast hs.1
    have hy' : (Y:ℚ) = (s.y:ℚ)^2 := by exact_mod_cast hy
    linarith
  rw [ht'] at hp hq
  refine ⟨p,q,?_,?_,?_,?_⟩
  · rw [h2,hx,mul_assoc]
    refine (pow_dvd_pow _ ?_).trans ha
    have := Nat.mul_le_mul_left s.e (show 2*(x+z)*r ≤ 2*((x+y+z)*r-j) by
      rw [Nat.mul_assoc 2,add_mul,add_mul (x+y),add_mul x y];omega)
    omega
  · rwa [h3,hy',mul_assoc,← he]
  · rw [h7,hz,mul_assoc,← he]
    exact hc'
  intro a hdiv hsmall
  have hmul := lower (M:=(Y:ℤ)) (N:=s.y^(2*((x+y+z)*r-j)+1)) hbnd (ht.trans hr) hi hi' he
    (by simpa only [Int.cast_natCast] using hp)
    (by simpa only [Int.cast_natCast,Int.cast_pow] using hq) hne hdiv hsmall
  have hY' : (2:ℚ) ≤ Y := by exact_mod_cast (by omega : 2 ≤ Y)
  have hB' : (Y:ℚ) ≤ 2401 := by exact_mod_cast hB
  have hY0 : (1:ℚ) < Y := by linarith
  have hy0 : (0:ℚ) < Y-1 := by linarith
  have hp' := ph (z:=z) hY0 hB' he hi hi' hbnd.1 hxy (by have := hbnd.2.2.2.1;omega)
  have hq' := qh hY' hB' (by exact_mod_cast hy : (Y:ℚ) = (s.y:ℚ)^2) he hi hw hwW hzY
  rw [← hp] at hp'
  rw [← hq] at hq'
  let J : ℚ := u.J*G
  have hJ : 0 < J := by
    have ht := hv.2.1
    have hG := hbnd.2.2.2.2.1
    unfold J
    positivity
  have hcp : (c.natAbs:ℚ)*p.natAbs ≤ 2^36*J^r := by
    rw [show (p.natAbs:ℚ)=|(p:ℚ)| by rw [Nat.cast_natAbs,Int.cast_abs]]
    refine (mul_le_mul (show (c.natAbs:ℚ) ≤ (u.H:ℚ)^r by exact_mod_cast hc)
      hp' (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold pc;positivity) hp0 _) (by positivity)
  have hdq : (d.natAbs:ℚ)*q.natAbs ≤ 7*(2^36*J^r) := by
    rw [show (q.natAbs:ℚ)=|(q:ℚ)| by rw [Nat.cast_natAbs,Int.cast_abs]]
    exact mul_le_mul (by exact_mod_cast hd) (hq'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold qc;positivity) hq0 _) (by positivity))) (abs_nonneg _) (by norm_num)
  have hlt : (d.natAbs:ℚ)*q.natAbs + (c.natAbs:ℚ)*p.natAbs < 2^40*J^r := by
    have := pow_pos hJ r
    linarith
  have hu' : (d*q-c*p).natAbs < (2^40*u.J^r)*G^r := by
    rw [sub_eq_add_neg]
    refine (Int.natAbs_add_le _ _).trans_lt ?_
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul,mul_assoc,← mul_pow]
    unfold J at hlt
    exact_mod_cast hlt
  exact Nat.lt_of_mul_lt_mul_right (hmul.trans_lt hu')

private theorem choose_forms {s : OddSeed} {u : CostRow} {Y x y z G W r : ℕ} {c d : ℤ}
    (hbnd : Bound x y z G) (hu : Check s u Y x y z G W) (hv : u.valid)
    (hr : u.t ≤ r) (hc : c.natAbs ≤ u.H^r) (hd : d.natAbs ≤ 7) (hd0 : d ≠ 0) :
    Result u r c d := by
  have hr' := hu.1.trans hr
  have ht : (0:ℚ) < s.t := by exact_mod_cast hu.2.2.1
  have hy : (s.y:ℚ)^2 = 1+4*(s.t:ℚ) := by exact_mod_cast hu.2.1.1
  have hzr := Nat.mul_pos hbnd.2.2.1 (by omega : 0 < r)
  have hyr := Nat.mul_pos hbnd.2.1 (by omega : 0 < r)
  have hz := nonzero_odd (A:=(x+y+z)*r) (D:=z*r) (m:=x*r) (k:=y*r-1) (c:=c)
    ht hy hzr (by rw [add_mul,add_mul];omega) hd0
  rcases hz with hz|hz
  · exact forms (i:=x*r) (j:=y*r-1+1) hbnd hu hv hr le_rfl (by omega) (by rw [add_mul];omega) hc hd hz
  · exact forms (i:=x*r+1) (j:=y*r-1) hbnd hu hv hr (by omega) le_rfl (by rw [add_mul];omega) hc hd hz

private theorem avoid {p a t N : ℕ} (hp : 0 < p) (hp' : p ≤ 7) (ha : a ∣ p^N)
    (ht : t.Prime) (h : 180 < t) : ¬ t ∣ a :=
  fun hd => Nat.not_dvd_of_pos_of_lt hp (by omega : p < t) (ht.dvd_of_dvd_pow (hd.trans ha))

theorem sound {s : OddSeed} {u : CostRow} {Y x y z G W n i j l : ℕ}
    (hbnd : Bound x y z G) (hu : Check s u Y x y z G W) (hv : u.valid)
    (hn : 2^100000000 ≤ n) (hi : i < 8) (hj : j < 8) (hl : l < 8)
    (di : top n 8 u.a ∣ n-i) (dj : top n 8 u.b ∣ n-j) (dl : top n 8 u.c ∣ n-l)
    (hap : j+l = 2*i) (hne : j ≠ l) :
    u.value (low 8 1000000 n) < u.C := by
  obtain ⟨hn8,hlt⟩ := CostRow.start hv.1 (L:=100000000) (by decide) hv.2.2.2.2.2.2.2.2.1 hn
  clear hn
  have hv0 := hv
  obtain ⟨hH,_,hab,hac,hbc,ca,cb,cc,_,hJ,hS⟩ := hv0
  let k := Nat.log u.H n
  have hn0 : 0 < n := by omega
  have hH0 : 0 < u.H := by omega
  have hk : u.H^k ≤ n := Nat.pow_log_le_self _ hn0.ne'
  obtain ⟨a,va,ha,ta⟩ := CostRow.take hn0 hH0 hk ca
  obtain ⟨b,vb,hb,tb⟩ := CostRow.take hn0 hH0 hk cb
  obtain ⟨c,vc,hc,tc⟩ := CostRow.take hn0 hH0 hk cc
  let f : ℤ := (n:ℤ)-i
  let d : ℤ := (l:ℤ)-i
  have hf : f.natAbs ≤ u.H^(k+1) := by
    have h : f.natAbs ≤ n := by unfold f;omega
    exact h.trans (Nat.lt_pow_succ_log_self hH _).le
  obtain ⟨p,q,h2,h3,h7,hz⟩ := choose_forms (r:=k+1) (c:=f) (d:=d) hbnd hu hv
    (by unfold k; omega) hf (by unfold d; omega) (by unfold d; omega)
  have hd : a*b*c ∣ (d*q-f*p).natAbs := by
    refine CostRow.linear ((show (a:ℤ) ∣ (u.a:ℤ)^(u.x*(k+1)+1) by exact_mod_cast ha).trans h2)
      ((show (b:ℤ) ∣ (u.b:ℤ)^(u.y*(k+1)+1) by exact_mod_cast hb).trans h3)
      ((show (c:ℤ) ∣ (u.c:ℤ)^(u.z*(k+1)+1) by exact_mod_cast hc).trans h7)
      ?_ ?_ ?_ (Nat.Coprime.of_dvd ha hb (hab.pow _ _))
      (Nat.Coprime.of_dvd ha hc (hac.pow _ _)) (Nat.Coprime.of_dvd hb hc (hbc.pow _ _))
    · rw [show f = ((n-i:ℕ):ℤ) by unfold f; omega]
      exact_mod_cast ta.trans di
    · rw [show f+d = ((n-j:ℕ):ℤ) by unfold f d; omega]
      exact_mod_cast tb.trans dj
    · rw [show f-d = ((n-l:ℕ):ℤ) by unfold f d; omega]
      exact_mod_cast tc.trans dl
  by_contra! hh
  have h := CostRow.lower hH hlt hJ hS ((va.mul vb).mul vc) hh
  refine (not_lt_of_ge h) (hz _ hd ?_)
  obtain ⟨_,_,_,_,_,_,hpa,hpa',hpb,hpb',h1,h2,h3,_⟩ := hu
  intro t ht hht
  rw [ht.dvd_mul,ht.dvd_mul]
  exact not_or.mpr ⟨not_or.mpr ⟨avoid (h1.symm ▸ hpa) (h1.symm ▸ hpa') ha ht hht,
    avoid (h2.symm ▸ hpb) (h2.symm ▸ hpb') hb ht hht⟩,avoid (by omega) (by omega) hc ht hht⟩

end Erdos699.Peaks.Eight.AP.Interval.Fine
