module

public import Erdos699.EightEarlyAPTrimGain
public import Erdos699.EightAPEven
import all Erdos699.EightAPEven
import all Erdos699.EightAPCost
import all Erdos699.EightEarlyAPDivide

/-!
# An even middle seed with a common factor removed

The integer forms for the middle value 8 already include the powers of 4
clearing the denominators. The shifted residue calculation therefore gives
divisibility of the forms directly, at all the primes retained by the mask.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval.EvenGain
open Erdos699.Seven.Four Erdos699.Seven.Analytic Slots Nine
open Trim (Bound charge charge_pos gain)
set_option exponentiation.threshold 1000000000
set_option Elab.async false
set_option maxHeartbeats 2500000

private theorem divide {x y z t e i j : ℕ} {p q M N : ℤ} (hz : 0 < z)
    (hi : x ≤ i) (hi' : i ≤ x+1) (hij : i+j=x+y)
    (h1 : (p:ℚ) = 4^i * (F (half (x+y+z)) (-half z) i).eval (((M:ℚ)-1)/4))
    (h2 : (q:ℚ) = (N:ℚ) * 4^j * (F (-half z) (half (x+y+z)) j).eval (((M:ℚ)-1)/4))
    (ht : t.Prime) (ht0 : 180 < t) (he : 0 < e)
    (hc : shifted x y z (t^e) = 1) (hn : ¬t^e ∣ x+1) :
    (t:ℤ) ∣ p ∧ (t:ℤ) ∣ q := by
  have hod : t^e%2=1 := Nat.odd_iff.mp ((ht.odd_of_ne_two (by omega)).pow)
  have hQ := one_lt_pow₀ ht.one_lt he.ne'
  have hv (k : ℕ) := odd_residue (i:=k) hQ hod hz hc hn
  constructor
  · obtain ⟨a,b,ha,hb,h0,hA,hD,hl⟩ := hv i (by omega)
    obtain ⟨u,hu,hu'⟩ := scaled_eval ht hz ha hb h0 hA hD hl M
    have h : u = p := by exact_mod_cast hu'.trans h1.symm
    exact h ▸ hu
  · obtain ⟨a,b,ha,hb,h0,hA,hD,hl⟩ := hv j (by omega)
    obtain ⟨u,hu,hu'⟩ := scaled_other ht hz ha hb h0 hA hD hl M
    have h : N*u = q := by
      have ht' : (N:ℚ)*u = (q:ℚ) := by rw [hu',h2];ring
      exact_mod_cast ht'
    rw [← h]
    exact dvd_mul_of_dvd_right hu N

private theorem lower {x y z G r i j a : ℕ} {p q M N c d : ℤ} (hb : Bound x y z G) (hr : 75500 ≤ r)
    (hi : x*r ≤ i) (hi' : i ≤ x*r+1) (hij : i+j=(x+y)*r)
    (h1 : (p:ℚ) = 4^i * (F (half ((x+y+z)*r)) (-half (z*r)) i).eval (((M:ℚ)-1)/4))
    (h2 : (q:ℚ) = (N:ℚ) * 4^j * (F (-half (z*r)) (half ((x+y+z)*r)) j).eval (((M:ℚ)-1)/4))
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
  have hd : pack (2*(x+y+z)*r) f * a ∣ charge (2*(x+y+z)) x r * (d*q-c*p).natAbs := by
    apply mass_dvd (B:=1080) (u:=r/3+1) (y:=x*r+1) (by omega) (by omega) (by omega)
      (by omega) (by omega) hz ha (fun t ht h => hs t ht (by omega)) hf
    intro t e ht ht0 he _ hc hn
    rw [add_mul,add_mul] at h1 h2
    rw [add_mul] at hij
    have h := divide hZ hi hi' hij h1 h2 ht (by omega) he hc hn
    have hh := dvd_sub (dvd_mul_of_dvd_right h.2 d) (dvd_mul_of_dvd_right h.1 c)
    simpa using Int.natAbs_dvd_natAbs.mpr hh
  apply Nat.le_of_mul_le_mul_left _ (charge_pos (2*(x+y+z)) x r)
  rw [mul_comm a,← mul_assoc]
  exact (Nat.mul_le_mul_right a (Trim.gain hb hr)).trans
    (Nat.le_of_dvd (Nat.mul_pos (charge_pos _ _ _) hz) hd)

private def Result (u : CostRow) (r : ℕ) (c d : ℤ) : Prop :=
  ∃ p q : ℤ, (u.a:ℤ)^(u.x*r+1) ∣ q ∧
    (u.b:ℤ)^(u.y*r+1) ∣ p+q ∧ (u.c:ℤ)^(u.z*r+1) ∣ p-q ∧
    ∀ a : ℕ, a ∣ (d*q-c*p).natAbs → (∀ t : ℕ, t.Prime → 180 < t → ¬t ∣ a) →
      a < 2^40*u.J^r

def Check (u : CostRow) (x y z G : ℕ) : Prop :=
  75500 ≤ u.t ∧ evenCheck {u with J := u.J*G} (x+y+z) z x y

instance (u : CostRow) (x y z G : ℕ) : Decidable (Check u x y z G) := by
  unfold Check
  infer_instance

private theorem heights {u : CostRow} {x y z G : ℕ} (hu : Check u x y z G) :
    (u.H:ℚ) * pCost (x+y+z) x y ≤ (u.J:ℚ)*G ∧
    qCost (x+y+z) z x y ≤ (u.J:ℚ)*G := by
  suffices ∀ v : CostRow, evenCheck v (x+y+z) z x y →
      (v.H:ℚ) * pCost (x+y+z) x y ≤ v.J ∧ qCost (x+y+z) z x y ≤ v.J by
    simpa only [Nat.cast_mul] using this _ hu.2
  intro v h
  have hp := h.2.2.2.2.2.2.2.2.2.1
  have hq := h.2.2.2.2.2.2.2.2.2.2
  rw [← mul_assoc,← mul_assoc,mul_comm v.J] at hp
  rw [mul_comm v.J] at hq
  constructor
  · rw [pCost,div_pow,div_pow]
    field_simp
    exact_mod_cast hp
  · rw [qCost,div_pow,div_pow,div_pow]
    field_simp
    exact_mod_cast hq

private theorem forms {u : CostRow} {x y z G i j E r : ℕ} {c d : ℤ}
    (hbnd : Bound x y z G) (hu : Check u x y z G) (hv : u.valid)
    (hr : u.t ≤ r) (hc : c.natAbs ≤ u.H^r) (hd : d.natAbs ≤ 7)
    (hD : 1 ≤ z*r) (hi : x*r ≤ i) (hi' : i ≤ x*r+1) (he : i+j = (x+y)*r)
    (hs : 2*j+E = 2*i+3*(2*((x+y+z)*r-j)+1))
    (hn : d * (2^E * form (neg_int hD) (half_int ((x+y+z)*r)) j) -
      c * form (half_int ((x+y+z)*r)) (neg_int hD) i ≠ 0) :
    Result u r c d := by
  obtain ⟨hp0,hq0⟩ := heights hu
  have hA : (x+y+z)*r = i+j+z*r := by rw [add_mul,he]
  let p := form (half_int ((x+y+z)*r)) (neg_int hD) i
  let q := 2^E * form (neg_int hD) (half_int ((x+y+z)*r)) j
  have he' := he
  obtain ⟨ht,_,_,_,h2,h3,h7,hx,hy,hz,_⟩ := hu
  change u.a = 2 at h2
  change u.b = 3 at h3
  change u.c = 7 at h7
  change u.x + 8*y = 6*(x+y+z)+2*x at hx
  change u.y = 2*(x+y) at hy
  change u.z = x+y at hz
  have hex := congrArg (· * r) hx
  simp only [add_mul,mul_assoc] at hex he'
  rw [add_mul,add_mul] at hA
  have hl : u.x*r+1 ≤ E := by
    rw [add_mul,add_mul] at hs
    omega
  have hA' : (x+y+z)*r = i+j+z*r := by rw [add_mul,he]
  obtain ⟨hd7,hd9⟩ := endpoints hD hA' hs
  rw [show (9:ℤ) = 3^2 by decide,← pow_mul] at hd9
  rw [Result,h2,h3,h7,hy,hz]
  norm_num only [Nat.cast_ofNat]
  refine ⟨p,q,dvd_mul_of_dvd_left (pow_dvd_pow _ hl) _,?_,?_,?_⟩
  · rw [mul_assoc 2 (x+y) r,← he]
    exact (pow_dvd_pow _ (by omega)).trans hd9
  · rw [← he]
    exact (pow_dvd_pow _ (by omega)).trans hd7
  intro a hdiv hsmall
  have hp : (p:ℚ) = 4^i *
      (F (half ((x+y+z)*r)) (-half (z*r)) i).eval ((((64:ℤ):ℚ)-1)/4) := by
    unfold p
    rw [form_eq]
    norm_num
  have hq : (q:ℚ) = ((2^E:ℤ):ℚ) * 4^j *
      (F (-half (z*r)) (half ((x+y+z)*r)) j).eval ((((64:ℤ):ℚ)-1)/4) := by
    unfold q
    rw [Int.cast_mul,form_eq]
    norm_num [mul_assoc]
  have hmul := lower hbnd (ht.trans hr) hi hi' he hp hq hn hdiv hsmall
  have hp' := pHeight hD hA' he hi'
  have hq' := qHeight hD hA' he hi' hi hs
  let J : ℚ := u.J*G
  have hJ : 0 < J := by
    have ht := hv.2.1
    have hG := hbnd.2.2.2.2.1
    unfold J
    positivity
  have hcp : (c.natAbs:ℚ)*p.natAbs ≤ 2^20*J^r := by
    rw [show (p.natAbs:ℚ)=|(p:ℚ)| by rw [Nat.cast_natAbs,Int.cast_abs]]
    refine (mul_le_mul (show (c.natAbs:ℚ) ≤ (u.H:ℚ)^r by exact_mod_cast hc)
      hp' (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold pCost;positivity) hp0 _) (by positivity)
  have hdq : (d.natAbs:ℚ)*q.natAbs ≤ 7*(2^20*J^r) := by
    rw [show (q.natAbs:ℚ)=|(q:ℚ)| by rw [Nat.cast_natAbs,Int.cast_abs]]
    exact mul_le_mul (by exact_mod_cast hd) (hq'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold qCost;positivity) hq0 _) (by positivity))) (abs_nonneg _) (by norm_num)
  have hlt : (d.natAbs:ℚ)*q.natAbs + (c.natAbs:ℚ)*p.natAbs < 2^40*J^r := by
    have := pow_pos hJ r
    linarith
  have hu' : (d*q-c*p).natAbs < (2^40*u.J^r)*G^r := by
    rw [sub_eq_add_neg]
    refine (Int.natAbs_add_le _ _).trans_lt ?_
    rw [Int.natAbs_neg,Int.natAbs_mul d q,Int.natAbs_mul c p,mul_assoc,← mul_pow]
    unfold J at hlt
    exact_mod_cast hlt
  exact Nat.lt_of_mul_lt_mul_right (hmul.trans_lt hu')

private theorem choose_forms {u : CostRow} {x y z G r : ℕ} {c d : ℤ}
    (hbnd : Bound x y z G) (hu : Check u x y z G) (hv : u.valid)
    (hr : u.t ≤ r) (hc : c.natAbs ≤ u.H^r) (hd : d.natAbs ≤ 7) (hd0 : d ≠ 0) :
    Result u r c d := by
  have hr' := hu.1.trans hr
  have hD : 1 ≤ z*r := Nat.mul_pos hbnd.2.2.1 (by omega : 0 < r)
  have hk : 1 ≤ y*r := Nat.mul_pos hbnd.2.1 (by omega : 0 < r)
  have hx : u.x + 8*y = 6*(x+y+z)+2*x := hu.2.2.2.2.2.2.2.1
  have hex := congrArg (· * r) hx
  simp only [add_mul,mul_assoc] at hex
  have ha : (x+y+z)*r = x*r+y*r+z*r := by rw [add_mul,add_mul]
  have hz := nonzero (A:=(x+y+z)*r) (m:=x*r) (k:=y*r-1) (E:=u.x*r+3)
    (c:=c) hD (by omega) (by omega) hd0
  rcases hz with hz|hz
  · exact forms hbnd hu hv hr hc hd hD le_rfl (by omega) (by rw [add_mul];omega) (by omega) hz
  · exact forms hbnd hu hv hr hc hd hD (by omega) le_rfl (by rw [add_mul];omega) (by omega) hz

private theorem avoid {p a t N : ℕ} (hp : 0 < p) (hp' : p ≤ 7) (ha : a ∣ p^N)
    (ht : t.Prime) (h : 180 < t) : ¬ t ∣ a :=
  fun hd => Nat.not_dvd_of_pos_of_lt hp (by omega : p < t) (ht.dvd_of_dvd_pow (hd.trans ha))

theorem sound {u : CostRow} {x y z G n i j l : ℕ}
    (hbnd : Bound x y z G) (hu : Check u x y z G) (hv : u.valid)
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
  have ha' : u.a = 2 := hu.2.2.2.2.1
  have hb' : u.b = 3 := hu.2.2.2.2.2.1
  have hc' : u.c = 7 := hu.2.2.2.2.2.2.1
  intro t ht hht
  rw [ht.dvd_mul,ht.dvd_mul]
  exact not_or.mpr ⟨not_or.mpr ⟨avoid (by omega) (by omega) ha ht hht,
    avoid (by omega) (by omega) hb ht hht⟩,avoid (by omega) (by omega) hc ht hht⟩

end Erdos699.Peaks.Eight.AP.Interval.EvenGain
