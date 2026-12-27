module

public import Erdos699.EightTightHeight
public import Erdos699.EightEarlyFlipFast
public import Erdos699.SevenFourSharpQ
import all Erdos699.EightAPWeighted

/-!
# A weighted binomial tail bound for the odd seed −7
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP.Tight49
open Finset Polynomial Erdos699.Seven.Four
set_option Elab.async false
set_option maxHeartbeats 2400000

theorem weighted_form {a b D W t : ℚ} {n k : ℕ}
    (he : a+b = ((n+k : ℕ):ℚ)) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (ht : 0 ≤ t) (ht' : t < 48)
    (hc : ∀ i ≤ n, D * |Ring.choose a (n-i)| ≤ W * t^i) :
    D * |(F a b n).eval ((49-1)/4)| ≤ W*48^n*(1/(1-t/48))^(k+1) := by
  rw [eval_expand he (Nat.le_add_right n k)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hD).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Erdos699.Peaks.Eight.AP.Tight.bound_series k n (show 0 ≤ t/48 by positivity) (by linarith)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show n+k-(n-i)=k+i by omega, abs_mul, abs_mul,
    show (49:ℚ)-1=48 by norm_num,
    abs_of_nonneg (by positivity : (0:ℚ) ≤ 48^(n-i)),
    abs_of_nonneg (by positivity : (0:ℚ) ≤ ((k+i).choose i:ℚ)),
    ← mul_assoc, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hc i h) (by positivity)) (by positivity)).trans_eq ?_
  rw [pow_sub₀ _ (by norm_num) h, div_pow]
  ring

def pc (m l k : ℕ) : ℚ :=
  (((m:ℚ)+l)/l)^(m+l) * (48*l/(m:ℚ))^m * (48*l/(48*(l:ℚ)-m))^k

def qc (m l k v : ℕ) : ℚ :=
  (49:ℚ)^(m+l) * (48/49)^(k-1) * (48/46)^m / (k-1).choose v

theorem ph {m l k i j r B : ℕ}
    (hm : 0 < m) (hml : m ≤ l) (hl : l ≤ 8*m)
    (hA : (m+l)*r+B+1 = i+j) (hi : i ≤ m*r+1) (hj : j ≤ k*r) :
    |(F (half ((m+l)*r)) (half B) i).eval ((49-1)/4)| ≤
      2^20 * pc m l k ^ r := by
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  have hml' : (m:ℚ) ≤ l := by exact_mod_cast hml
  have hl' : (l:ℚ) ≤ 8*m := by exact_mod_cast hl
  have hl0 := hm'.trans_le hml'
  let t := (m:ℚ)/l
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 := (div_le_iff₀ hl0).mpr (by simpa)
  have hI : i ≤ (m+l)*r+1 := by rw [add_mul]; omega
  have hp := weighted_form (n:=i) (k:=j) (a:=half ((m+l)*r)) (b:=half B)
    (W:=(1+t)^((m+l)*r+1)*(1/t)^i) (t:=t) (D:=1)
    (by rw [half_sum,hA]) (by norm_num) (by positivity) ht.le (by linarith)
    (by
      intro a ha
      rw [one_mul]
      refine (choose_half_le ((Nat.sub_le i a).trans hI)).trans
        ((coeff_weight ((Nat.sub_le i a).trans hI) ht).trans_eq ?_)
      rw [pow_sub₀ _ (by positivity) ha, one_div, inv_pow, inv_pow]
      field_simp)
  rw [one_mul, mul_assoc _ ((1/t)^i), ← mul_pow] at hp
  have hb : 1 ≤ 1/t*48 := by rw [one_div,inv_mul_eq_div,le_div_iff₀ ht]; linarith
  have hc : 1 ≤ 1/(1-t/48) := (le_div_iff₀ (by linarith : 0 < 1-t/48)).mpr (by linarith)
  have hf : 1/(1-t/48) ≤ 2 := (div_le_iff₀ (by linarith : 0 < 1-t/48)).mpr (by linarith)
  have hd : 1/t*48 ≤ 640 := by
    rw [one_div,inv_mul_eq_div,div_le_iff₀ ht]
    unfold t
    rw [← mul_div_assoc,le_div_iff₀ hl0]
    linarith
  have ht1 : (1+t)*(1/t*48)*(1/(1-t/48)) ≤ 2^20 :=
    (mul_le_mul (mul_le_mul (by linarith : 1+t ≤ 2) hd (by positivity) (by norm_num))
       hf (by positivity) (by norm_num)).trans (by norm_num)
  refine hp.trans ?_
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hi)
    (by positivity)) (pow_le_pow_right₀ hc (Nat.succ_le_succ hj)) (by positivity)
    (by positivity)) ?_
  have hden : 0 < 48*(l:ℚ)-m := by linarith
  have hpc : pc m l k = (1+t)^(m+l) * (1/t*48)^m * (1/(1-t/48))^k := by
    unfold pc t
    rw [show 1+(m:ℚ)/l=(m+l)/l by field_simp; ring,
        show 1/((m:ℚ)/l)*48=48*l/m by field_simp,
        show 1/(1-((m:ℚ)/l)/48)=48*l/(48*l-m) by field_simp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht1 (show 0 ≤ pc m l k ^ r by rw [hpc]; positivity))
  rw [hpc, pow_succ, pow_succ, pow_succ, pow_mul _ (m+l), pow_mul _ m, pow_mul _ k,
    mul_pow _ _ r, mul_pow _ _ r]
  exact le_of_eq (by ring)

theorem qh {m l k v i j r B : ℕ} {y : ℚ}
    (hy : (49:ℚ) = y^2)
    (hA : (m+l)*r+B+1 = i+j) (hi : i ≤ m*r+1)
    (hj : j ≤ (m+l)*r) (hk : (k-1)*r ≤ j)
    (hv : 6*v ≤ k-1) (hb : B+1=v*r) :
    |y^(2*((m+l)*r-j)+1) * (F (half B) (half ((m+l)*r)) j).eval ((49-1)/4)| ≤
      2^20 * qc m l k v ^ r := by
  have h1 : 6*(B+1) ≤ j := by
    rw [hb,← mul_assoc]
    exact (Nat.mul_le_mul_right _ hv).trans hk
  have hq := weighted_form (n:=j) (k:=i) (a:=half B) (b:=half ((m+l)*r))
    (W:=1) (t:=2) (D:=(j.choose (B+1):ℚ))
    (by rw [add_comm,half_sum,hA,add_comm i]) (by positivity) (by norm_num)
    (by norm_num) (by norm_num) (by
      intro a ha
      rw [one_mul]
      exact choose_drop h1 ha)
  rw [one_mul,show (1:ℚ)/(1-2/48)=48/46 by norm_num] at hq
  have hd : ((k-1).choose v)^r ≤ j.choose (B+1) := by
    rw [hb]
    exact (choose_blocks ..).trans (Nat.choose_le_choose _ hk)
  have hf := (mul_le_mul_of_nonneg_right (show ((k-1).choose v:ℚ)^r ≤ j.choose (B+1)
    by exact_mod_cast hd) (abs_nonneg _)).trans hq
  have ht : |y|^(2*((m+l)*r-j)+1) * (48:ℚ)^j =
      |y| * (49:ℚ)^((m+l)*r) * (48/49)^j := by
    rw [pow_succ',pow_mul,sq_abs,← hy,div_pow,← mul_div_assoc,
      show (49:ℚ)^((m+l)*r)=49^((m+l)*r-j)*49^j by rw [← pow_add,Nat.sub_add_cancel hj]]
    field_simp
  have hu : |y| ≤ 10 := by rw [abs_le];constructor <;> nlinarith
  have hD : (0:ℚ) < (k-1).choose v := by exact_mod_cast Nat.choose_pos (by omega : v ≤ k-1)
  rw [abs_mul,abs_pow,qc,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [mul_assoc,mul_comm _ (((k-1).choose v:ℚ)^r)]
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_
  rw [← mul_assoc,ht]
  refine le_trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hu (by positivity))
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by positivity) (by positivity))
    (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hi)) (by positivity) (by positivity)) ?_
  have hunit : (10:ℚ)*(48/46)*(48/46) ≤ 2^20 := by norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hunit (by positivity))
  rw [pow_succ,pow_succ,pow_mul _ (m+l),pow_mul _ (k-1),pow_mul _ m,
    mul_pow _ _ r, mul_pow _ _ r]
  exact le_of_eq (by ring)

open Flip (forms nonzero chooseFast chooseFast_eq)
set_option Elab.async false
set_option maxHeartbeats 460000
set_option exponentiation.threshold 1000000000

def Check (s : OddSeed) (u : CostRow) (Y m l k v : ℕ) : Prop :=
  0 < m ∧ m ≤ l ∧ l ≤ 8*m ∧ 0 < v ∧ 6*v+1 ≤ k ∧ k = l+v ∧
  s.good ∧ 0 < s.t ∧ (Y:ℤ) = s.y^2 ∧ 1 < Y ∧ Y = 49 ∧
  u.a = s.a ∧ u.b = s.b ∧ u.c = 2 ∧
  u.x = s.e*(2*(m-v)) ∧ u.y = s.f*(m+k) ∧ u.z = s.g*(m+k) ∧
  v ≤ m ∧
  u.H * ((m+l)^(m+l) * (48*l)^m * (48*l)^k) ≤
    u.J * (l^(m+l) * m^m * (48*l-m)^k) ∧
  49^(m+l) * 48^(k-1) * 48^m ≤ u.J * (49^(k-1) * 46^m * chooseFast (k-1) v)

instance (s : OddSeed) (u : CostRow) (Y m l k v : ℕ) :
    Decidable (Check s u Y m l k v) := by unfold Check; infer_instance

theorem pair {s : OddSeed} {u : CostRow} {Y m l k v i j r : ℕ} {c d : ℤ}
    (hu : Check s u Y m l k v) (hr : 0 < r) (hi : m*r ≤ i)
    (hi' : i ≤ m*r+1) (he : i+j = (m+k)*r)
    (hn : (d:ℚ) * ((s.y:ℚ)^(2*((m+l)*r-j)+1) *
      (F (half (v*r-1)) (half ((m+l)*r)) j).eval (s.t:ℚ)) -
      c * (F (half ((m+l)*r)) (half (v*r-1)) i).eval (s.t:ℚ) ≠ 0) :
    ∃ p q : ℤ, d*q-c*p ≠ 0 ∧ (u.a:ℤ)^(u.x*r+1) ∣ q ∧
      (u.b:ℤ)^(u.y*r+1) ∣ p+q ∧ (u.c:ℤ)^(u.z*r+1) ∣ p-q ∧
      |(p:ℚ)| ≤ 2^20 * pc m l k ^r ∧ |(q:ℚ)| ≤ 2^20 * qc m l k v ^r := by
  obtain ⟨hm,hml,hl,hv,hkv,hk,hs,_,hy,_,hB,h2,h3,h7,hx,hy',hz,hvm,_,_⟩ := hu
  have hvr := Nat.mul_pos hv hr
  have h1 := Nat.mul_le_mul_right r hvm
  have hk' : k*r = l*r+v*r := by rw [hk,add_mul]
  have he' := he
  rw [add_mul] at he'
  have hj : j ≤ (m+l)*r := by rw [add_mul]; omega
  have hA : (m+l)*r+(v*r-1)+1=i+j := by rw [add_mul]; omega
  obtain ⟨p,q,hp,hq,ha',hb',hc'⟩ := forms hs hj hA
  have hyy : (49:ℚ) = (s.y:ℚ)^2 := by rw [hB] at hy; exact_mod_cast hy
  have ht : (s.t:ℚ) = ((49:ℚ)-1)/4 := by
    have ht' : (s.y:ℚ)^2 = 1+4*(s.t:ℚ) := by exact_mod_cast hs.1
    linarith
  rw [h2,h3,h7,hx,hy',hz,mul_assoc s.f,mul_assoc s.g,← he]
  norm_num only [Nat.cast_ofNat]
  refine ⟨p,q,?_,(pow_dvd_pow _ ?_).trans ha',hb',hc',?_,?_⟩
  · intro h
    apply hn
    rw [← hp,← hq]
    exact_mod_cast h
  · rw [mul_assoc,mul_assoc,Nat.sub_mul]
    have hle : m*r-v*r ≤ (m+l)*r-j := by rw [add_mul];omega
    gcongr
  · rw [hp,ht]
    have hph := ph (k:=k) (r:=r) (i:=i) (j:=j) (B:=v*r-1) hm hml hl hA hi' (by omega)
    exact hph
  · rw [hq,ht]
    exact qh (m:=m) (l:=l) (k:=k) (v:=v) (i:=i) (j:=j) (r:=r) (B:=v*r-1) hyy hA hi' hj (by rw [Nat.sub_mul,one_mul];omega)
      (by omega) (by omega)

theorem approx {s : OddSeed} {u : CostRow} {Y m l k v : ℕ}
    (h : Check s u Y m l k v) : approximants u (pc m l k) (qc m l k v) := by
  intro r hr c d hd
  have h0 := h
  obtain ⟨_,_,_,hv,_,hk,hs,ht,_,_,_,_,_,_,_,_,_,hvm,_,_⟩ := h0
  have hvr := Nat.mul_pos hv hr
  have h1 := Nat.mul_le_mul_right r hvm
  have hk' : k*r = l*r+v*r := by rw [hk,add_mul]
  have ht' : (0:ℚ) < s.t := by exact_mod_cast ht
  have hy : (s.y:ℚ)^2 = 1+4*(s.t:ℚ) := by exact_mod_cast hs.1
  have hz := nonzero (A:=(m+l)*r) (B:=v*r-1) (m:=m*r) (k:=k*r-1) (c:=c) ht' hy
    (by rw [add_mul];omega) (by rw [add_mul];omega) hd
  rcases hz with hz|hz
  · exact pair h hr le_rfl (by omega) (by rw [add_mul];omega) hz
  · exact pair h hr (by omega) le_rfl (by rw [add_mul];omega) hz

theorem ready {s : OddSeed} {u : CostRow} {Y m l k v : ℕ}
    (hj : 0 < u.J) (hu : Check s u Y m l k v) : u.ready := by
  have ha := approx hu
  obtain ⟨hm,hml,_,_,hkv,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,hq⟩ := hu
  have h1 : (0:ℚ) < m := by exact_mod_cast hm
  have h2 : (0:ℚ) < l := by exact_mod_cast hm.trans_le hml
  have h3 : (0:ℚ) < (k-1).choose v := by exact_mod_cast Nat.choose_pos (by omega : v ≤ k-1)
  have h4 : 0 < 48*(l:ℚ)-m := by have h' : (m:ℚ) ≤ l := by exact_mod_cast hml
                                 linarith
  refine ready_of_approximants hj (by unfold pc; positivity)
    (by unfold qc; positivity) ?_ ?_ ha
  · have hp' : (u.H:ℚ) * (((m:ℚ)+l)^(m+l) * (48*(l:ℚ))^m * (48*(l:ℚ))^k) ≤
        (u.J:ℚ) * ((l:ℚ)^(m+l) * (m:ℚ)^m * (48*(l:ℚ)-m)^k) := by
      rw [show (48:ℚ)*l-m=↑(48*l-m:ℕ) by rw [Nat.cast_sub (by omega)]; norm_num]
      exact_mod_cast hp
    rw [pc,div_pow,div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    exact hp'
  · rw [chooseFast_eq] at hq
    have hq' : (49:ℚ)^(m+l) * 48^(k-1) * 48^m ≤
        (u.J:ℚ) * (49^(k-1) * 46^m * ((k-1).choose v:ℚ)) := by exact_mod_cast hq
    rw [qc,div_pow,div_pow]
    field_simp
    convert hq' using 1
    ring

end Erdos699.Peaks.Eight.AP.Tight49
