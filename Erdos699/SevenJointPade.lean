module

public import Erdos699.SevenPowBits
public import Erdos699.SevenTightPair
import all Erdos699.TenBound
import all Erdos699.SevenDynamicAP

/-!
# Joint Padé inequalities for the seventh column

Keep the combined size of the moduli through the comparison of the forms.
Each prime contributes the smaller of its available peak and its full
power in the seed. This gives a sum of truncated levels, with no need
to allocate the gain between the primes in advance.
-/

@[expose] public section
namespace Erdos699.Pade.Ten

open Finset

private theorem homogeneity (m b c : ℕ) (X Y r : ℤ) :
    R (m+1) b c (r*X) (r*Y) = r^m * R (m+1) b c X Y := by
  simp only [R, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  have he : z.1 + z.2 = m := mem_antidiagonal.mp hz
  rw [mul_pow, mul_pow, ← he, pow_add]
  ring

private theorem rational_form {m b c e f r : ℕ} {X Y M W T U : ℤ}
    (hx : 0 < X) (hy : 0 < Y) (hu : 0 < U) (hxm : U*X < M) (hym : U*Y < M)
    (hw : 0 < W) (hs : e+f ≤ 1)
    (h : W^(b+c)*M^(m+b+c) ≤ ((M-U*Y)^b*(M-U*X)^c)*(U^m*T)) :
    W^(b*r+c*r+e+f+1) * R (m*r+1) (b*r+e+1) (c*r+f+1) X Y ≤
      (W^2*M^3)*T^r := by
  have h' := form_bound (r := r) (mul_pos hu hx) (mul_pos hu hy) hxm hym hw hs h
  rw [homogeneity, mul_pow (U^m), ← pow_mul U] at h'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < U^(m*r))
  rwa [mul_left_comm (U^(m*r)), mul_left_comm (U^(m*r)) (W^2*M^3)]

/-- A common scale for the two rational evaluation points. -/
def scaledSeed (A B D P Q U V x y z T M N E G H t L : ℕ) : Prop :=
  let S := U*V*L
  A = B+D ∧ 0 < B ∧ 0 < D ∧ P ∣ A ∧ Q ∣ B ∧
  0 < T ∧ T*A < M ∧ T*A < N ∧ 0 < E ∧ 1 < H ∧
  D^(y+z)*M^(x+y+z) ≤ ((M-T*A)^y*(M-T*B)^z)*(T^x*E) ∧
  B^(x+y)*N^(z+x+y) ≤ ((N-T*D)^x*(N-T*A)^y)*(T^z*G) ∧
  E*H ≤ S ∧ G ≤ S ∧
  2*(33*(B^2*N^3))*G^t ≤ (P*Q)*S^t

/-- Separation at any index r satisfying the height and common-divisor bounds. -/
theorem not_both_product {A B D P Q U V x y z T M N E G H t L K r X Y R S : ℕ}
    (h : scaledSeed A B D P Q U V x y z T M N E G H t L)
    (hcom : ∀ k s : ℕ, t ≤ k → s ≤ 1 →
      Slot.common (x*k) (y*k+s) (z*k) (L^k) (A : ℤ) B D)
    (hK : 2*(D^2*M^3) ≤ P*Q*K) (hrt : t ≤ r)
    (hn' : Y*K < H^r) (hy : 0 < Y) (hxy : X ≤ Y + 33) (hyx : Y ≤ X + 33)
    (hprod : (P * U^r) * (Q * V^r) ≤ R * S)
    (hpa' : R ∣ A^((x+z)*(r)+1))
    (hSB : S ∣ B^((x+y)*(r)+1))
    (hpx : R ∣ X) (hqy : S ∣ Y) : False := by
  obtain ⟨ha,hb,hd,hpa,hqb,ht,hM,hN,he0,_,hR,hT,hE,hG,hf⟩ := h
  have hpar : (-1 : ℤ)^(y*r) = 1 ∨ (-1 : ℤ)^(y*r) = -1 := by
    have hsq : ((-1 : ℤ)^(y*r))^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    exact sq_eq_one_iff.mp hsq
  have hs : ∃ s : ℕ, s ≤ 1 ∧ 0 ≤ (-1 : ℤ)^(y*r+s) * ((Y : ℤ) - X) ∧
      (-1 : ℤ)^(y*r+s) * ((Y : ℤ) - X) ≤ 33 := by
    rcases hpar with he | he <;> rcases Nat.le_total X Y with h | h
    · exact ⟨0, by decide, by rw [Nat.add_zero, he, one_mul]; omega,
        by rw [Nat.add_zero, he, one_mul]; omega⟩
    · refine ⟨1, le_rfl, ?_⟩
      rw [pow_succ, he]; simp only [one_mul, neg_one_mul]; omega
    · refine ⟨1, le_rfl, ?_⟩
      rw [pow_succ, he]; simp only [neg_mul_neg, one_mul]; omega
    · exact ⟨0, by decide, by rw [Nat.add_zero, he, neg_one_mul]; omega,
        by rw [Nat.add_zero, he, neg_one_mul]; omega⟩
  obtain ⟨s,hs,hsgn⟩ := hs
  have hp := Nat.pos_of_dvd_of_pos hpa (by omega : 0 < A)
  have hq := Nat.pos_of_dvd_of_pos hqb hb
  have hRA : R ∣ A^(x*r+z*r+1) := by rw [← add_mul]; exact hpa'
  have hqb' : S ∣ B^(x*r+(y*r+s)+1) := by
    have he : (x+y)*r+1 ≤ x*r+(y*r+s)+1 := by rw [add_mul]; omega
    exact hSB.trans (pow_dvd_pow B he)
  have he := lower (hcom r s hrt hs) ha hb hd hRA hqb' hpx hqy hy hsgn
  have hb' : 0 < (B : ℤ) := by omega
  have hd' : 0 < (D : ℤ) := by omega
  have ha' : 0 < (A : ℤ) := by omega
  have hB := (Nat.mul_le_mul_left T (show B ≤ A by omega)).trans_lt hM
  have hD := (Nat.mul_le_mul_left T (show D ≤ A by omega)).trans_lt hN
  have ht' : 0 < (T : ℤ) := by omega
  have hE' : (D : ℤ)^(y+z)*(M : ℤ)^(x+y+z) ≤
      (((M : ℤ)-T*A)^y*((M : ℤ)-T*B)^z)*((T : ℤ)^x*E) := by
    have hcast := Int.ofNat_le.mpr hR
    push_cast [Nat.cast_sub hM.le, Nat.cast_sub hB.le] at hcast
    exact hcast
  have hG' : (B : ℤ)^(x+y)*(N : ℤ)^(z+x+y) ≤
      (((N : ℤ)-T*D)^x*((N : ℤ)-T*A)^y)*((T : ℤ)^z*G) := by
    have hcast := Int.ofNat_le.mpr hT
    push_cast [Nat.cast_sub hD.le, Nat.cast_sub hN.le] at hcast
    exact hcast
  have hmain := rational_form (e := s) (f := 0) (r := r) hb' ha' ht'
    (by exact_mod_cast hB) (by exact_mod_cast hM) hd' (by omega) hE'
  have herr := rational_form (e := 0) (f := s) (r := r) ha' hd' ht'
    (by exact_mod_cast hN) (by exact_mod_cast hD) hb' (by omega) hG'
  simp only [Nat.add_zero, show y*r+z*r+s = y*r+s+z*r by omega] at hmain
  simp only [Nat.add_zero, show x*r+y*r+s = x*r+(y*r+s) by omega] at herr
  have hsize : (P*U^r)*(Q*V^r)*L^r ≤
      (D^2*M^3)*E^r*Y + (33*(B^2*N^3))*G^r := by
    have hu := he.trans (add_le_add (mul_le_mul_of_nonneg_right hmain (by positivity))
      (mul_le_mul_of_nonneg_left herr (by decide : (0 : ℤ) ≤ 33)))
    rw [← mul_assoc (33 : ℤ)] at hu
    have hu' : R*S*L^r ≤ (D^2*M^3)*E^r*Y + (33*(B^2*N^3))*G^r := by exact_mod_cast hu
    exact (Nat.mul_le_mul_right _ (hprod)).trans hu'
  have hl : (P*Q)*(U*V*L)^r = (P*U^r)*(Q*V^r)*L^r := by
    rw [mul_pow, mul_pow]
    ac_rfl
  exact (not_lt_of_ge (hl.trans_le hsize))
    (cost_at (Nat.mul_pos hp hq) he0 hK hf hE hG hrt hn')

end Erdos699.Pade.Ten

namespace Erdos699.Seven.JointPade
open Peaks Peaks.Slots

def level (d n p : ℕ) : ℕ := Nat.clog n (top n 7 p ^ d)

theorem level_max {n : ℕ} (hn : 7 ≤ n) (d p : ℕ) : level d n p ≤ d := by
  obtain ⟨i,hi,hd⟩ := locate (by decide : 1 ≤ 7) n p
  exact Nat.clog_le_of_le_pow
    (Nat.pow_le_pow_left ((Nat.le_of_dvd (by omega : 0 < n-i) hd).trans (Nat.sub_le _ _)) _)

structure Cost where
  p : ℕ
  u : ℕ
  cap : ℕ

def Cost.base (c : Cost) := c.p^c.u

def Cost.ok (c : Cost) (H e dg : ℕ) : Prop :=
  0 < c.p ∧ Bits.test H c.cap (c.base^e) dg

instance (c : Cost) (H e dg : ℕ) : Decidable (c.ok H e dg) := by
  unfold Cost.ok
  infer_instance

def Cost.value (c : Cost) (d n w : ℕ) :=
  min (w * (level d n c.p - 1)) c.cap

/-- A modulus retained on one side of the comparison. -/
def Supply (H K k dg v cap R : ℕ) : Prop :=
  (H^k)^v ≤ R^dg * K^cap

theorem Supply.mul {H K k dg v v' c c' R S : ℕ}
    (hu : Supply H K k dg v c R) (hv : Supply H K k dg v' c' S) :
    Supply H K k dg (v+v') (c+c') (R*S) := by
  unfold Supply at *
  rw [pow_add, mul_pow, pow_add, mul_mul_mul_comm]
  exact Nat.mul_le_mul hu hv

private theorem Cost.contributes {n H K e d g w k : ℕ} {c : Cost}
    (hn : 0 < n) (hH : 0 < H) (hK : 0 < K) (hk : H^k ≤ K*n^g) (hc : c.ok H e (d*g)) :
    ∃ R : ℕ, Supply H K k (d*g) (c.value d n w) c.cap R ∧
      R ∣ c.base^(e*(k+1)+1) ∧ R ∣ top n 7 c.p ^ w := by
  obtain ⟨hp,hf⟩ := hc
  have hfull := Bits.le_of_test hf
  let m := e*(k+1)+1
  have h₁ : Supply H K k (d*g) (c.value d n w) c.cap (c.base^m) := by
    unfold Supply
    calc
      _ ≤ (H^k)^c.cap := Nat.pow_le_pow_right (pow_pos hH _) (min_le_right _ _)
      _ = (H^c.cap)^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ ((c.base^e)^(d*g))^k := Nat.pow_le_pow_left hfull _
      _ = (c.base^(e*k))^(d*g) := by rw [pow_mul c.base, ← pow_mul, Nat.mul_comm _ k, pow_mul]
      _ ≤ (c.base^m)^(d*g) := by
        apply Nat.pow_le_pow_left
        apply Nat.pow_le_pow_right (show 0 < c.base from pow_pos hp _)
        unfold m
        rw [Nat.mul_succ]
        omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hK _)
  have h₂ : Supply H K k (d*g) (c.value d n w) c.cap (top n 7 c.p^w) := by
    have ht : 0 < top n 7 c.p ^ d := pow_pos (pow_pos hp _) _
    have hl : n^(level d n c.p - 1) ≤ top n 7 c.p ^ d := by
      by_cases h : 0 < level d n c.p
      · exact (Nat.pow_lt_of_lt_clog (show level d n c.p - 1 < level d n c.p by omega)).le
      · rw [show level d n c.p = 0 by omega, Nat.zero_sub, pow_zero]
        exact ht
    unfold Supply
    calc
      _ ≤ (K*n^g)^(c.value d n w) := Nat.pow_le_pow_left hk _
      _ = (n^g)^(c.value d n w) * K^(c.value d n w) := by rw [mul_pow, Nat.mul_comm]
      _ ≤ (top n 7 c.p^w)^(d*g) * K^c.cap := by
        refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hK (min_le_right _ _))
        apply (Nat.pow_le_pow_right (pow_pos hn g) (show c.value d n w ≤ w*(level d n c.p-1)
          from min_le_left _ _)).trans
        rw [← pow_mul, show g*(w*(level d n c.p-1)) = (level d n c.p-1)*(w*g) by ring,
            pow_mul]
        apply (Nat.pow_le_pow_left hl _).trans
        rw [← pow_mul, ← pow_mul, show d*(w*g) = w*(d*g) by ring]
  change ∃ R : ℕ, Supply H K k (d*g) (c.value d n w) c.cap R ∧
    R ∣ c.base^m ∧ R ∣ top n 7 c.p ^ w
  rw [Cost.base, ← pow_mul, top, ← pow_mul]
  rw [Cost.base, ← pow_mul] at h₁
  rw [top, ← pow_mul] at h₂
  rcases le_total (c.u*m) (depth n 7 c.p*w) with h | h
  · exact ⟨_,h₁,dvd_refl _,pow_dvd_pow _ h⟩
  · exact ⟨_,h₂,pow_dvd_pow _ h,dvd_refl _⟩


/-- Parameters for both two-prime and arithmetic progression sources.
The height assumption is `2^h ≤ n`, and the denominator for levels is `d`. -/
structure Seed where
  A : ℕ
  B : ℕ
  D : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  T : ℕ
  M : ℕ
  N : ℕ
  E : ℕ
  G : ℕ
  H : ℕ
  K : ℕ
  t : ℕ
  L : ℕ
  J : ℕ
  s : ℕ
  C : ℕ

def Seed.common (r : Seed) : Prop :=
  ∀ k e : ℕ, r.t ≤ k → e ≤ 1 →
    Pade.Slot.common (r.x*k) (r.y*k+e) (r.z*k) (r.L^k) r.A r.B r.D

def Seed.numeric (r : Seed) (d g h P Q caps : ℕ) : Prop :=
  r.A = r.B+r.D ∧ 0 < r.B ∧ 0 < r.D ∧ P ∣ r.A ∧ Q ∣ r.B ∧
  0 < r.T ∧ r.T*r.A < r.M ∧ r.T*r.A < r.N ∧ 0 < r.E ∧ 1 < r.H ∧
  r.D^(r.y+r.z)*r.M^(r.x+r.y+r.z) ≤
    ((r.M-r.T*r.A)^r.y*(r.M-r.T*r.B)^r.z)*(r.T^r.x*r.E) ∧
  r.B^(r.x+r.y)*r.N^(r.z+r.x+r.y) ≤
    ((r.N-r.T*r.D)^r.x*(r.N-r.T*r.A)^r.y)*(r.T^r.z*r.G) ∧
  r.E*r.H ≤ r.J*r.L ∧ r.G ≤ r.J*r.L ∧
  Bits.product (2*(33*(r.B^2*r.N^3))) 1 r.G r.t (P*Q) 1 (r.J*r.L) r.t ∧
  0 < d*g ∧ 0 < r.K ∧ 2*(r.D^2*r.M^3) ≤ P*Q*r.K ∧
  Bits.test r.H r.t 2 (h*g) ∧
  Bits.product r.J (d*g) 2 r.s r.H r.C 1 0 ∧
  Bits.product (P*Q*r.J) (d*g) r.K caps 2 (r.s*r.t) 1 0

instance (r : Seed) (d g h P Q caps : ℕ) : Decidable (r.numeric d g h P Q caps) := by
  unfold Seed.numeric
  infer_instance

def Seed.idx (r : Seed) (n g : ℕ) := Nat.log r.H (r.K*n^g)

private theorem Seed.produce {r : Seed} {d g h P Q caps n e w : ℕ} {c : Cost}
    (hn : 0 < n) (hr : r.numeric d g h P Q caps)
    (hc : c.ok r.H e (d*g)) :
    ∃ R : ℕ, Supply r.H r.K (r.idx n g) (d*g) (c.value d n w) c.cap R ∧
      R ∣ c.base^(e*(r.idx n g+1)+1) ∧ R ∣ top n 7 c.p ^ w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hh,_,_,_,_,_,_,hk,_⟩ := hr
  exact Cost.contributes hn (by omega) hk
    (Nat.pow_log_le_self r.H (Nat.mul_pos hk (pow_pos hn g)).ne') hc

private theorem Seed.separate {r : Seed} {d g h P Q caps n X Y R S v : ℕ}
    (hn : 2^h ≤ n) (hr : r.numeric d g h P Q caps) (hc : r.common)
    (hy : 0 < Y) (hyn : Y ≤ n^g) (hxy : X ≤ Y+33) (hyx : Y ≤ X+33)
    (hval : Supply r.H r.K (r.idx n g) (d*g) v caps (R*S))
    (hpa : R ∣ P^((r.x+r.z)*(r.idx n g+1)+1))
    (hqb : S ∣ Q^((r.x+r.y)*(r.idx n g+1)+1))
    (hX : R ∣ X) (hY : S ∣ Y) : v < r.C := by
  obtain ⟨ha,hb,hd,hp,hq,ht,hM,hN,he,hh,hE,hG,hJ,hL,hF,hdg,hK,hpre,hht,hj,hs⟩ := hr
  have hseed : Pade.Ten.scaledSeed r.A r.B r.D P Q r.J 1
      r.x r.y r.z r.T r.M r.N r.E r.G r.H r.t r.L := by
    unfold Pade.Ten.scaledSeed
    simp only [mul_one]
    refine ⟨ha,hb,hd,hp,hq,ht,hM,hN,he,hh,hE,hG,hJ,hL,?_⟩
    simpa only [pow_one] using Bits.le_of_product hF
  let k := r.idx n g
  have ht' : r.t ≤ k := by
    apply Nat.le_log_of_pow_le hh
    apply (Bits.le_of_test hht).trans
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hn _).trans (Nat.le_mul_of_pos_left _ hK)
  have hy' : Y*r.K < r.H^(k+1) := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ hyn).trans_lt (Nat.lt_pow_succ_log_self hh _)
  by_contra! hlarge
  have hj' : r.J^(d*g) * 2^r.s ≤ r.H^r.C := by
    simpa only [pow_zero, mul_one] using Bits.le_of_product hj
  have hs' : (P*Q*r.J)^(d*g) * r.K^caps ≤ (2^r.s)^r.t := by
    simpa only [pow_zero, mul_one, pow_mul] using Bits.le_of_product hs
  have hprod : P*r.J^(k+1)*(Q*1^(k+1)) ≤ R*S := by
    apply (Nat.pow_le_pow_iff_left hdg.ne').mp
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hK caps)
    calc
      _ = (r.J^(d*g))^k * ((P*Q*r.J)^(d*g)*r.K^caps) := by
        rw [one_pow, mul_one, pow_succ r.J k,
          show P*(r.J^k*r.J)*Q = r.J^k*(P*Q*r.J) by ac_rfl,
          mul_pow, ← pow_mul r.J, Nat.mul_comm k, pow_mul r.J, mul_assoc]
      _ ≤ (r.J^(d*g))^k * (2^r.s)^k :=
        Nat.mul_le_mul_left _ (hs'.trans (Nat.pow_le_pow_right (by positivity) ht'))
      _ = (r.J^(d*g) * 2^r.s)^k := (mul_pow _ _ _).symm
      _ ≤ (r.H^r.C)^k := Nat.pow_le_pow_left hj' _
      _ = (r.H^k)^r.C := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ (r.H^k)^v := Nat.pow_le_pow_right (pow_pos (by omega : 0 < r.H) _) hlarge
      _ ≤ _ := hval
  exact Pade.Ten.not_both_product hseed hc hpre (ht'.trans (Nat.le_succ _))
    hy' hy hxy hyx hprod (hpa.trans (pow_dvd_pow_of_dvd hp _))
      (hqb.trans (pow_dvd_pow_of_dvd hq _)) hX hY

structure Pair where
  seed : Seed
  left : Cost
  right : Cost

def Pair.numeric (r : Pair) (d h : ℕ) : Prop :=
  r.seed.numeric d 1 h r.left.base r.right.base (r.left.cap+r.right.cap) ∧
  r.left.ok r.seed.H (r.seed.x+r.seed.z) (d*1) ∧
  r.right.ok r.seed.H (r.seed.x+r.seed.y) (d*1)

instance (r : Pair) (d h : ℕ) : Decidable (r.numeric d h) := by
  unfold Pair.numeric
  infer_instance

theorem Pair.sound {n d h : ℕ} (r : Pair) (hn : 2^h ≤ n) (hn7 : 7 ≤ n)
    (hr : r.numeric d h) (hc : r.seed.common) :
    r.left.value d n 1 + r.right.value d n 1 < r.seed.C := by
  obtain ⟨hs,hl,hr⟩ := hr
  obtain ⟨R,hR,hRA,hRX⟩ := Seed.produce (w := 1) (by omega : 0 < n) hs hl
  obtain ⟨S,hS,hSB,hSY⟩ := Seed.produce (w := 1) (by omega : 0 < n) hs hr
  rw [pow_one] at hRX hSY
  obtain ⟨i,hi,hX⟩ := locate (by decide : 1 ≤ 7) n r.left.p
  obtain ⟨j,hj,hY⟩ := locate (by decide : 1 ≤ 7) n r.right.p
  exact Seed.separate hn hs hc (by omega : 0 < n-j)
    (by rw [pow_one]; omega) (by omega : n-i ≤ n-j+33) (by omega)
    (hR.mul hS) hRA hSB (hRX.trans hX) (hSY.trans hY)

structure AP where
  seed : Seed
  mid : Cost
  left : Cost
  right : Cost

def AP.numeric (r : AP) (d h : ℕ) : Prop :=
  r.seed.numeric d 2 h r.mid.base (r.left.base*r.right.base)
    (r.mid.cap+(r.left.cap+r.right.cap)) ∧
  r.mid.ok r.seed.H (r.seed.x+r.seed.z) (d*2) ∧
  r.left.ok r.seed.H (r.seed.x+r.seed.y) (d*2) ∧
  r.right.ok r.seed.H (r.seed.x+r.seed.y) (d*2)

instance (r : AP) (d h : ℕ) : Decidable (r.numeric d h) := by
  unfold AP.numeric
  infer_instance

theorem AP.sound {n d h X Y : ℕ} (r : AP) (hn : 2^h ≤ n)
    (hy : 0 < Y) (hyn : Y ≤ n^2) (hxy : X ≤ Y+33) (hyx : Y ≤ X+33)
    (hm : top n 7 r.mid.p ^ 2 ∣ X)
    (he : top n 7 r.left.p * top n 7 r.right.p ∣ Y)
    (hr : r.numeric d h) (hc : r.seed.common) :
    r.mid.value d n 2 + (r.left.value d n 1 + r.right.value d n 1) < r.seed.C := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨hs,hm',hl,hr⟩ := hr
  obtain ⟨R,hR,hRA,hRX⟩ := Seed.produce (w := 2) hn0 hs hm'
  obtain ⟨S,hS,hSB,hSY⟩ := Seed.produce (w := 1) hn0 hs hl
  obtain ⟨U,hU,hUB,hUY⟩ := Seed.produce (w := 1) hn0 hs hr
  rw [pow_one] at hSY hUY
  exact Seed.separate hn hs hc hy hyn hxy hyx (hR.mul (hS.mul hU)) hRA
    (by rw [mul_pow]; exact mul_dvd_mul hSB hUB)
    (hRX.trans hm) ((mul_dvd_mul hSY hUY).trans he)

end Erdos699.Seven.JointPade
