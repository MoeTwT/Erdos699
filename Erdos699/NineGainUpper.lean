module

public import Erdos699.NineTripleLower
import all Erdos699.SevenJointPade

/-!
# Three-modulus estimate with a common coefficient factor

The same divisor applies to the three residual forms. Both rational estimates
may therefore include its base as an extra factor in their denominators.
-/

@[expose] public section
namespace Erdos699.Pade.Triple

set_option maxHeartbeats 2800000

theorem upper_common {A B D P Q W Y Z x y z r T M N E G n s L : ℕ} {X : ℤ}
    (ha : A = B+D) (hb : 0 < B) (hd : 0 < D) (ht : 0 < T)
    (hM : T*A < M) (hN : T*A < N)
    (hR : D^(y+z)*M^(x+y+z) ≤ ((M-T*A)^y*(M-T*B)^z)*(T^x*E))
    (hT : B^(x+y)*N^(z+x+y) ≤ ((N-T*D)^x*(N-T*A)^y)*(T^z*G))
    (hpa : P ∣ A^((x+z)*r+1)) (hqb : Q ∣ B^((x+y)*r+1))
    (hwd : W ∣ D^((y+z)*r+1))
    (hpx : (P : ℤ) ∣ X) (hqy : Q ∣ Y) (hwz : W ∣ Z) (hcop : Nat.Coprime (P*Q) W)
    (hy : 0 < Y) (hY : Y ≤ 8*n) (hZ : Z ≤ 8*n) (hev : Even y)
    (hs : s ≤ 1) (hsgn : (-1 : ℤ)^s * ((Y : ℤ) - X) = Z)
    (hcom : Common (x*r) (y*r+s) (z*r) (L^r) A B D) :
    P*Q*W*L^r ≤ 8*n*(D^2*M^3*E^r + B^2*N^3*G^r) := by
  have hev' : Even (y*r) := by
    obtain ⟨u,hu⟩ := hev
    exact ⟨u*r, by rw [hu, add_mul]⟩
  rw [add_mul] at hpa hqb hwd
  have hqb' : Q ∣ B^(x*r+(y*r+s)+1) := hqb.trans (pow_dvd_pow B (by omega))
  have hwd' : W ∣ D^(y*r+s+z*r+1) := hwd.trans (pow_dvd_pow D (by omega))
  have he := lower_signed hcom
    ha hb hd hpa hqb' hwd' hpx hqy hwz hcop hy hY hZ (by
      rw [pow_add, hev'.neg_one_pow, one_mul]; exact hsgn)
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
  have hm := Ten.rational_form (e := s) (f := 0) (r := r) hb' ha' ht'
    (by exact_mod_cast hB) (by exact_mod_cast hM) hd' (by omega) hE'
  have hg := Ten.rational_form (e := 0) (f := s) (r := r) ha' hd' ht'
    (by exact_mod_cast hN) (by exact_mod_cast hD) hb' (by omega) hG'
  simp only [Nat.add_zero, show y*r+z*r+s = y*r+s+z*r by omega] at hm
  simp only [Nat.add_zero, show x*r+y*r+s = x*r+(y*r+s) by omega] at hg
  have hu := he.trans (add_le_add (mul_le_mul_of_nonneg_right hm (by positivity))
    (mul_le_mul_of_nonneg_left hg (by positivity)))
  rw [mul_add, mul_comm (8*n) (D^2*M^3*E^r)]
  exact_mod_cast hu

/-- Cancel the common scale before applying the joint power estimate. -/
theorem upper_gain {A B D P Q W Y Z x y z r T M N E G n s L : ℕ} {X : ℤ}
    (ha : A = B+D) (hb : 0 < B) (hd : 0 < D) (ht : 0 < T)
    (hM : T*A < M) (hN : T*A < N)
    (hR : D^(y+z)*M^(x+y+z) ≤ ((M-T*A)^y*(M-T*B)^z)*(T^x*(E*L)))
    (hT : B^(x+y)*N^(z+x+y) ≤ ((N-T*D)^x*(N-T*A)^y)*(T^z*(G*L)))
    (hpa : P ∣ A^((x+z)*r+1)) (hqb : Q ∣ B^((x+y)*r+1))
    (hwd : W ∣ D^((y+z)*r+1))
    (hpx : (P : ℤ) ∣ X) (hqy : Q ∣ Y) (hwz : W ∣ Z) (hcop : Nat.Coprime (P*Q) W)
    (hy : 0 < Y) (hY : Y ≤ 8*n) (hZ : Z ≤ 8*n) (hev : Even y)
    (hs : s ≤ 1) (hsgn : (-1 : ℤ)^s * ((Y : ℤ) - X) = Z)
    (hL : 0 < L) (hcom : Common (x*r) (y*r+s) (z*r) (L^r) A B D) :
    P*Q*W ≤ 8*n*(D^2*M^3*E^r + B^2*N^3*G^r) := by
  have hu := upper_common (E:=E*L) (G:=G*L) (n:=n) (r:=r) (L:=L)
    ha hb hd ht hM hN hR hT hpa hqb hwd hpx hqy hwz hcop hy hY hZ hev hs hsgn hcom
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hL r)
  refine hu.trans_eq ?_
  rw [mul_pow E L, mul_pow G L]
  ring

end Erdos699.Pade.Triple
