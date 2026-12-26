module

public import Erdos699.SevenJointPade
public import Erdos699.SevenSharpAnalytic

/-!
# Three prime-power contributions from one Padé identity

For A = B + D, the usual two contributions divide the expression
formed with X and Y. Its second representation uses Y and the signed
difference Y − X. The latter supplies a third, coprime contribution.
The common coefficient divisor is retained in both representations.
-/

@[expose] public section
namespace Erdos699.Pade.Triple
open Asym Erdos699.Seven.Analytic

set_option maxHeartbeats 2800000

/-- The same rational factor divides all three residual forms. -/
def Common (x y z M : ℕ) (A B D : ℤ) : Prop :=
  ∃ c d : ℕ, 0 < c ∧ c*M ≤ d ∧
    (d : ℤ) ∣ c * R (y+1) (x+1) (z+1) B (-D) ∧
    (d : ℤ) ∣ c * R (z+1) (x+1) (y+1) A D ∧
    (d : ℤ) ∣ c * R (x+1) (y+1) (z+1) B A

theorem Common.toSlot {x y z M : ℕ} {A B D : ℤ} (h : Common x y z M A B D) :
    Slot.common x y z M A B D := by
  obtain ⟨c,d,hc,hm,hf,hg,_⟩ := h
  exact ⟨c,d,hc,hm,hf,hg⟩

theorem common_one (x y z : ℕ) (A B D : ℤ) : Common x y z 1 A B D :=
  ⟨1,1,by decide,by decide,by simp,by simp,by simp⟩

private theorem swap_R (a b c : ℕ) (U V : ℤ) :
    R (a+1) b c U V = R (a+1) c b V U := by
  rw [R, R]
  conv_lhs => rw [← Finset.Nat.sum_antidiagonal_swap]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  simp only [Prod.swap]
  ring

/-- Interchanging x and z preserves both the pack and the multiplier y+1.
It turns the second form in the original divisibility lemma into the third. -/
theorem common_of_pack {x y z M s : ℕ} (hs : s ≤ 1)
    (hw : (y+1)*M ≤ pack (x+y+z) (doubleCarry x y z)) (A B D : ℤ) :
    Common x (y+s) z M A B D := by
  refine ⟨y+1,_,Nat.succ_pos _,hw,
    form_dvd hs (.inl ⟨rfl,rfl⟩) B (-D), form_dvd hs (.inr ⟨rfl,rfl⟩) A D,?_⟩
  have hd : doubleCarry z y x = doubleCarry x y z := by
    funext q
    unfold doubleCarry
    rw [show z / q + y / q + x / q = x / q + y / q + z / q by omega,
      show z + y + x = x + y + z by omega]
  have ht := form_dvd (x := z) (y := y) (z := x) (k := x) (m := y+s)
    hs (.inr ⟨rfl,rfl⟩) A B
  rw [hd, show z+y+x = x+y+z by omega, swap_R] at ht
  exact ht

/-- This is the same numerical hypothesis used by Sharp.common_of_sweep. -/
theorem common_of_sweep {P B : List Rated} {C : List Tail} {x y z d L t h r s : ℕ}
    {rate : ℚ} (cut : Sharp.Cut rate) (hb : Sharp.budget P B C (x+y+z) d L t h rate)
    (hr : t ≤ r) (hs : s ≤ 1)
    (hc : ∀ q, 1 < q → floors (raw P) ((x+y+z)*r) q ≤
      floors (raw B) ((x+y+z)*r) q + costs C ((x+y+z)*r) q +
      d * doubleCarry (x*r) (y*r) (z*r) q) (A B' D : ℤ) :
    Common (x*r) (y*r+s) (z*r) (L^r) A B' D := by
  have hg := Sharp.weighted_gain cut hb hr hc
  have hL := hb.2.2.1
  have hN : 0 < (x+y+z)*r := Nat.mul_pos hb.1 (hb.2.2.2.1.trans_le hr)
  have hx : y*r+1 ≤ 2*((x+y+z)*r) := by
    have := Nat.mul_le_mul_right r (by omega : y ≤ x+y+z)
    omega
  have hy : Real.log ((y*r+1:ℕ):ℝ) ≤ 1 + Real.log (((x+y+z)*r:ℕ):ℝ) := by
    have ha := Real.log_le_log (by positivity : 0 < ((y*r+1:ℕ):ℝ))
      (show ((y*r+1:ℕ):ℝ) ≤ 2 * (((x+y+z)*r:ℕ):ℝ) by exact_mod_cast hx)
    rw [Real.log_mul (by norm_num) (by positivity)] at ha
    linarith only [ha,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hw : (y*r+1) * L^r ≤ pack ((x+y+z)*r) (doubleCarry (x*r) (y*r) (z*r)) := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply (Real.log_le_log_iff (by positivity) (by exact_mod_cast pack_pos _ _)).mp
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    exact (add_le_add_left hy _).trans hg
  rw [add_mul (x+y) z r, add_mul x y r] at hw
  exact common_of_pack hs hw A B' D

/-- A common multiplier need not be coprime to either of the two moduli. -/
private theorem same_scale {a b d w : ℤ} (hab : IsCoprime a b)
    (ha : a*d ∣ w) (hb : b*d ∣ w) : a*b*d ∣ w := by
  obtain ⟨u,v,hu⟩ := hab
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  refine ⟨u*s+v*r,?_⟩
  calc
    w = (u*a+v*b)*w := by rw [hu, one_mul]
    _ = u*a*(b*d*s)+v*b*(a*d*r) := by rw [add_mul, ← hs, ← hr]
    _ = _ := by ring

/-- The signed formulation also permits an odd y and X ≥ Y. -/
theorem lower_signed {A B D P Q T Y Z x y z M n : ℕ} {X : ℤ}
    (hcom : Common x y z M A B D)
    (ha : A = B+D) (hb : 0 < B) (hd : 0 < D)
    (hpa : P ∣ A^(x+z+1)) (hqb : Q ∣ B^(x+y+1)) (htd : T ∣ D^(y+z+1))
    (hpx : (P : ℤ) ∣ X) (hqy : Q ∣ Y) (htz : T ∣ Z) (hcop : Nat.Coprime (P*Q) T)
    (hy : 0 < Y) (hY : Y ≤ 8*n) (hZ : Z ≤ 8*n)
    (hsgn : (-1 : ℤ)^y * ((Y : ℤ) - X) = Z) :
    (P : ℤ) * Q * T * M ≤
      ((D : ℤ)^(y+z+1) * R (x+1) (y+1) (z+1) B A) * (8 * (n : ℤ)) +
      (8 * (n : ℤ)) * ((B : ℤ)^(x+y+1) * R (z+1) (x+1) (y+1) A D) := by
  let F := R (y+1) (x+1) (z+1) B (-(D : ℤ))
  let G := (B : ℤ)^(x+y+1) * R (z+1) (x+1) (y+1) A D
  let E := (D : ℤ)^(y+z+1) * R (x+1) (y+1) (z+1) B A
  let σ := (-1 : ℤ)^y
  have hb' : 0 < (B : ℤ) := by exact_mod_cast hb
  have hd' : 0 < (D : ℤ) := by exact_mod_cast hd
  have he : (A : ℤ) = (B : ℤ) + D := by exact_mod_cast ha
  have ha' : 0 < (A : ℤ) := by omega
  have hg : 0 < G := mul_pos (by positivity) (R_pos _ _ _ ha' hd')
  have hE : 0 < E := mul_pos (by positivity) (R_pos _ _ _ hb' ha')
  have hi : (A : ℤ)^(x+z+1) * F - G = σ * E := by
    simpa only [mul_assoc, F, G, σ, E] using Asym.identity x y z he
  let W := E * (Y : ℤ) + G * (Z : ℤ)
  have hw : W = σ * ((A : ℤ)^(x+z+1) * F * Y - G * X) := by
    have hσ : σ^2 = 1 := by
      unfold σ
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    change σ * ((Y : ℤ) - X) = Z at hsgn
    unfold W
    calc
      _ = σ * (σ * E) * Y + G * (σ * (Y - (X : ℤ))) := by
        rw [hsgn, ← mul_assoc σ, ← pow_two, hσ, one_mul]
      _ = _ := by rw [← hi]; ring
  have hwp : 0 < W :=
    add_pos_of_pos_of_nonneg (mul_pos hE (by exact_mod_cast hy))
      (mul_nonneg hg.le (by positivity))
  obtain ⟨c,d,hc,hcd,hF,hG,hR⟩ := hcom
  have hc' : 0 < (c : ℤ) := by exact_mod_cast hc
  have hdv : (c : ℤ)*M ≤ d := by exact_mod_cast hcd
  have hdiv : ((P : ℤ) * Q) * d ∣ (c : ℤ) * W := by
    rw [hw, mul_left_comm, mul_sub]
    apply dvd_mul_of_dvd_right
    apply dvd_sub
    · rw [show (c : ℤ) * (A^(x+z+1) * F * Y) = (A^(x+z+1) * (Y : ℤ)) * (c * F) by ring]
      exact mul_dvd_mul (mul_dvd_mul (by exact_mod_cast hpa)
        (by exact_mod_cast hqy)) hF
    · rw [show (c : ℤ) * (G * X) = (X * (B : ℤ)^(x+y+1)) *
          (c * R (z+1) (x+1) (y+1) A D) by unfold G; ring]
      exact mul_dvd_mul (mul_dvd_mul hpx
        (by exact_mod_cast hqb)) hG
  have htdiv : (T : ℤ) * d ∣ (c : ℤ) * W := by
    unfold W
    rw [mul_add]
    apply dvd_add
    · rw [show (c : ℤ) * (E * Y) = ((D : ℤ)^(y+z+1) *
        (c * R (x+1) (y+1) (z+1) B A)) * Y by unfold E; ring]
      exact dvd_mul_of_dvd_left (mul_dvd_mul (by exact_mod_cast htd) hR) _
    · rw [show (c : ℤ) * (G * Z) = ((Z : ℤ) *
        (c * R (z+1) (x+1) (y+1) A D)) * (B : ℤ)^(x+y+1) by unfold G; ring]
      exact dvd_mul_of_dvd_left (mul_dvd_mul (by exact_mod_cast htz) hG) _
  have hcop' : IsCoprime ((P : ℤ) * Q) (T : ℤ) := by
    simpa only [Nat.cast_mul] using hcop.isCoprime
  have hall := same_scale hcop' hdiv htdiv
  have hl : (P : ℤ) * Q * T * M ≤ W := by
    apply le_of_mul_le_mul_left _ hc'
    calc
      _ = (P : ℤ) * Q * T * (c*M) := by ring
      _ ≤ (P : ℤ) * Q * T * d := by gcongr
      _ ≤ _ := Int.le_of_dvd (mul_pos hc' hwp) hall
  apply hl.trans
  unfold W
  rw [mul_comm G]
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hY) hE.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hZ) hg.le)

end Erdos699.Pade.Triple
