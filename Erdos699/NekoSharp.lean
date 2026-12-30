module

public import Mathlib

/-! # A sharp family of three moduli

The least modulus is X and the largest digit is D₃. The two bounds
on X/D₃² differ by 19/s. The progression in the last theorem also
gives the row congruence of placement 5102.
-/

@[expose] public section
namespace Erdos699.Nekocafe

set_option Elab.async false
set_option maxHeartbeats 1600000

def sharpX (s : ℤ) : ℤ := 96*s^4 - 64*s^3 - 42*s^2 + 15*s - 1
def sharpY (s : ℤ) : ℤ := 96*s^4 - 40*s^3 - 52*s^2 + s + 1
def sharpZ (s : ℤ) : ℤ := sharpY s + 2*s
def sharpD₁ (s : ℤ) : ℤ := 4*s^2 - s + 1
def sharpD₂ (s : ℤ) : ℤ := 4*s^2 - 7*s + 1
def sharpD₃ (s : ℤ) : ℤ := 4*s^2 + 5*s - 1

theorem sharp_identities (s : ℤ) :
    2 * sharpY s * sharpZ s = sharpD₁ s +
      sharpX s * (192*s^4 - 32*s^3 - 112*s^2 - 24*s - 1) ∧
    2 * sharpX s * sharpZ s = sharpD₂ s + sharpY s * (2*sharpX s + (4*s-1)) ∧
    2 * sharpX s * sharpY s = sharpD₃ s + sharpZ s * (2*sharpX s - (4*s-1)) := by
  unfold sharpZ sharpX sharpY sharpD₁ sharpD₂ sharpD₃
  exact ⟨by ring, by ring, by ring⟩

theorem sharp_order {s : ℤ} (hs : 4 ≤ s) :
    0 < sharpD₂ s ∧ sharpD₂ s < sharpD₁ s ∧ sharpD₁ s < sharpD₃ s ∧
    sharpD₃ s < sharpX s ∧ sharpX s < sharpY s ∧ sharpY s < sharpZ s := by
  have ht : 0 ≤ s - 4 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show sharpD₂ s = 37 + 25*(s-4) + 4*(s-4)^2 by unfold sharpD₂; ring]
    positivity
  · unfold sharpD₂ sharpD₁
    omega
  · unfold sharpD₁ sharpD₃
    omega
  · apply sub_pos.mp
    rw [show sharpX s - sharpD₃ s =
        19784 + 21146*(s-4) + 8402*(s-4)^2 + 1472*(s-4)^3 + 96*(s-4)^4 by
          unfold sharpX sharpD₃; ring]
    positivity
  · apply sub_pos.mp
    rw [show sharpY s - sharpX s = 1322 + 1058*(s-4) + 278*(s-4)^2 + 24*(s-4)^3 by
          unfold sharpY sharpX; ring]
    positivity
  · unfold sharpZ
    omega

theorem sharp_residues {s : ℤ} (hs : 4 ≤ s) :
    (2 * sharpY s * sharpZ s) % sharpX s = sharpD₁ s ∧
    (2 * sharpX s * sharpZ s) % sharpY s = sharpD₂ s ∧
    (2 * sharpX s * sharpY s) % sharpZ s = sharpD₃ s := by
  obtain ⟨ha,hb,hc⟩ := sharp_identities s
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := sharp_order hs
  rw [ha,hb,hc,Int.add_mul_emod_self_left,Int.add_mul_emod_self_left,
    Int.add_mul_emod_self_left]
  exact ⟨Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)⟩

theorem sharp_bounds {s : ℤ} (hs : 4 ≤ s) :
    (6*s - 19) * (sharpD₃ s)^2 < s * sharpX s ∧ sharpX s < 6 * (sharpD₃ s)^2 := by
  have ht : 0 ≤ s - 4 := by omega
  constructor
  · apply sub_pos.mp
    rw [show s * sharpX s - (6*s - 19) * (sharpD₃ s)^2 =
        45023 + 32555*(s-4) + 7790*(s-4)^2 + 616*(s-4)^3 by unfold sharpX sharpD₃; ring]
    positivity
  · apply sub_pos.mp
    rw [show 6 * (sharpD₃ s)^2 - sharpX s =
        21467 + 15669*(s-4) + 3792*(s-4)^2 + 304*(s-4)^3 by unfold sharpX sharpD₃; ring]
    positivity

private theorem sharp_lift {x y u v m : ℤ} (h : IsCoprime x m)
    (he : u*x + v*y = m) : IsCoprime x y := by
  obtain ⟨a,b,hb⟩ := h
  refine ⟨a+b*u,b*v,?_⟩
  linear_combination hb + b * he

private theorem sharp_unit {s a b : ℤ} (h : s ≡ b [ZMOD 60])
    (ha : a * sharpX b ≡ 1 [ZMOD 60]) : IsCoprime (sharpX s) 60 := by
  have he : a * sharpX s ≡ a * sharpX b [ZMOD 60] := by
    unfold sharpX
    gcongr
  obtain ⟨k,hk⟩ := (he.trans ha).dvd
  exact ⟨a,k,by linarith⟩

theorem sharp_coprime_classes {s : ℤ} (hs : s % 60 = 0 ∨ s % 60 = 54) :
    IsCoprime 2 (sharpX s * sharpY s * sharpZ s) ∧
    IsCoprime (sharpX s) (sharpY s) ∧ IsCoprime (sharpX s) (sharpZ s) ∧
    IsCoprime (sharpY s) (sharpZ s) := by
  have hx : IsCoprime (sharpX s) 60 := by
    rcases hs with h | h
    · exact sharp_unit (b := 0) (a := -1) h (by decide +kernel)
    · exact sharp_unit (b := 54) (a := -7) h (by decide +kernel)
  have hx₂ : IsCoprime 2 (sharpX s) := by
    obtain ⟨a,b,h⟩ := hx
    exact ⟨30*b,a,by linear_combination h⟩
  have hy₂ : IsCoprime 2 (sharpY s) := by
    obtain ⟨k,hk⟩ : 2 ∣ s := by omega
    refine ⟨-48*s^4+20*s^3+26*s^2-k,1,?_⟩
    unfold sharpY
    linear_combination hk
  have hz₂ : IsCoprime 2 (sharpZ s) := by
    obtain ⟨a,b,h⟩ := hy₂
    refine ⟨a-b*s,b,?_⟩
    unfold sharpZ
    linear_combination h
  refine ⟨(hx₂.mul_right hy₂).mul_right hz₂, ?_, ?_, ?_⟩
  · apply sharp_lift (u := 10*(19+164*s+72*s^2-288*s^3))
      (v := 10*(25-146*s-144*s^2+288*s^3)) hx
    unfold sharpX sharpY
    ring
  · apply sharp_lift (u := 3*(63+628*s+248*s^2-1056*s^3))
      (v := 3*(83-566*s-512*s^2+1056*s^3)) hx
    unfold sharpZ sharpX sharpY
    ring
  · apply sharp_lift (u := 3-52*s-40*s^2+96*s^3)
      (v := -1+52*s+40*s^2-96*s^3) hy₂.symm
    unfold sharpZ sharpY
    ring

theorem sharp_coprime {s : ℤ} (hs : 60 ∣ s) :
    IsCoprime 2 (sharpX s * sharpY s * sharpZ s) ∧
    IsCoprime (sharpX s) (sharpY s) ∧ IsCoprime (sharpX s) (sharpZ s) ∧
    IsCoprime (sharpY s) (sharpZ s) :=
  sharp_coprime_classes (Or.inl (Int.emod_eq_zero_of_dvd hs))

theorem sharp_row_5102 {s : ℤ} (hs : s % 4630500 = 3180654) :
    s % 60 = 54 ∧ (2 * (sharpX s * sharpY s * sharpZ s) + 3) % 9261000 = 5303125 := by
  have hm : s ≡ 3180654 [ZMOD 4630500] := hs
  have he : sharpX s * sharpY s * sharpZ s ≡
      sharpX 3180654 * sharpY 3180654 * sharpZ 3180654 [ZMOD 4630500] := by
    unfold sharpZ sharpX sharpY
    gcongr
  refine ⟨hm.of_dvd (by decide +kernel : (60 : ℤ) ∣ 4630500), ?_⟩
  exact (he.mul_left' (c := 2) |>.add_right 3).eq.trans (by decide +kernel)

end Erdos699.Nekocafe
