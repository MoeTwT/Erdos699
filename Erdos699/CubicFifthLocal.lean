module

public import Erdos699.CubicFifthBase

/-!
# The quintic restrictions at five

Write x = n-r. Divide the curve equation by x or x² using the
corresponding integer quotient. The equation has the form
x L + 5^e T V = 0. Multiplying by the complementary label y and
cancelling x forces both x and y to be divisible by 5^e. Substitution
then determines x/5^e modulo 25.
-/

@[expose] public section
namespace Erdos699I3.Quintic

private lemma five_unit {L : ℤ} (h : ¬ 5 ∣ L) : IsCoprime (5:ℤ) L := by
  have ht : 5 ∣ L-1 ∨ 5 ∣ L-2 ∨ 5 ∣ L-3 ∨ 5 ∣ L-4 := by omega
  rcases ht with ⟨t,ht⟩ | ⟨t,ht⟩ | ⟨t,ht⟩ | ⟨t,ht⟩
  · exact ⟨-t,1,by omega⟩
  · exact ⟨-3*t-1,3,by omega⟩
  · exact ⟨-2*t-1,2,by omega⟩
  · exact ⟨-4*t-3,4,by omega⟩

private lemma local_dvd {x y T V L k : ℤ} {e : ℕ} (hx : x ≠ 0)
    (hL : ¬ 5 ∣ L) (ht : T*y = x*k) (he : x*L+5^e*T*V = 0) :
    5^e ∣ x ∧ 5^e ∣ y := by
  have hc : IsCoprime ((5:ℤ)^e) L := (five_unit hL).pow_left
  constructor
  · exact hc.dvd_of_dvd_mul_right ⟨-T*V, by linear_combination he⟩
  · apply hc.dvd_of_dvd_mul_right
    refine ⟨-k*V, ?_⟩
    apply mul_left_cancel₀ hx
    linear_combination y*he - 5^e*V*ht

private lemma F1 {x j k : ℤ} (hx : 0 < x) (hx5 : 5 ∣ x)
    (hk : 3*(j*(j-1)) = x*k) (hf : F (x+1) j = 0) :
    x+1 ≡ 601 [ZMOD 625] := by
  let L := (-3750*j*k - 225*j*x + 450*j + 3125*k^2 + 750*k*x + 3000*k + 9*x^2 + 207*x - 441)
  let T := (j - 1)
  let V := (-125*k^2 + 150*k - 9)
  have he : x*L + 5^2*T*V = 0 := by
    apply mul_left_cancel₀ (show x^2 ≠ 0 by positivity)
    unfold F at hf
    unfold L T V
    linear_combination 9*hf - (-9375*j^3 + 9375*j^2*x + 18750*j^2 - 3125*j*k*x - 3750*j*x^2 - 5625*j*x - 9375*j + 3125*k*x^2 + 3125*k*x + 750*x^3 + 3000*x^2 - 3750*x)*hk
  have hL : ¬ 5 ∣ L := by
    have hc : 5 ∣ L - (-441) := by
      obtain ⟨t, ht⟩ := hx5
      refine ⟨t*(-225*j + 750*k + 9*x + 207) + (-750*j*k + 90*j + 625*k^2 + 600*k), ?_⟩
      unfold L
      linear_combination (-225*j + 750*k + 9*x + 207)*ht
    omega
  have ht : T*(3*(j-0)) = x*k := by
    unfold T
    linear_combination hk
  obtain ⟨hw, hv⟩ := local_dvd hx.ne' hL ht he
  obtain ⟨w, hw⟩ := hw
  obtain ⟨v, hv⟩ := (show (25:ℤ) ∣ j-0 by omega)
  have hj' : j = 0+25*v := by omega
  have hr : 25 ∣ (-441)*w + (9) := by
    refine ⟨-(-125*k^2*v + 125*k^2*w + 5*k^2 - 3750*k*v*w + 150*k*v + 750*k*w^2 + 120*k*w - 6*k - 5625*v*w^2 + 450*v*w - 9*v + 225*w^3 + 207*w^2), ?_⟩
    apply mul_left_cancel₀ (by decide : (25:ℤ) ≠ 0)
    unfold L T V at he
    rw [hw, hj'] at he
    linear_combination he
  unfold Int.ModEq
  omega

private lemma F2 {x j k : ℤ} (hx : 0 < x) (hx5 : 5 ∣ x)
    (hk : j*(j-1)*(j-2) = x*k) (hf : F (x+2) j = 0) :
    x+2 ≡ 2002 [ZMOD 3125] := by
  let L := (250*j^2*x - 750*j^2 + 3125*j*k - 25*j*x^2 - 300*j*x + 725*j - 1250*k*x + 1875*k + x^3 + 28*x^2 + 53*x + 26)
  let T := (j^2 - j)
  let V := (42 - 25*k)
  have he : x*L + 5^3*T*V = 0 := by
    apply mul_left_cancel₀ (show x^1 ≠ 0 by positivity)
    unfold F at hf
    unfold L T V
    linear_combination 1*hf - (-3125*j^2 + 3125*j*x + 3125*j - 1250*x^2 + 1875*x)*hk
  have hL : ¬ 5 ∣ L := by
    have hc : 5 ∣ L - (26) := by
      obtain ⟨t, ht⟩ := hx5
      refine ⟨t*(250*j^2 - 25*j*x - 300*j - 1250*k + x^2 + 28*x + 53) + (-150*j^2 + 625*j*k + 145*j + 375*k), ?_⟩
      unfold L
      linear_combination (250*j^2 - 25*j*x - 300*j - 1250*k + x^2 + 28*x + 53)*ht
    omega
  have ht : T*(1*(j-2)) = x*k := by
    unfold T
    linear_combination hk
  obtain ⟨hw, hv⟩ := local_dvd hx.ne' hL ht he
  obtain ⟨w, hw⟩ := hw
  obtain ⟨v, hv⟩ := (show (125:ℤ) ∣ j-2 by omega)
  have hj' : j = 2+125*v := by omega
  have hr : 25 ∣ (-1524)*w + (84) := by
    refine ⟨-(-15625*k*v^2 + 15625*k*v*w - 375*k*v - 6250*k*w^2 + 325*k*w - 2*k + 19531250*v^2*w^2 - 468750*v^2*w + 26250*v^2 - 1953125*v*w^3 + 437500*v*w^2 - 11375*v*w + 630*v + 78125*w^4 - 13750*w^3 + 2265*w^2), ?_⟩
    apply mul_left_cancel₀ (by decide : (125:ℤ) ≠ 0)
    unfold L T V at he
    rw [hw, hj'] at he
    linear_combination he
  unfold Int.ModEq
  omega

theorem F_local {n j : ℤ} (hn : 2 < n) (h1 : n-1 ∣ 3*(j*(j-1)))
    (h2 : n-2 ∣ j*(j-1)*(j-2)) (hf : F n j = 0) :
    n ≡ 601 [ZMOD 625] ∨ n ≡ 2002 [ZMOD 3125] := by
  have he : 5 ∣ (1:ℤ)*(n-1)^3*(n-2)^2 := by
    refine ⟨-(-625*j^5 + 625*j^4*n + 1250*j^4 - 250*j^3*n^2 - 500*j^3*n - 1125*j^3 + 50*j^2*n^3 + 300*j^2*n^2 - 625*j^2*n + 900*j^2 - 5*j*n^4 - 20*j*n^3 - 115*j*n^2 + 560*j*n - 420*j + 5*n^4 - 30*n^3 + 65*n^2 - 60*n + 20), ?_⟩
    unfold F at hf
    linear_combination hf
  have hp : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hd := hp.dvd_mul.mp he
  rcases hd with ht | ht
  · have hh := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp ht).resolve_left (by decide))
    obtain ⟨k,hk⟩ := h1
    left
    simpa using F1 (by omega : 0 < n-1) hh hk (by simpa using hf)
  · obtain ⟨k,hk⟩ := h2
    right
    simpa using F2 (by omega : 0 < n-2) (hp.dvd_of_dvd_pow ht) hk (by simpa using hf)

private lemma G1 {x j k : ℤ} (hx : 0 < x) (hx5 : 5 ∣ x)
    (hk : 3*(j*(j-1)) = x*k) (hf : G (x+1) j = 0) :
    x+1 ≡ 51 [ZMOD 625] := by
  let L := (-15000*j*k - 3600*j*x + 6075*j + 6250*k^2 + 6000*k*x - 375*k + 288*x^2 + 1899*x - 4662)
  let T := (j - 1)
  let V := (-125*k^2 + 225*k - 99)
  have he : x*L + 5^2*T*V = 0 := by
    apply mul_left_cancel₀ (show x^2 ≠ 0 by positivity)
    unfold G at hf
    unfold L T V
    linear_combination 9*hf - (-9375*j^3 + 18750*j^2*x + 18750*j^2 - 3125*j*k*x - 15000*j*x^2 - 13125*j*x - 9375*j + 6250*k*x^2 + 3125*k*x + 6000*x^3 - 375*x^2 - 5625*x)*hk
  have hL : ¬ 5 ∣ L := by
    have hc : 5 ∣ L - (-4662) := by
      obtain ⟨t, ht⟩ := hx5
      refine ⟨t*(-3600*j + 6000*k + 288*x + 1899) + (-3000*j*k + 1215*j + 1250*k^2 - 75*k), ?_⟩
      unfold L
      linear_combination (-3600*j + 6000*k + 288*x + 1899)*ht
    omega
  have ht : T*(3*(j-0)) = x*k := by
    unfold T
    linear_combination hk
  obtain ⟨hw, hv⟩ := local_dvd hx.ne' hL ht he
  obtain ⟨w, hw⟩ := hw
  obtain ⟨v, hv⟩ := (show (25:ℤ) ∣ j-0 by omega)
  have hj' : j = 0+25*v := by omega
  have hr : 25 ∣ (-4662)*w + (99) := by
    refine ⟨-(-125*k^2*v + 250*k^2*w + 5*k^2 - 15000*k*v*w + 225*k*v + 6000*k*w^2 - 15*k*w - 9*k - 90000*v*w^2 + 6075*v*w - 99*v + 7200*w^3 + 1899*w^2), ?_⟩
    apply mul_left_cancel₀ (by decide : (25:ℤ) ≠ 0)
    unfold L T V at he
    rw [hw, hj'] at he
    linear_combination he
  unfold Int.ModEq
  omega

private lemma G2 {x j k : ℤ} (hx : 0 < x) (hx5 : 5 ∣ x)
    (hk : j*(j-1)*(j-2) = x*k) (hf : G (x+2) j = 0) :
    x+2 ≡ 2252 [ZMOD 3125] := by
  let L := (2000*j^2*x - 4125*j^2 + 6250*j*k - 400*j*x^2 - 2925*j*x + 3475*j - 5000*k*x - 1875*k + 32*x^3 + 371*x^2 + 646*x + 307)
  let T := (j^2 - 2*j)
  let V := (1 - 25*k)
  have he : x*L + 5^3*T*V = 0 := by
    apply mul_left_cancel₀ (show x^1 ≠ 0 by positivity)
    unfold G at hf
    unfold L T V
    linear_combination 1*hf - (-3125*j^2 + 6250*j*x + 6250*j - 5000*x^2 - 1875*x)*hk
  have hL : ¬ 5 ∣ L := by
    have hc : 5 ∣ L - (307) := by
      obtain ⟨t, ht⟩ := hx5
      refine ⟨t*(2000*j^2 - 400*j*x - 2925*j - 5000*k + 32*x^2 + 371*x + 646) + (-825*j^2 + 1250*j*k + 695*j - 375*k), ?_⟩
      unfold L
      linear_combination (2000*j^2 - 400*j*x - 2925*j - 5000*k + 32*x^2 + 371*x + 646)*ht
    omega
  have ht : T*(1*(j-1)) = x*k := by
    unfold T
    linear_combination hk
  obtain ⟨hw, hv⟩ := local_dvd hx.ne' hL ht he
  obtain ⟨w, hw⟩ := hw
  obtain ⟨v, hv⟩ := (show (125:ℤ) ∣ j-1 by omega)
  have hj' : j = 1+125*v := by omega
  have hr : 25 ∣ (-343)*w + (-1) := by
    refine ⟨-(-15625*k*v^2 + 31250*k*v*w - 25000*k*w^2 + 175*k*w + k + 156250000*v^2*w^2 - 2578125*v^2*w + 625*v^2 - 31250000*v*w^3 + 671875*v*w^2 - 23875*v*w + 2500000*w^4 - 18125*w^3 - 1395*w^2), ?_⟩
    apply mul_left_cancel₀ (by decide : (125:ℤ) ≠ 0)
    unfold L T V at he
    rw [hw, hj'] at he
    linear_combination he
  unfold Int.ModEq
  omega

theorem G_local {n j : ℤ} (hn : 2 < n) (h1 : n-1 ∣ 3*(j*(j-1)))
    (h2 : n-2 ∣ j*(j-1)*(j-2)) (hf : G n j = 0) :
    n ≡ 51 [ZMOD 625] ∨ n ≡ 2252 [ZMOD 3125] := by
  have he : 5 ∣ (2:ℤ)*(n-1)^3*(n-2)^2 := by
    refine ⟨-(-625*j^5 + 1250*j^4*n + 625*j^4 - 1000*j^3*n^2 - 125*j^3*n - 750*j^3 + 400*j^2*n^3 - 225*j^2*n^2 - 250*j^2*n + 700*j^2 - 80*j*n^4 + 55*j*n^3 + 285*j*n^2 - 40*j*n - 220*j + 6*n^5 + 13*n^4 - 216*n^3 + 565*n^2 - 564*n + 196), ?_⟩
    unfold G at hf
    linear_combination hf
  have hp : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hd := hp.dvd_mul.mp he
  rcases hd with ht | ht
  · have hh := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp ht).resolve_left (by decide))
    obtain ⟨k,hk⟩ := h1
    left
    simpa using G1 (by omega : 0 < n-1) hh hk (by simpa using hf)
  · obtain ⟨k,hk⟩ := h2
    right
    simpa using G2 (by omega : 0 < n-2) (hp.dvd_of_dvd_pow ht) hk (by simpa using hf)

private lemma K1 {x j k : ℤ} (hx : 0 < x) (hx5 : 5 ∣ x)
    (hk : 3*(j*(j-1)) = x*k) (hf : K (x+1) j = 0) :
    x+1 ≡ 326 [ZMOD 625] := by
  let L := (-15000*j*k - 3600*j*x + 7200*j + 6250*k^2 + 6000*k*x - 6000*k + 288*x^2 - 576*x + 288)
  let T := (j)
  let V := (-125*k^2 + 600*k - 144)
  have he : x*L + 5^2*T*V = 0 := by
    apply mul_left_cancel₀ (show x^2 ≠ 0 by positivity)
    unfold K at hf
    unfold L T V
    linear_combination 9*hf - (-9375*j^3 + 18750*j^2*x + 9375*j^2 - 3125*j*k*x - 15000*j*x^2 - 3750*j*x + 6250*k*x^2 + 6000*x^3 - 6000*x^2)*hk
  have hL : ¬ 5 ∣ L := by
    have hc : 5 ∣ L - (288) := by
      obtain ⟨t, ht⟩ := hx5
      refine ⟨t*(-3600*j + 6000*k + 288*x - 576) + (-3000*j*k + 1440*j + 1250*k^2 - 1200*k), ?_⟩
      unfold L
      linear_combination (-3600*j + 6000*k + 288*x - 576)*ht
    omega
  have ht : T*(3*(j-1)) = x*k := by
    unfold T
    linear_combination hk
  obtain ⟨hw, hv⟩ := local_dvd hx.ne' hL ht he
  obtain ⟨w, hw⟩ := hw
  obtain ⟨v, hv⟩ := (show (25:ℤ) ∣ j-1 by omega)
  have hj' : j = 1+25*v := by omega
  have hr : 25 ∣ (7488)*w + (-144) := by
    refine ⟨-(-125*k^2*v + 250*k^2*w - 5*k^2 - 15000*k*v*w + 600*k*v + 6000*k*w^2 - 840*k*w + 24*k - 90000*v*w^2 + 7200*v*w - 144*v + 7200*w^3 - 4176*w^2), ?_⟩
    apply mul_left_cancel₀ (by decide : (25:ℤ) ≠ 0)
    unfold L T V at he
    rw [hw, hj'] at he
    linear_combination he
  unfold Int.ModEq
  omega

private lemma K2 {x j k : ℤ} (hx : 0 < x) (hx5 : 5 ∣ x)
    (hk : j*(j-1)*(j-2) = x*k) (hf : K (x+2) j = 0) :
    x+2 ≡ 502 [ZMOD 3125] := by
  let L := (2000*j^2*x - 6000*j^2 + 6250*j*k - 400*j*x^2 - 2800*j*x + 5600*j - 5000*k*x + 1250*k + 32*x^3 + 96*x^2 + 96*x + 32)
  let T := (j^2 - j)
  let V := (36 - 25*k)
  have he : x*L + 5^3*T*V = 0 := by
    apply mul_left_cancel₀ (show x^1 ≠ 0 by positivity)
    unfold K at hf
    unfold L T V
    linear_combination 1*hf - (-3125*j^2 + 6250*j*x + 3125*j - 5000*x^2 + 1250*x)*hk
  have hL : ¬ 5 ∣ L := by
    have hc : 5 ∣ L - (32) := by
      obtain ⟨t, ht⟩ := hx5
      refine ⟨t*(2000*j^2 - 400*j*x - 2800*j - 5000*k + 32*x^2 + 96*x + 96) + (-1200*j^2 + 1250*j*k + 1120*j + 250*k), ?_⟩
      unfold L
      linear_combination (2000*j^2 - 400*j*x - 2800*j - 5000*k + 32*x^2 + 96*x + 96)*ht
    omega
  have ht : T*(1*(j-2)) = x*k := by
    unfold T
    linear_combination hk
  obtain ⟨hw, hv⟩ := local_dvd hx.ne' hL ht he
  obtain ⟨w, hw⟩ := hw
  obtain ⟨v, hv⟩ := (show (125:ℤ) ∣ j-2 by omega)
  have hj' : j = 2+125*v := by omega
  have hr : 25 ∣ (-12768)*w + (72) := by
    refine ⟨-(-15625*k*v^2 + 31250*k*v*w - 375*k*v - 25000*k*w^2 + 550*k*w - 2*k + 156250000*v^2*w^2 - 3750000*v^2*w + 22500*v^2 - 31250000*v*w^3 + 3250000*v*w^2 - 92000*v*w + 540*v + 2500000*w^4 - 440000*w^3 + 12480*w^2), ?_⟩
    apply mul_left_cancel₀ (by decide : (125:ℤ) ≠ 0)
    unfold L T V at he
    rw [hw, hj'] at he
    linear_combination he
  unfold Int.ModEq
  omega

theorem K_local {n j : ℤ} (hn : 2 < n) (h1 : n-1 ∣ 3*(j*(j-1)))
    (h2 : n-2 ∣ j*(j-1)*(j-2)) (hf : K n j = 0) :
    n ≡ 326 [ZMOD 625] ∨ n ≡ 502 [ZMOD 3125] := by
  have he : 5 ∣ (2:ℤ)*(n-1)^3*(n-2)^2 := by
    refine ⟨-(-625*j^5 + 1250*j^4*n - 1000*j^3*n^2 + 500*j^3*n - 125*j^3 + 400*j^2*n^3 - 600*j^2*n^2 + 250*j^2*n - 50*j^2 - 80*j*n^4 + 80*j*n^3 + 560*j*n^2 - 1040*j*n + 480*j + 6*n^5 - 42*n^4 + 114*n^3 - 150*n^2 + 96*n - 24), ?_⟩
    unfold K at hf
    linear_combination hf
  have hp : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hd := hp.dvd_mul.mp he
  rcases hd with ht | ht
  · have hh := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp ht).resolve_left (by decide))
    obtain ⟨k,hk⟩ := h1
    left
    simpa using K1 (by omega : 0 < n-1) hh hk (by simpa using hf)
  · obtain ⟨k,hk⟩ := h2
    right
    simpa using K2 (by omega : 0 < n-2) (hp.dvd_of_dvd_pow ht) hk (by simpa using hf)

end Erdos699I3.Quintic
