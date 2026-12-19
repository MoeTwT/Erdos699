module

public import Erdos699.CubicFifthBase
public import Erdos699.CubicFifthPower

/-!
# Congruence obstructions for the quintics

For each exponent class we give a period and a modulus for which
the quintic has no root in the column variable. The residue checks
are done with the Lean kernel. No bound on the row is used.
-/

@[expose] public section
namespace Erdos699I3.Quintic
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 30000

private def check (p : ℕ) (a b c d e f : ℤ) : Bool :=
  blocked p (a%p).toNat (b%p).toNat (c%p).toNat (d%p).toNat (e%p).toNat (f%p).toNat

private lemma impossible {p j : ℕ} {a b c d e f : ℤ} (hp : 0 < p)
    (hc : check p a b c d e f = true) :
    ¬ (((((a*j+b)*j+c)*j+d)*j+e)*j+f) ≡ 0 [ZMOD p] := by
  intro he
  have hmod (x : ℤ) : ((x%p).toNat:ℤ) ≡ x [ZMOD p] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (p:ℤ) ≠ 0))]
    unfold Int.ModEq
    rw [Int.emod_emod]
  unfold check at hc
  apply no_residue (j := j) hp hc
  apply Int.ModEq.trans _ he
  gcongr <;> apply hmod

private def checkF (p : ℕ) (n : ℤ) : Bool :=
  check p (-3125)
    (3125*n + 6250)
    ((-1250*n - 2500)*n - 5625)
    (((250*n + 1500)*n - 3125)*n + 4500)
    ((((-25*n - 100)*n - 575)*n + 2800)*n - 2100)
    (((((1*n + 18)*n - 131)*n + 300)*n - 284)*n + 96)

private lemma excludeF {p n j r : ℕ} (hf : F n j = 0) (hn : n ≡ r [MOD p])
    (hp : 0 < p) (hc : checkF p r = true) : False := by
  have hh := F_congr (Int.natCast_modEq_iff.mpr hn) (Int.ModEq.refl (j:ℤ))
  rw [hf] at hh
  unfold checkF at hc
  exact impossible (j := j) hp hc hh.symm

private def checkG (p : ℕ) (n : ℤ) : Bool :=
  check p (-3125)
    (6250*n + 3125)
    ((-5000*n - 625)*n - 3750)
    (((2000*n - 1125)*n - 1250)*n + 3500)
    ((((-400*n + 275)*n + 1425)*n - 200)*n - 1100)
    (((((32*n + 51)*n - 1042)*n + 2775)*n - 2788)*n + 972)

private lemma excludeG {p n j r : ℕ} (hf : G n j = 0) (hn : n ≡ r [MOD p])
    (hp : 0 < p) (hc : checkG p r = true) : False := by
  have hh := G_congr (Int.natCast_modEq_iff.mpr hn) (Int.ModEq.refl (j:ℤ))
  rw [hf] at hh
  unfold checkG at hc
  exact impossible (j := j) hp hc hh.symm

private def checkK (p : ℕ) (n : ℤ) : Bool :=
  check p (-3125)
    (6250*n + 0)
    ((-5000*n + 2500)*n - 625)
    (((2000*n - 3000)*n + 1250)*n - 250)
    ((((-400*n + 400)*n + 2800)*n - 5200)*n + 2400)
    (((((32*n - 224)*n + 608)*n - 800)*n + 512)*n - 128)

private lemma excludeK {p n j r : ℕ} (hf : K n j = 0) (hn : n ≡ r [MOD p])
    (hp : 0 < p) (hc : checkK p r = true) : False := by
  have hh := K_congr (Int.natCast_modEq_iff.mpr hn) (Int.ModEq.refl (j:ℤ))
  rw [hf] at hh
  unfold checkK at hc
  exact impossible (j := j) hp hc hh.symm

theorem F_1_1 {n j h : ℕ} (he : n = 2^h*1) (hn : n ≡ 601 [MOD 625])
    (hf : F n j = 0) : False := by
  have ht : h ≡ 360 [MOD 500] :=
    log625 (s := 26) he hn (by decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨i,hi,ht⟩ := refine_period ht (by decide) (by decide : 0 < 3)
  interval_cases i
  · exact excludeF (p := 751) (r := 117) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeF (p := 61) (r := 47) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeF (p := 751) (r := 163) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem F_1_3 {n j h : ℕ} (he : n = 2^h*3) (hn : n ≡ 601 [MOD 625])
    (hf : F n j = 0) : False := by
  have ht : h ≡ 253 [MOD 500] :=
    log625 (s := 26) he hn (by decide +kernel) (by decide +kernel) (by decide)
  exact excludeF (p := 31) (r := 24) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem F_2_1 {n j h : ℕ} (he : n = 2^h*1) (hn : n ≡ 2002 [MOD 3125])
    (hf : F n j = 0) : False := by
  have ht : h ≡ 601 [MOD 2500] :=
    log3125 (s := 1063) he hn (by decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨i,hi,ht⟩ := refine_period ht (by decide) (by decide : 0 < 9)
  interval_cases i
  · exact excludeF (p := 37) (r := 20) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeF (p := 13) (r := 6) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeF (p := 19) (r := 8) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeF (p := 751) (r := 169) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeF (p := 13) (r := 6) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeF (p := 19) (r := 12) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeF (p := 751) (r := 169) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeF (p := 13) (r := 6) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeF (p := 181) (r := 146) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem F_2_3 {n h : ℕ} (he : n = 2^h*3) (hn : n ≡ 2002 [MOD 3125]) :
    h ≡ 2494 [MOD 2500] :=
  log3125 (s := 1063) he hn (by decide +kernel) (by decide +kernel) (by decide)

theorem G_1_1 {n j h : ℕ} (he : n = 2^h*1) (hn : n ≡ 51 [MOD 625])
    (hf : G n j = 0) : False := by
  have ht : h ≡ 280 [MOD 500] :=
    log625 (s := 576) he hn (by decide +kernel) (by decide +kernel) (by decide)
  exact excludeG (p := 251) (r := 219) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem G_1_3 {n j h : ℕ} (he : n = 2^h*3) (hn : n ≡ 51 [MOD 625])
    (hf : G n j = 0) : False := by
  have ht : h ≡ 173 [MOD 500] :=
    log625 (s := 576) he hn (by decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨i,hi,ht⟩ := refine_period ht (by decide) (by decide : 0 < 3)
  interval_cases i
  · exact excludeG (p := 61) (r := 31) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeG (p := 13) (r := 6) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeG (p := 331) (r := 24) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem G_1_9 {n j h : ℕ} (he : n = 2^h*9) (hn : n ≡ 51 [MOD 625])
    (hf : G n j = 0) : False := by
  have ht : h ≡ 66 [MOD 500] :=
    log625 (s := 576) he hn (by decide +kernel) (by decide +kernel) (by decide)
  exact excludeG (p := 11) (r := 4) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem G_1_27 {n j h : ℕ} (he : n = 2^h*27) (hn : n ≡ 51 [MOD 625])
    (hf : G n j = 0) : False := by
  have ht : h ≡ 459 [MOD 500] :=
    log625 (s := 576) he hn (by decide +kernel) (by decide +kernel) (by decide)
  exact excludeG (p := 31) (r := 29) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem G_1_81 {n j h : ℕ} (he : n = 2^h*81) (hn : n ≡ 51 [MOD 625])
    (hf : G n j = 0) : False := by
  have ht : h ≡ 352 [MOD 500] :=
    log625 (s := 576) he hn (by decide +kernel) (by decide +kernel) (by decide)
  exact excludeG (p := 11) (r := 5) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem G_1_243 {n j h : ℕ} (he : n = 2^h*243) (hn : n ≡ 51 [MOD 625])
    (hf : G n j = 0) : False := by
  have ht : h ≡ 245 [MOD 500] :=
    log625 (s := 576) he hn (by decide +kernel) (by decide +kernel) (by decide)
  exact excludeG (p := 11) (r := 10) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem G_2_1 {n j h : ℕ} (he : n = 2^h*1) (hn : n ≡ 2252 [MOD 3125])
    (hf : G n j = 0) : False := by
  have ht : h ≡ 1301 [MOD 2500] :=
    log3125 (s := 2563) he hn (by decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨i,hi,ht⟩ := refine_period ht (by decide) (by decide : 0 < 11)
  interval_cases i
  · exact excludeG (p := 23) (r := 8) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeG (p := 683) (r := 619) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeG (p := 397) (r := 115) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeG (p := 5501) (r := 1184) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeG (p := 23) (r := 16) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeG (p := 683) (r := 128) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeG (p := 23) (r := 12) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeG (p := 397) (r := 252) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeG (p := 683) (r := 32) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeG (p := 23) (r := 3) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeG (p := 2113) (r := 65) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem G_2_3 {n j h : ℕ} (he : n = 2^h*3) (hn : n ≡ 2252 [MOD 3125])
    (hf : G n j = 0) : False := by
  have ht : h ≡ 694 [MOD 2500] :=
    log3125 (s := 2563) he hn (by decide +kernel) (by decide +kernel) (by decide)
  exact excludeG (p := 11) (r := 4) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem G_2_9 {n j h : ℕ} (he : n = 2^h*9) (hn : n ≡ 2252 [MOD 3125])
    (hf : G n j = 0) : False := by
  have ht : h ≡ 87 [MOD 2500] :=
    log3125 (s := 2563) he hn (by decide +kernel) (by decide +kernel) (by decide)
  exact excludeG (p := 41) (r := 4) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem G_2_27 {n j h : ℕ} (he : n = 2^h*27) (hn : n ≡ 2252 [MOD 3125])
    (hf : G n j = 0) : False := by
  have ht : h ≡ 1980 [MOD 2500] :=
    log3125 (s := 2563) he hn (by decide +kernel) (by decide +kernel) (by decide)
  exact excludeG (p := 11) (r := 5) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem G_2_81 {n j h : ℕ} (he : n = 2^h*81) (hn : n ≡ 2252 [MOD 3125])
    (hf : G n j = 0) : False := by
  have ht : h ≡ 1373 [MOD 2500] :=
    log3125 (s := 2563) he hn (by decide +kernel) (by decide +kernel) (by decide)
  exact excludeG (p := 11) (r := 10) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem G_2_243 {n j h : ℕ} (he : n = 2^h*243) (hn : n ≡ 2252 [MOD 3125])
    (hf : G n j = 0) : False := by
  have ht : h ≡ 766 [MOD 2500] :=
    log3125 (s := 2563) he hn (by decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨i,hi,ht⟩ := refine_period ht (by decide) (by decide : 0 < 3)
  interval_cases i
  · exact excludeG (p := 151) (r := 33) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeG (p := 61) (r := 42) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeG (p := 13) (r := 4) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem K_1_1 {n j h : ℕ} (he : n = 2^h*1) (hn : n ≡ 326 [MOD 625])
    (hf : K n j = 0) : False := by
  have ht : h ≡ 320 [MOD 500] :=
    log625 (s := 301) he hn (by decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨i,hi,ht⟩ := refine_period ht (by decide) (by decide : 0 < 7)
  interval_cases i
  · exact excludeK (p := 29) (r := 7) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeK (p := 29) (r := 24) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeK (p := 43) (r := 16) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeK (p := 701) (r := 89) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeK (p := 29) (r := 20) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeK (p := 71) (r := 48) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeK (p := 113) (r := 109) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem K_1_3 {n j h : ℕ} (he : n = 2^h*3) (hn : n ≡ 326 [MOD 625])
    (hf : K n j = 0) : False := by
  have ht : h ≡ 213 [MOD 500] :=
    log625 (s := 301) he hn (by decide +kernel) (by decide +kernel) (by decide)
  exact excludeK (p := 31) (r := 24) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem K_2_1 {n j h : ℕ} (he : n = 2^h*1) (hn : n ≡ 502 [MOD 3125])
    (hf : K n j = 0) : False := by
  have ht : h ≡ 1401 [MOD 2500] :=
    log3125 (s := 1438) he hn (by decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨i,hi,ht⟩ := refine_period ht (by decide) (by decide : 0 < 3)
  interval_cases i
  · exact excludeK (p := 13) (r := 5) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeK (p := 751) (r := 160) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)
  · exact excludeK (p := 61) (r := 26) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

theorem K_2_3 {n j h : ℕ} (he : n = 2^h*3) (hn : n ≡ 502 [MOD 3125])
    (hf : K n j = 0) : False := by
  have ht : h ≡ 794 [MOD 2500] :=
    log3125 (s := 1438) he hn (by decide +kernel) (by decide +kernel) (by decide)
  exact excludeK (p := 11) (r := 4) hf
      (row_mod he ht (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

end Erdos699I3.Quintic
