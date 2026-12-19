module

public import Erdos699.CubicMiddleGroup

/-!
# A higher Lucas digit in a whole family of middle groups

For an active prime power B with B dividing j-1, consider the conic
2B j(n-j) = (n-1)(n-2). We look at the full p-part of n-(2B+2).
The two extreme residues lift past that full part and are impossible.
The middle residue determines n modulo B⁴.
-/

@[expose] public section
namespace Erdos699I3.Label

theorem lift_middle {p a n j B : ℕ} (hp : p.Prime) (hB : B=p^a) (hb : 3 ≤ B)
    (hj : 3 < j) (hjn : 2*j ≤ n) (hn : 2*B+2 < n)
    (hnd : ¬p ∣ n.choose j) (hM : B ∣ n-2) (hJ : B ∣ j-1)
    (he : 2*B*(j*(n-j))=(n-1)*(n-2)) :
    n ≡ 2*B+2+2*B^3 [MOD B^4] ∧ j ≡ B+1 [MOD B^3] := by
  let c := n-j
  let m := 2*B+2
  have hcn : j+c=n := by unfold c; omega
  have hc : B ∣ c-1 := by
    rw [show c-1=n-2-(j-1) by omega]
    exact Nat.dvd_sub hM hJ
  have hm : m < n := hn
  have ht : (n-1)*(n-m) = 2*B*((j-1)*(c-1)) := by
    unfold m
    zify [show 1 ≤ n by omega,show 1 ≤ j by omega,show 1 ≤ c by omega,
      show 2 ≤ n by omega, hn.le,show j ≤ n by omega] at he ⊢
    unfold c
    rw [Nat.cast_sub (by omega : j ≤ n)]
    linear_combination -he
  have hco : B.Coprime (n-1) := by
    apply Nat.Coprime.of_dvd_left hM
    rw [show n-1=n-2+1 by omega,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hb3 : B^3 ∣ n-m := by
    apply (hco.pow_left 3).dvd_of_dvd_mul_left
    rw [ht,show B^3=B*(B*B) by ring]
    exact Nat.mul_dvd_mul (dvd_mul_left _ _) (Nat.mul_dvd_mul hJ hc)
  let k := (n-m).factorization p
  let P := p^k
  have hd : P ∣ n-m := (hp.pow_dvd_iff_le_factorization (by omega : n-m ≠ 0)).mpr le_rfl
  have hBP : B^3 ∣ P := by
    rw [hB,← pow_mul] at hb3 ⊢
    exact Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization (by omega : n-m ≠ 0)).mp hb3)
  have hBP' : B ∣ P := (dvd_pow_self B (by decide : 3 ≠ 0)).trans hBP
  have hbig : m < P := by
    have hbb := Nat.le_of_dvd (by unfold P; exact pow_pos hp.pos k) hBP
    have hq := Nat.pow_le_pow_left hb 2
    unfold m
    nlinarith only [hbb,hq,hb,Nat.mul_le_mul_right B hq]
  have hf : j%P ≤ m := digit_lemma hp hm.le hbig hd (by omega) hnd
  have hpB : p ∣ B := by
    rw [hB]
    apply dvd_pow_self
    intro h
    rw [h,pow_zero] at hB
    omega
  have hnex : ¬P ∣ (j-1)*(c-1) := by
    intro h
    apply Nat.pow_succ_factorization_not_dvd (by omega : n-m ≠ 0) hp
    apply ((hp.coprime_iff_not_dvd.mpr
      (fun h' => hp.not_dvd_one (hco ▸ Nat.dvd_gcd hpB h' : p ∣ 1))).pow_left _).dvd_of_dvd_mul_left
    rw [ht,pow_succ,mul_comm (p^_)]
    exact Nat.mul_dvd_mul (hpB.trans (dvd_mul_left _ _)) h
  have hmod : j%P = B+1 := by
    have h01 : 1 ≤ j%P := by
      have hj1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ j)).mpr hJ
      have hred : j%P ≡ j [MOD B] := Nat.ModEq.of_dvd hBP' (Nat.mod_mod _ _)
      have hh : j%P ≡ 1 [MOD B] := hred.trans hj1.symm
      by_contra! h
      rw [show j%P=0 by omega] at hh
      unfold Nat.ModEq at hh
      rw [Nat.zero_mod,Nat.mod_eq_of_lt (by omega : 1 < B)] at hh
      omega
    have hd1 : B ∣ j%P-1 := by
      have hsub := hBP'.trans (Nat.dvd_sub_mod (n := P) j)
      rw [show j%P-1 = j-1-(j-j%P) by have := Nat.mod_le j P; omega]
      exact Nat.dvd_sub hJ hsub
    obtain ⟨z,hz⟩ := hd1
    have hz2 : z ≤ 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left B (show 3 ≤ z by omega)
      unfold m at hf
      omega
    interval_cases z
    · apply False.elim
      apply hnex
      apply dvd_mul_of_dvd_left
      simpa [show j%P=1 by omega] using Nat.dvd_sub_mod (n := P) j
    · omega
    · apply False.elim
      apply hnex
      apply dvd_mul_of_dvd_right
      have hsub := Nat.dvd_sub_mod (n := P) j
      have hsum : n-m = (j-j%P)+(c-1) := by have := Nat.mod_le j P; unfold m; omega
      rw [hsum] at hd
      exact (Nat.dvd_add_right hsub).mp hd
  have hJ' : B^3 ∣ (j-1)-B := by
    rw [show j-1-B=j-j%P by omega]
    exact hBP.trans (Nat.dvd_sub_mod (n := P) j)
  have hjB : B ≤ j-1 := by have := Nat.mod_le j P; omega
  have hcB : B ≤ c-1 := by omega
  have hc' : B^3 ∣ (c-1)-B := by
    rw [show c-1-B=(n-m)-(j-1-B) by unfold m; omega]
    exact Nat.dvd_sub hb3 hJ'
  have hjm : j-1 ≡ B [MOD B^3] := ((Nat.modEq_iff_dvd' hjB).mpr hJ').symm
  have hcm : c-1 ≡ B [MOD B^3] := ((Nat.modEq_iff_dvd' hcB).mpr hc').symm
  have hm4 : (n-1)*(n-m) ≡ 2*B^3 [MOD B^4] := by
    have h := (hjm.mul hcm).mul_left' B
    rw [← pow_succ',show B*(B*B)=B^3 by ring] at h
    rw [ht,mul_assoc]
    exact h.mul_left 2
  have hc4 : (n-1)*(n-m) ≡ n-m [MOD B^4] := by
    symm
    apply (Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left _ (by omega : 0 < n-1))).mpr
    rw [show (n-1)*(n-m)-(n-m)=(n-2)*(n-m) by
      rw [← Nat.sub_one_mul,show n-1-1=n-2 by omega]]
    rw [pow_succ']
    exact Nat.mul_dvd_mul hM hb3
  constructor
  · have hr := (hc4.symm.trans hm4).add_left m
    rw [Nat.add_sub_of_le hm.le] at hr
    exact hr
  · have hr := hjm.add_right 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hr
    exact hr

end Erdos699I3.Label
