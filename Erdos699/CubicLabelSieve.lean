module

public import Erdos699.CubicMiddlePower
public import Erdos699.CubicHessian

/-!
# Periodic obstructions attached to the middle group

A finite certificate covers residue classes of the exponent. No upper
bound on that exponent or on the row is used.
-/

@[expose] public section
namespace Erdos699I3.Label

def poly (B R n : ℕ) := 3*B*(3*B-2*R)*n^2+18*B*R*n

structure Window (B R H k : ℕ) : Prop where
  row : H*2^k ≡ 2 [MOD B]
  three : R*(H*2^k) ≡ R [MOD 3]
  cube : R*(H*2^k) ≡ 2*R+6*B [MOD B^3]
  square : ∃ x, x^2+12*B*R = poly B R (H*2^k)
  special : B = 15 → R = 3 → ¬ H*2^k ≡ 32 [MOD 3125]

private theorem five_bad {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (he : 30*(j*(n-j))=(n-1)*(n-2)) : ¬n ≡ 32 [MOD 3125] := by
  intro h
  have hl := (i3_frontier hj hjn hg).2
  have hp : Nat.Prime 5 := by decide
  have h5 : 5 ∣ n-2 := by unfold Nat.ModEq at h; omega
  have hact := prime_dvd_choose_three hp (by decide : 2 ≤ 2) (by omega) h5 (Or.inl (by decide))
  have hnd : ¬ 5 ∣ n.choose j :=
    fun h => (by decide : (5:ℕ) ≠ 2) (hg 5 hp (Nat.dvd_gcd hact h))
  let k := (n-32).factorization 5
  let P := 5^k
  have hd : P ∣ n-32 := (hp.pow_dvd_iff_le_factorization (by omega : n-32 ≠ 0)).mpr le_rfl
  have hM : 3125 ∣ P :=
    Nat.pow_dvd_pow 5 (show 5 ≤ k from (hp.pow_dvd_iff_le_factorization
      (by omega : n-32 ≠ 0)).mp ((Nat.modEq_iff_dvd' (by omega : 32 ≤ n)).mp h.symm))
  have hb := Nat.le_of_dvd (by unfold P; exact pow_pos hp.pos k) hM
  have hf : j%P ≤ 32 := digit_lemma hp (by omega) (by omega) hd (by omega) hnd
  have hcases : j%P=1 ∨ j%P=31 := by
    have hlist : (List.range 33).filter
        (fun x => decide (30*(x*(32-x))%3125=31*30%3125)) = [1,31] := by decide +kernel
    have hm : j%P ∈ (List.range 33).filter
        (fun x => decide (30*(x*(32-x))%3125=31*30%3125)) := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ?_⟩
      have hjm : j%P ≡ j [MOD 3125] := Nat.ModEq.of_dvd hM (Nat.mod_mod _ _)
      have hcm : 32-j%P ≡ n-j [MOD 3125] := by
        apply Nat.ModEq.add_right_cancel hjm
        rw [Nat.sub_add_cancel hf, Nat.sub_add_cancel (by omega : j ≤ n)]
        exact h.symm
      have hc := (hjm.mul hcm).mul_left 30
      rw [he] at hc
      have h1 : n-1 ≡ 31 [MOD 3125] := by unfold Nat.ModEq at h ⊢; omega
      have h2 : n-2 ≡ 30 [MOD 3125] := by unfold Nat.ModEq at h ⊢; omega
      exact hc.trans (h1.mul h2)
    rw [hlist] at hm
    simpa using hm
  have hx : P ∣ (j-1)*(n-j-1) := by
    have hs := Nat.dvd_sub_mod (n := P) j
    rcases hcases with h|h
    · rw [h] at hs
      exact dvd_mul_of_dvd_left hs _
    · have hl' := Nat.mod_le j P
      have hsum : n-32=(j-j%P)+(n-j-1) := by omega
      rw [hsum] at hd
      exact dvd_mul_of_dvd_right ((Nat.dvd_add_right hs).mp hd) _
  have ht : (n-1)*(n-32) = 30*((j-1)*(n-j-1)) := by
    zify [show 1 ≤ j by omega,show 1 ≤ n-j by omega, show 32 ≤ n by omega,
      show j ≤ n by omega,show 2 ≤ n by omega,show 1 ≤ n by omega] at he ⊢
    linear_combination -he
  apply Nat.pow_succ_factorization_not_dvd (by omega : n-32 ≠ 0) hp
  apply ((hp.coprime_iff_not_dvd.mpr (show ¬ 5 ∣ n-1 by omega)).pow_left _).dvd_of_dvd_mul_left
  rw [ht,pow_succ,mul_comm (5^_)]
  exact Nat.mul_dvd_mul (by decide : 5 ∣ 30) hx

theorem window {n j A B R H k : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hn : n=H*2^k) (hM : (n-2)/2=A*B) (hJ : B ∣ j-1)
    (he : 3*(j*(n-j))=(n-1)*R*A) (hb : 2*R < 3*B)
    (h3 : 3 ∣ (n-1)*R) : Window B R H k := by
  have h4 := (i3_constraints hj hjn hg).1
  have ht : n-2=2*(A*B) := by omega
  have hd : B ∣ n-2 := by rw [ht]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hco : B.Coprime (n-1) := by
    apply Nat.Coprime.of_dvd_left hd
    rw [show n-1=n-2+1 by omega,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hc : B ∣ n-j-1 := by
    rw [show n-j-1=n-2-(j-1) by omega]
    exact Nat.dvd_sub hd hJ
  have hev : (n-1)*(R*A) = 3*((j-1)*(n-j-1))+(n-1)*3 := by
    zify [show 1 ≤ j by omega,show 1 ≤ n-j by omega, show j ≤ n by omega,
      show 1 ≤ n by omega] at he ⊢
    linear_combination -he
  have h0 : R*A ≡ 3 [MOD B^2] := by
    apply Nat.ModEq.cancel_left_of_coprime (hco.pow_left 2)
    rw [hev]
    have hh : B^2 ∣ 3*((j-1)*(n-j-1)) := by
      rw [sq]; exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hJ hc) _
    simpa using (Nat.modEq_zero_iff_dvd.mpr hh).add_right ((n-1)*3)
  have hmul : 6*B*(j*(n-j))=(n-1)*(n-2)*R := by rw [ht]; linear_combination 2*B*he
  constructor <;> rw [← hn]
  · exact ((Nat.modEq_iff_dvd' (by omega : 2 ≤ n)).mpr hd).symm
  · rw [Nat.sub_mul,one_mul] at h3
    rw [mul_comm R]
    exact ((Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left _ (by omega : 0 < n))).mpr h3).symm
  · have hh := ((h0.mul_left' B).mul_left 2).add_left (2*R)
    rw [← pow_succ',show 2*R+2*(B*(R*A))=R*n by
      rw [show n = 2*(A*B)+2 by omega]; ring,show 2*R+2*(B*3)=2*R+6*B by ring] at hh
    exact hh
  · refine ⟨3*B*(n-2*j),?_⟩
    unfold poly
    zify [hjn,hb.le,show j ≤ n by omega,show 1 ≤ n by omega,show 2 ≤ n by omega] at hmul ⊢
    linear_combination -6*B*hmul
  · intro hB hR
    apply five_bad hj hjn hg
    rw [hB,hR] at hmul
    nlinarith only [hmul]

theorem cycle_pow {p T : ℕ} (h : 2^T ≡ 1 [MOD p]) (k : ℕ) :
    2^k ≡ 2^(k%T) [MOD p] := by
  have ht := (h.pow (k/T)).mul_left (2^(k%T))
  rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at ht
  exact ht

def gate (B R H m a : ℕ) : Bool :=
  let n := H*2^a
  decide (n%B=2%B ∧ (R*n)%3=R%3 ∧ (R*n)%m=(2*R+6*B)%m)

theorem Window.filter {B R H k T h s m : ℕ} {L : List ℕ} (w : Window B R H k)
    (ht : k%T=h) (ht0 : 0<T) (hs : 0<s) (hb : B ∣ m) (hm : m ∣ B^3)
    (hperiod : 2^(T*s) ≡ 1 [MOD 3*m])
    (hcheck : (((List.range s).map (fun i => T*i+h)).filter (gate B R H m)) = L) :
    k%(T*s) ∈ L := by
  have hh := (cycle_pow hperiod k).symm.mul_left H
  have hc := Nat.ModEq.of_dvd (dvd_mul_left m 3) hh
  have h3 := Nat.ModEq.of_dvd (dvd_mul_right 3 m) hh
  have hm' := Nat.mod_lt k (Nat.mul_pos ht0 hs)
  rw [← hcheck]
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k%(T*s)/T,?_,?_⟩,?_⟩
  · exact List.mem_range.mpr ((Nat.div_lt_iff_lt_mul ht0).mpr (by rwa [mul_comm s T]))
  · rw [← ht,← Nat.mod_mod_of_dvd k (dvd_mul_right T s),Nat.div_add_mod]
  · exact decide_eq_true ⟨(Nat.ModEq.of_dvd hb hc).trans w.row,
      (h3.mul_left R).trans w.three,(hc.mul_left R).trans (Nat.ModEq.of_dvd hm w.cube)⟩

theorem Window.block {B R H k T a p v : ℕ} (w : Window B R H k)
    (hk : k%T=a) (hp : p.Prime) (hpow : 2^T ≡ 1 [MOD p])
    (hv : poly B R (H*2^a) ≡ v+12*B*R [MOD p]) (h0 : ¬p ∣ v)
    (hf : v^(p/2) ≡ p-1 [MOD p]) (ho : p-1=2*(p/2)) (hne : ¬ 1 ≡ p-1 [MOD p]) :
    False := by
  obtain ⟨x,hx⟩ := w.square
  have h := (cycle_pow hpow k).mul_left H
  rw [hk] at h
  have he : poly B R (H*2^k) ≡ poly B R (H*2^a) [MOD p] :=
    ((h.pow 2).mul_left (3*B*(3*B-2*R))).add (h.mul_left (18*B*R))
  rw [← hx] at he
  have hs := Nat.ModEq.add_right_cancel' (12*B*R) (he.trans hv)
  have hco : x.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    apply h0
    exact Nat.modEq_zero_iff_dvd.mp (hs.symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_pow hd (by decide : 2 ≠ 0))))
  have ht := Nat.ModEq.pow_totient hco
  rw [Nat.totient_prime hp,ho,pow_mul] at ht
  exact hne (ht.symm.trans ((hs.pow (p/2)).trans hf))

end Erdos699I3.Label
