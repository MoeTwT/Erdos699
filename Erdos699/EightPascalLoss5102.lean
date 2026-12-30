module

public import Erdos699.EightResidualSlots

/-! # The eight exact row losses in placement 5102

At offset k, divide n-k by the lcm of its gcds with j, ..., j-k.
For each prime, a loss occurs precisely when the full local prime power
sees j outside this interval of residues. Away from the four peaks the
only possible loss is a single factor of two at offset one.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Residual
open Slots Nine Finset

set_option Elab.async false
set_option maxHeartbeats 2400000

def binaryLoss (j : ℕ) := if j%4 < 2 then 1 else 2

private theorem order_lcm {f : ℕ → ℕ} {s : Finset ℕ} (p : ℕ)
    (h : ∀ u ∈ s, f u ≠ 0) :
    (s.lcm f).factorization p = s.sup (fun u => (f u).factorization p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert u s _ ih =>
    have hs : ∀ v ∈ s, f v ≠ 0 := fun v hv => h v (mem_insert_of_mem hv)
    rw [lcm_insert, lcm_eq_nat_lcm, Nat.factorization_lcm (h u (mem_insert_self _ _))
      (Finset.lcm_ne_zero_iff.mpr hs), Finsupp.sup_apply, ih hs, Finset.sup_insert]

theorem common_order {n k : ℕ} (hk : k < n) (j p : ℕ) :
    (common n j k).factorization p = shared n j k p :=
  order_lcm p fun _ _ => (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hk)).ne'

theorem row_loss_order {n k : ℕ} (hk : k < n) (j p : ℕ) :
    ((n-k) / common n j k).factorization p =
      (n-k).factorization p - shared n j k p := by
  rw [Nat.factorization_div (common_dvd n j k), Finsupp.tsub_apply, common_order hk]

private theorem shared_iff {n j k p e : ℕ} (hp : p.Prime) (hk : k < n)
    (hkj : k ≤ j) :
    e ≤ shared n j k p ↔ p^e ∣ n-k ∧ j % p^e ≤ k := by
  constructor
  · intro he
    obtain ⟨u,hu,h⟩ := exists_mem_eq_sup (range (k+1)) (by simp)
      (fun u => (Nat.gcd (n-k) (j-u)).factorization p)
    have huk := Nat.le_of_lt_succ (mem_range.mp hu)
    unfold shared at he
    rw [h] at he
    have hd := (hp.pow_dvd_iff_le_factorization
      (Nat.gcd_pos_of_pos_left (j-u) (Nat.sub_pos_of_lt hk)).ne').mpr he
    have hm : j % p^e = u % p^e :=
      ((Nat.modEq_iff_dvd' (huk.trans hkj)).mpr (hd.trans (Nat.gcd_dvd_right _ _))).symm
    exact ⟨hd.trans (Nat.gcd_dvd_left _ _), hm.trans_le ((Nat.mod_le _ _).trans huk)⟩
  · rintro ⟨hd,hu⟩
    have hf := (hp.pow_dvd_iff_le_factorization
      (Nat.gcd_pos_of_pos_left (j-j%p^e) (Nat.sub_pos_of_lt hk)).ne').mp
        (Nat.dvd_gcd hd (Nat.dvd_sub_mod j))
    exact hf.trans (le_sup (f := fun u => (Nat.gcd (n-k) (j-u)).factorization p)
      (mem_range.mpr (Nat.lt_succ_of_le hu)))

theorem prime_row_loss {n j k p : ℕ} (hp : p.Prime) (hk : k < n) (hkj : k ≤ j) :
    p ∣ (n-k) / common n j k ↔ k < j % p^((n-k).factorization p) := by
  have hd := common_dvd n j k
  have ht := Nat.sub_pos_of_lt hk
  have hpos := Nat.div_pos (Nat.le_of_dvd ht hd) (Nat.pos_of_dvd_of_pos hd ht)
  have hs := shared_iff (j:=j) (e:=(n-k).factorization p) hp hk hkj
  rw [and_iff_right (show p^((n-k).factorization p) ∣ n-k from Nat.ordProj_dvd _ _)] at hs
  rw [hp.dvd_iff_one_le_factorization hpos.ne', row_loss_order hk]
  omega

private def localLoss (n j k p : ℕ) := p^(((n-k)/common n j k).factorization p)

private theorem peak_loss {n p k : ℕ} (j : ℕ) (hp : p.Prime) (hk : k < n)
    (he : slot n p = k) : localLoss n j k p = part n j p := by
  have hl : (n-k).factorization p ≤ depth n 8 p :=
    le_sup (f := fun t => (n-t).factorization p) (mem_range.mpr (he ▸ slot_lt n p))
  have hu : depth n 8 p ≤ (n-k).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hk).ne').mp
      (show top n 8 p ∣ n-k by rw [← he]; exact slot_dvd _ _)
  rw [localLoss, row_loss_order hk, part, remainderPow, he, le_antisymm hl hu]

private theorem binary_loss {n j : ℕ} (hij : 8 < j) (hn : 8 < n) (h2 : n%8 = 5) :
    localLoss n j 1 2 = binaryLoss j := by
  have hp : Nat.Prime 2 := by decide
  have hk : 1 < n := by omega
  have hv : (n-1).factorization 2 = 2 := by
    have hlo := (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hk).ne').mp
      (by omega : 2^2 ∣ n-1)
    have hhi := mt (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hk).ne').mpr
      (by omega : ¬2^3 ∣ n-1)
    omega
  have h1 : 1 ≤ shared n j 1 2 :=
    (shared_iff hp hk (by omega)).mpr ⟨by omega, by omega⟩
  have he : 2 ≤ shared n j 1 2 ↔ j%4 < 2 := by
    rw [shared_iff hp hk (by omega)]
    change 4 ∣ n-1 ∧ j%4 ≤ 1 ↔ _
    omega
  rw [localLoss, row_loss_order hk, hv, binaryLoss]
  split
  · rw [show 2 - shared n j 1 2 = 0 by omega, pow_zero]
  rw [show 2 - shared n j 1 2 = 1 by omega, pow_one]

private theorem off_peak {n j k p : ℕ} (hp : p.Prime) (hn : 8 < n) (hk : k < 8)
    (hkj : k ≤ j) (hs : slot n p ≠ k)
    (hsmall : slot n p < p ∨ (p = 2 ∧ slot n p = 5 ∧ k ≠ 1)) :
    localLoss n j k p = 1 := by
  suffices h : ¬p ∣ (n-k) / common n j k by
    rw [localLoss, Nat.factorization_eq_zero_of_not_dvd h, pow_zero]
  intro hd
  let r := (n-k).factorization p
  have hlt := (prime_row_loss hp (by omega) hkj).mp hd
  have hq : k+1 < p^r :=
    lt_of_le_of_lt (Nat.succ_le_of_lt hlt) (Nat.mod_lt j (pow_pos hp.pos r))
  have hr : r ≠ 0 := by
    intro h
    rw [h,pow_zero] at hq
    omega
  have hpq := Nat.le_self_pow hr p
  have hdk : p^r ∣ n-k := Nat.ordProj_dvd _ _
  have hds : p^r ∣ n-slot n p :=
    (pow_dvd_pow p (show r ≤ depth n 8 p from
      le_sup (f := fun t => (n-t).factorization p) (mem_range.mpr hk))).trans (slot_dvd n p)
  have hsn := slot_lt n p
  rcases lt_or_gt_of_ne hs with h|h
  · have hh := Nat.le_of_dvd (by omega : 0 < n-slot n p-(n-k)) (Nat.dvd_sub hds hdk)
    omega
  have hh := Nat.le_of_dvd (by omega : 0 < n-k-(n-slot n p)) (Nat.dvd_sub hdk hds)
  rcases hsmall with hsmall|⟨rfl,hfive,hne⟩
  · omega
  have dh := Nat.dvd_sub ((dvd_pow_self 2 hr).trans hdk) ((dvd_pow_self 2 hr).trans hds)
  omega

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))

include hij hj hbad

private theorem four_losses {k : ℕ} (hk : k < 8) :
    (n-k)/common n j k =
      localLoss n j k 2 * (localLoss n j k 3 * (localLoss n j k 5 * localLoss n j k 7)) := by
  let x := (n-k)/common n j k
  have ht : 0 < n-k := by omega
  have hv := common_dvd n j k
  have hx : 0 < x := Nat.div_pos (Nat.le_of_dvd ht hv) (Nat.pos_of_dvd_of_pos hv ht)
  have hsub : x.primeFactors ⊆ indices 8 := by
    intro p h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hp⟩
    by_contra! h8
    have hp8 : 8 < p := lt_of_le_of_ne h8 (by rintro rfl; exact absurd hp (by decide))
    let e := (n-k).factorization p
    have hu : k < j % p^e := (prime_row_loss hp (by omega : k < n)
      (by omega : k ≤ j)).mp hd
    have he : 0 < e := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh, pow_zero, Nat.mod_one] at hu
      omega
    have hq := hp8.trans_le (Nat.le_self_pow he.ne' p)
    have hm : n % p^e = k := Eq.trans
      ((Nat.modEq_iff_dvd' (by omega : k ≤ n)).mpr
        (show p^e ∣ n-k from Nat.ordProj_dvd _ _)).symm
      (Nat.mod_eq_of_lt (by omega))
    have hleft : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit hp (by omega) he
      (by rw [hm,Nat.mod_eq_of_lt hq]; exact hk)
    exact hbad ⟨p,hp,h8,Nat.dvd_gcd hleft (E699B3.dvd_choose_of_digit hp
      (by omega) he (hm.trans_lt hu))⟩
  have hprod : x = ∏ p ∈ indices 8, p^x.factorization p := by
    refine (Nat.prod_primeFactors_pow_factorization hx.ne').trans (prod_subset hsub ?_)
    intro p _ hn
    rw [Finsupp.notMem_support_iff.mp (show p ∉ x.factorization.support from hn), pow_zero]
  rw [show indices 8 = {2,3,5,7} by decide +kernel] at hprod
  simpa [localLoss, x] using hprod

/-- Exact loss on each row, simultaneously for every j and all grid supports. -/
theorem exact_losses (hr : residues n 3 = ⟨5,1,0,2⟩) :
    (n-0) / common n j 0 = part n j 5 ∧
    (n-1) / common n j 1 = binaryLoss j * part n j 3 ∧
    (n-2) / common n j 2 = part n j 7 ∧
    (n-3) / common n j 3 = 1 ∧
    (n-4) / common n j 4 = 1 ∧
    (n-5) / common n j 5 = part n j 2 ∧
    (n-6) / common n j 6 = 1 ∧
    (n-7) / common n j 7 = 1 := by
  have hn : 8 < n := by omega
  have hs := (slot_pack hij hj hbad).trans hr
  have s2 : slot n 2 = 5 := congrArg (fun q => q.a) hs
  have s3 : slot n 3 = 1 := congrArg (fun q => q.b) hs
  have s5 : slot n 5 = 0 := congrArg (fun q => q.c) hs
  have s7 : slot n 7 = 2 := congrArg (fun q => q.d) hs
  have h2 (k : ℕ) (hk : k < 8) : localLoss n j k 2 =
      if k = 5 then part n j 2 else if k = 1 then binaryLoss j else 1 := by
    split
    · exact peak_loss j (by decide) (by omega) (by omega)
    split
    · subst k
      exact binary_loss hij hn (congrArg (fun q => q.a) hr)
    exact off_peak (by decide) hn hk (by omega) (by omega) (Or.inr ⟨rfl,s2,by omega⟩)
  have odd (p t : ℕ) (hp : p.Prime) (ht : slot n p = t) (hlt : t < p)
      (k : ℕ) (hk : k < 8) :
      localLoss n j k p = if k = t then part n j p else 1 := by
    split
    · exact peak_loss j hp (by omega) (by omega)
    exact off_peak hp hn hk (by omega) (by omega) (Or.inl (ht.trans_lt hlt))
  have h3 := odd 3 1 (by decide) s3 (by decide)
  have h5 := odd 5 0 (by decide) s5 (by decide)
  have h7 := odd 7 2 (by decide) s7 (by decide)
  have rows (k : ℕ) (hk : k < 8) :
      (n-k)/common n j k =
      (if k = 5 then part n j 2 else if k = 1 then binaryLoss j else 1) *
      ((if k = 1 then part n j 3 else 1) *
      ((if k = 0 then part n j 5 else 1) * (if k = 2 then part n j 7 else 1))) := by
    rw [four_losses hij hj hbad hk,h2 k hk,h3 k hk,h5 k hk,h7 k hk]
  exact ⟨by simpa using rows 0 (by decide), by simpa using rows 1 (by decide),
    by simpa using rows 2 (by decide), by simpa using rows 3 (by decide),
    by simpa using rows 4 (by decide), by simpa using rows 5 (by decide),
    by simpa using rows 6 (by decide), by simpa using rows 7 (by decide)⟩

end Erdos699.Peaks.Eight.Residual
