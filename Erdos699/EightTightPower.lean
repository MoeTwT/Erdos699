module

public import Erdos699.EightLongAux
public import Erdos699.EightTightEscape
import all Erdos699.EightMultiSize
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Section estimates in degrees at most twelve -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.TightContact
open MvPolynomial Finset Multi

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 5000000000

theorem space {H : ℕ} {k b : ℕ} {P : Finset GridPt} {F : Biv} {μ : GridPt → ℕ}
    (hb : F.totalDegree ≤ b) (hb' : b ≤ 1000) (hm : ∀ p ∈ P, μ p ≤ k)
    (hrows : P.card * Multi.triangle k ≤ 16008000)
    (hgap : (H+25)*(P.card * Multi.triangle k) + 40700000*((k+1)*(∑ p ∈ P, μ p)) <
      40700000*(Multi.triangle b - Multi.triangle (b-F.totalDegree))) :
    (Multi.allowed b F).card + ∑ p ∈ P, (indices (k-μ p)).card < 2^25 ∧
    (40700000 + H + 25) * (P.card * (indices k).card) <
      40700000 * ((Multi.allowed b F).card + ∑ p ∈ P, (indices (k-μ p)).card) := by
  rw [← Multi.size] at hrows hgap
  rw [← Multi.allowed_card hb] at hgap
  have h1 := sum_le_sum (s:=P) fun p hp => Multi.losses (hm p hp)
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at h1
  have h2 : ∑ p ∈ P, (indices (k-μ p)).card ≤ P.card * (indices k).card := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun p _ => card_le_card fun e he => ?_
    exact mem_indices.mpr ((mem_indices.mp he).trans (Nat.sub_le ..))
  have h3 : (Multi.allowed b F).card ≤ 501501 := by
    rw [Multi.allowed_card hb]
    refine (Nat.sub_le _ _).trans ?_
    exact Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hb' 1)
      (Nat.add_le_add_right hb' 2))
  rw [Nat.add_assoc 40700000 H 25, Nat.add_mul]
  omega

variable {H : ℕ} {F : Biv} {P : Finset GridPt} {μ : GridPt → ℕ} {b k : ℕ}

theorem auxiliary (hh : 100 ≤ H) (hB : 3*b ≤ H) (df : F.totalDegree ≤ 15) (bf : ∀ d, (F.coeff d).natAbs ≤ 2^(H-100))
    (hp : ∀ p ∈ P, p.1 < 8 ∧ p.2 < 8)
    (hμ : ∀ p ∈ P, ∃ d ∈ (shiftAt (center p) F).support, d 0 + d 1 ≤ μ p)
    (hb : F.totalDegree ≤ b) (hb' : b ≤ 1000) (hm : ∀ p ∈ P, μ p ≤ k)
    (hrows : P.card * Multi.triangle k ≤ 16008000)
    (hgap : (H+25)*(P.card * Multi.triangle k) + 40700000*((k+1)*(∑ p ∈ P, μ p)) <
      40700000*(Multi.triangle b - Multi.triangle (b-F.totalDegree))) :
    ∃ G : Biv, G ≠ 0 ∧ G.totalDegree ≤ b ∧ (∀ d, (G.coeff d).natAbs ≤ 2^40700000) ∧
      (∀ d ∈ G.support, ¬ MonomialOrder.degLex.degree F ≤ d) ∧
      ∀ p ∈ P, ∃ U : Biv, ∀ d : Exp2, d 0 + d 1 < k+1 →
        (shiftAt (center p) G + U * shiftAt (center p) F).coeff d = 0 := by
  have ht (p : GridPt) (hq : p ∈ P) (i : Fin 2) : (center p i).natAbs ≤ 7 := by
    obtain ⟨h1,h2⟩ := hp p hq
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl <;> simp [center] <;> omega
  have hS (p : GridPt) (hq : p ∈ P) (d : Exp2) (hd : d ∈ Multi.allowed b F) (e : Exp2) :
      ((shiftAt (center p) (monomial d 1)).coeff e).natAbs ≤ 2^H := by
    have hd' := mem_indices.mp (mem_sdiff.mp hd).1
    exact (translate_monomial_le (ht p hq) d e).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 7+1) hd').trans (by
        rw [show 7+1 = 2^3 by decide,← pow_mul]
        exact Nat.pow_le_pow_right (by decide) hB))
  obtain ⟨hc,hs⟩ := space hb hb' hm hrows hgap
  obtain ⟨G,hg,hsub,hv,hjet⟩ := multi_contact_of_bits P (Multi.allowed b F) (l:=fun p => k-μ p)
    (h:=40700000) (b:=25) (k:=k) hμ (fun p hq => (Nat.sub_add_cancel (hm p hq)).le) hS
    (fun p hq => LongContact.shift_bound hh df bf _ (fun i => (ht p hq i).trans (by decide))) hc hs
  refine ⟨G,hg,?_,hv,fun _ hd => Multi.excludes (hsub hd),?_⟩
  · unfold totalDegree
    apply Finset.sup_le
    intro d hd
    rw [exp_sum]
    exact mem_indices.mp (mem_sdiff.mp (hsub hd)).1
  · intro p hq
    obtain ⟨U,hu⟩ := hjet p hq
    exact ⟨U,fun d hd => hu d (Nat.lt_succ_iff.mp hd)⟩

private theorem power_lt {a n d k h L : ℕ} (ha : 1 < a) (hn : a^h ≤ n)
    (he : d*k < h*L) : (a^d)^k < n^L := by
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hn L)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_lt_pow_right ha he

private theorem absorb {a g n b k L : ℕ} (ha : 1 < a) (hn : a^500000000 ≤ n)
    (hL : 90000 + b*1000000 ≤ L*(k+1)) (hb : g^(k+1) ≤ a^43000000*n^b) :
    g^1000000 < n^L := by
  have hn' := (pow_pos (show 0 < a by omega) 500000000).trans_le hn
  have hh : (a^43000000)^1000000 < n^90000 := by
    have hh : (a^43000000)^100 < n^9 := power_lt ha hn (by decide)
    rw [show 1000000 = 100*10000 by decide, pow_mul, show 90000 = 9*10000 by decide, pow_mul]
    exact Nat.pow_lt_pow_left hh (by decide)
  apply (Nat.pow_lt_pow_iff_left (Nat.succ_ne_zero k)).mp
  rw [← pow_mul, Nat.mul_comm 1000000, pow_mul]
  apply (Nat.pow_le_pow_left hb 1000000).trans_lt
  rw [mul_pow]
  refine (Nat.mul_lt_mul_of_pos_right hh (pow_pos (pow_pos hn' b) 1000000)).trans_le ?_
  rw [← pow_mul, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right hn' hL

private theorem overhead {a b n u : ℕ} (ha : 2 ≤ a) (hu : u ≤ 128000) :
    420^u * (a^(19+40700000)*n^b) ≤ a^43000000*n^b := by
  rw [← Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  have hh : 420^u ≤ (a^9)^u := Nat.pow_le_pow_left ((by decide : 420 ≤ 2^9).trans (Nat.pow_le_pow_left ha _)) _
  refine (Nat.mul_le_mul_right (a^(19+40700000)) hh).trans ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem product_bound {H : ℕ} {F : Biv} {P : Finset GridPt} {μ : GridPt → ℕ} {b k L n j : ℕ}
    (hn : 2^500000000 ≤ n) (hij : 8 < j) (hj : j ≤ n/2)
    (hh : 100 ≤ H) (hh' : H ≤ 4100) (hB : 3*b ≤ H)
    (ha : Prime F) (df : F.totalDegree ≤ 12) (bf : ∀ d, (F.coeff d).natAbs ≤ 2^(H-100))
    (hF : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hp : ∀ p ∈ P, p.1 < 8 ∧ p.2 < 8)
    (hμ : ∀ p ∈ P, ∃ d ∈ (shiftAt (center p) F).support, d 0 + d 1 ≤ μ p)
    (hb : F.totalDegree ≤ b) (hb' : b ≤ 1000) (hm : ∀ p ∈ P, μ p ≤ k)
    (hrows : P.card * Multi.triangle k ≤ 16008000)
    (hgap : (H+25)*(P.card * Multi.triangle k) + 40700000*((k+1)*(∑ p ∈ P, μ p)) <
      40700000*(Multi.triangle b - Multi.triangle (b-F.totalDegree)))
    (hloss : (k+1)*(P.card*P.card) ≤ 128000)
    (hL : 90000 + b*1000000 ≤ L*(k+1)) :
    (∏ p ∈ P, Nat.gcd (n-p.1) (j-p.2))^1000000 < n^L := by
  have hjn : j ≤ n := by clear hn; omega
  have hn8 : 8 ≤ n := hij.le.trans hjn
  have hn0 : 0 < n := lt_of_lt_of_le (by decide) hn8
  obtain ⟨G,hg,sg,bg,off,he⟩ := auxiliary hh hB (df.trans (by decide)) bf hp hμ hb hb' hm hrows hgap
  have hne : eval ![(n:ℤ),(j:ℤ)] G ≠ 0 := fun hG =>
    hg (Escape.standard_zero off (tight_dvd hn ha df
      (fun i => (bf i).trans (Nat.pow_le_pow_right (by decide) (by omega : H-100 ≤ 4000))) (sg.trans hb') bg hF hG))
  have hdiv (p : GridPt) (hq : p ∈ P) :
      (Nat.gcd (n-p.1) (j-p.2))^(k+1) ∣ (eval ![(n:ℤ),(j:ℤ)] G).natAbs := by
    obtain ⟨U,hu⟩ := he p hq
    exact local_dvd ((hp p hq).1.le.trans hn8) ((hp p hq).2.le.trans hij.le) hF hu
  have hd := grid_overlap_pow hn8 hij.le hp (le_refl P.card) hdiv
  have hc : (indices b).card ≤ 2^19 := by
    rw [Multi.size,Multi.triangle]
    exact (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hb' 1)
      (Nat.add_le_add_right hb' 2))).trans (by decide)
  have hv := grid_value sg bg hc hn0 hjn
  apply absorb (by decide : 1 < 2) hn hL
  exact (Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) (Int.natAbs_pos.mpr hne)) hd).trans
    ((Nat.mul_le_mul_left _ hv).trans (overhead (le_refl 2) hloss))

end Erdos699.Peaks.Eight.Quint.TightContact
