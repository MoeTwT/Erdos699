module

public import Erdos699.EightEarlyCompare
public import Erdos699.EightEarlySteps
public import Erdos699.NineLargeSound
import all Erdos699.NineLargeSound
import all Erdos699.FourteenSound

/-!
# Combining two sets of pairwise congruences

Take 72nd powers throughout. If a peak exceeds n^(51/72), each of
the other three is at most n^(33/72). Otherwise the symmetric
certificates at index nine show that at least three of the peaks
are at most n^(40/72). Both estimates give the exponent 171/72.
-/

@[expose] public section
namespace Erdos699.Peaks.EightLarge
open Finset Slots

private def size (n p : ℕ) := top n 8 p ^ 72

private theorem product (n : ℕ) :
    mass n 8 ^ 72 = size n 2 * (size n 3 * (size n 5 * size n 7)) := by
  rw [mass, show indices 8 = {2,3,5,7} by decide +kernel]
  simp only [prod_insert (by decide : (2:ℕ) ∉ ({3,5,7} : Finset ℕ)),
    prod_insert (by decide : (3:ℕ) ∉ ({5,7} : Finset ℕ)),
    prod_insert (by decide : (5:ℕ) ∉ ({7} : Finset ℕ)), prod_singleton, mul_pow, size]

private theorem raise {n a p t k : ℕ} (ha : 2^a ≤ n) (h : top n 8 p ≤ 2^t)
    (ht : t*72 ≤ a*k) : size n p ≤ n^k := by
  apply (Nat.pow_le_pow_left h 72).trans
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) ht).trans
    (by rw [pow_mul]; exact Nat.pow_le_pow_left ha _)

private def Symmetric (n : ℕ) : Prop :=
  size n 2 ≤ n^51 → size n 3 ≤ n^51 → size n 5 ≤ n^51 → size n 7 ≤ n^51 →
    mass n 8 ^ 72 ≤ n^171

private theorem symmetric {n a b : ℕ} (hc : NineLarge.Chain a b) (hn : 14 ≤ n)
    (ha : 2^a ≤ n) (hb : n < 2^b) : Symmetric n := by
  induction hc with
  | @step a b h =>
    have sub {p : ℕ} (hp : 0 < p) : top n 8 p ≤ NineCRT.peak n p := by
      apply Nat.pow_le_pow_right hp
      exact Finset.sup_le fun r hr => Finset.le_sup (f := fun t => (n-t).factorization p)
        (Finset.range_mono (by decide : 8 ≤ 14) hr)
    have bound {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (ht : NineLarge.test a b p q = true) :
        size n p ≤ n^40 ∨ size n q ≤ n^40 := by
      have hm : (5*a/9)*72 ≤ a*40 := by omega
      unfold NineLarge.test at ht
      rcases FourteenCRT.pair_sound hn hb ht with h | h
      · exact .inl (raise ha ((sub hp).trans h) hm)
      · exact .inr (raise ha ((sub hq).trans h) hm)
    simp only [NineLarge.ok, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h32,h52⟩,h72⟩,h53⟩,h73⟩,h75⟩ := h
    intro h2 h3 h5 h7
    rw [product]
    exact (NineLarge.four h2 h3 h5 h7 (bound (by decide) (by decide) h32)
      (bound (by decide) (by decide) h52) (bound (by decide) (by decide) h72)
      (bound (by decide) (by decide) h53) (bound (by decide) (by decide) h73)
      (bound (by decide) (by decide) h75)).trans_eq (by rw [← pow_mul, ← pow_add])
  | @join x y z _ _ h₁ h₂ =>
    rcases lt_or_ge n (2^y) with hy | hy
    · exact h₁ ha hy
    · exact h₂ hy hb

private theorem directed_sound {n t s b p q e f : ℕ} (hn : 8 ≤ n) (hb : n < 2^b)
    (hc : directed t s b p q e f = true) : top n 8 p ≤ 2^t ∨ top n 8 q ≤ 2^s := by
  simp only [directed, Bool.and_eq_true, FourteenCRT.bp_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨hp,hq,hpe,hqf,hx,hy,hz⟩,h⟩ := hc
  by_contra! hbig
  obtain ⟨r,hr,h1⟩ := locate (by decide : 1 ≤ 8) n p
  obtain ⟨u,hu,h2⟩ := locate (by decide : 1 ≤ 8) n q
  have hX := (EightCRT.forced hp (hpe.trans_lt hbig.1)).trans h1
  have hY := (EightCRT.forced hq (hqf.trans_lt hbig.2)).trans h2
  have hlow := FourteenCRT.quotient hz hy h hX hY (by omega) (by omega) (by omega)
  apply (not_le_of_gt hb)
  calc
    _ ≤ 2^(t-1+(b-(t-1))) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ p^(e+1)*2^(b-(t-1)) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hx
    _ ≤ n-r := hlow
    _ ≤ n := Nat.sub_le _ _

private theorem ordered {n a b : ℕ} (hc : Chain a b) (hn : 8 ≤ n)
    (ha : 2^a ≤ n) (hb : n < 2^b) (hs : Symmetric n) : mass n 8 ^ 72 ≤ n^171 := by
  induction hc with
  | @step a b h =>
    have bound {p q : ℕ} (ht : test a b p q = true) (hp : ¬ size n p ≤ n^51) :
        size n q ≤ n^33 := by
      unfold test at ht
      rcases directed_sound hn hb ht with h | h
      · exact (hp (raise ha h (by omega))).elim
      · exact raise ha h (by omega)
    have broad {p q r s : ℕ} (hq : size n q ≤ n^33) (hr : size n r ≤ n^33)
        (hs : size n s ≤ n^33) : size n p * (size n q * (size n r * size n s)) ≤ n^171 :=
      (Nat.mul_le_mul (Nat.pow_le_pow_left (EightCRT.peak_le hn p) 72)
        (Nat.mul_le_mul hq (Nat.mul_le_mul hr hs))).trans_eq (by simp only [← pow_add])
    simp only [ok, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h23,h25⟩,h27⟩,h32⟩,h35⟩,h37⟩,h52⟩,h53⟩,h57⟩,h72⟩,h73⟩,h75⟩ := h
    by_cases h2 : size n 2 ≤ n^51
    · by_cases h3 : size n 3 ≤ n^51
      · by_cases h5 : size n 5 ≤ n^51
        · by_cases h7 : size n 7 ≤ n^51
          · exact hs h2 h3 h5 h7
          · rw [product]
            exact (show _ = size n 7 * (size n 2 * (size n 3 * size n 5)) by ac_rfl).trans_le
              (broad (bound h72 h7) (bound h73 h7) (bound h75 h7))
        · rw [product]
          exact (show _ = size n 5 * (size n 2 * (size n 3 * size n 7)) by ac_rfl).trans_le
            (broad (bound h52 h5) (bound h53 h5) (bound h57 h5))
      · rw [product, mul_left_comm]
        exact broad (bound h32 h3) (bound h35 h3) (bound h37 h3)
    · rw [product]
      exact broad (bound h23 h2) (bound h25 h2) (bound h27 h2)
  | @join x y z _ _ h₁ h₂ =>
    rcases lt_or_ge n (2^y) with hy | hy
    · exact h₁ ha hy
    · exact h₂ hy hb

theorem bound {n a b c d : ℕ} (hs : NineLarge.Chain a b) (ho : Chain c d)
    (hn : 14 ≤ n) (ha : 2^a ≤ n) (hb : n < 2^b) (hc : 2^c ≤ n) (hd : n < 2^d) :
    mass n 8 ^ 8 ≤ 2^17 * n^19 := by
  have h := ordered ho (by omega) hc hd (symmetric hs hn ha hb)
  apply le_trans _ (Nat.le_mul_of_pos_left (n^19) (by decide : 0 < 2^17))
  apply (Nat.pow_le_pow_iff_left (by decide : (9 : ℕ) ≠ 0)).mp
  rw [← pow_mul, ← pow_mul]
  exact h

theorem bound_same {n a b d : ℕ} (hs : NineLarge.Chain a b) (ho : Chain a d)
    (hn : 14 ≤ n) (ha : 2^a ≤ n) (hd : n < 2^d) (he : d ≤ b) :
    mass n 8 ^ 8 ≤ 2^17 * n^19 :=
  bound hs ho hn ha (hd.trans_le (Nat.pow_le_pow_right (by decide) he)) ha hd

end Erdos699.Peaks.EightLarge
