module

public import Erdos699.Eight025CubicTraceForm
public import Erdos699.Eight025CubicValue
import all Erdos699.Eight025CubicValue
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
# The height and congruence estimates for the three-row cubic
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {n j r s t u v w N : ℕ} {A B C : Tri}

theorem tr_grid_dvd (hr : r ≤ n) (hs : s ≤ j) :
    ((Nat.gcd (n-r) (j-s) : ℕ) : ℤ) ∣ test t u v A B C n j - test t u v A B C r s := by
  rw [tr_eq,tr_eq]
  let d : ℤ := Nat.gcd (n-r) (j-s)
  have hx : (r : ℤ) ≡ n [ZMOD d] := by
    rw [Int.modEq_iff_dvd, ← Int.ofNat_sub hr]
    unfold d
    exact_mod_cast Nat.gcd_dvd_left (n-r) (j-s)
  have hy : (s : ℤ) ≡ j [ZMOD d] := by
    rw [Int.modEq_iff_dvd, ← Int.ofNat_sub hs]
    unfold d
    exact_mod_cast Nat.gcd_dvd_right (n-r) (j-s)
  have same (x : ℤ) : x ≡ x [ZMOD d] := Int.ModEq.refl _
  have hp (T : Tri) : T.P s ≡ T.P j [ZMOD d] :=
    ((hy.sub (same _)).mul (hy.sub (same _))).mul (hy.sub (same _))
  have hh : H t u A B r s ≡ H t u A B n j [ZMOD d] :=
    (((same _).sub hx).mul (hp A)).add ((hx.sub (same _)).mul (hp B))
  have hd : D t u r ≡ D t u n [ZMOD d] := (hx.sub (same _)).mul (hx.sub (same _))
  exact Int.modEq_iff_dvd.mp (((same _).mul hh).add
    (hd.mul (((same _).add ((same _).mul hx)).add ((same _).mul hy))))


theorem tr_bound (ho : ordering t u v w) (ha : A.good t) (hb : B.good u) (hc : C.good v)
    (hl : 7 ≤ N) (hn : n ≤ N) (hj : j ≤ N) :
    (test t u v A B C n j).natAbs ≤ 2^50*N^3 := by
  have ht : t ≤ 7 := by unfold ordering at ho; omega
  have hu : u ≤ 7 := by unfold ordering at ho; omega
  have hv : v ≤ 7 := by unfold ordering at ho; omega
  unfold Tri.good at hc
  have hi : C.a ≤ 7 := by omega
  have hj' : C.b ≤ 7 := by omega
  have hp := mul (diff hv ht) (diff hv hu)
  have hq : (D t u 0).natAbs ≤ 7*7 :=
    mul (by omega : ((0:ℤ)-t).natAbs ≤ 7) (by omega : ((0:ℤ)-u).natAbs ≤ 7)
  have h0 : (H t u A B 0 0).natAbs ≤ 28*7^3 :=
    h_bound ht hu ha hb le_rfl (Nat.zero_le _) (Nat.zero_le _)
  have hA := h_bound ht hu ha hb le_rfl hv hi
  have hB := h_bound ht hu ha hb le_rfl hv hj'
  have hk : (trCoeff t u v A B C).K.natAbs ≤ 2^20 :=
    (mul (mul (mul hp (diff hj' hi)) (cast hv)) hq).trans (by decide)
  have hL : (trCoeff t u v A B C).L.natAbs ≤ 2^32 := by
    simp only [trCoeff, Int.natAbs_neg]
    exact (mul (mul (mul hp (diff hj' hi)) (cast hv)) h0).trans (by decide)
  have hM : (trCoeff t u v A B C).M.natAbs ≤ 2^32 :=
    (minus (mul (mul hp (diff hj' hi)) h0)
      (mul hq (minus (mul (cast hj') hA) (mul (cast hi) hB)))).trans (by decide)
  have hR : (trCoeff t u v A B C).R.natAbs ≤ 2^32 := by
    simp only [trCoeff, Int.natAbs_neg]
    exact (mul (mul hq (cast hv)) (minus hB hA)).trans (by decide)
  rw [tr_eq]
  have hL' := hL.trans (Nat.le_mul_of_pos_right _ (show 0 < N by omega))
  have hD := mul (diff hn (ht.trans hl)) (diff hn (hu.trans hl))
  have hH := h_bound ht hu ha hb hl hn hj
  apply (plus (mul hk hH)
    (mul hD (plus (plus hL' (mul hM (cast hn))) (mul hR (cast hj))))).trans
  apply le_trans _ (Nat.mul_le_mul_right (N^3) (show 2^20*28 + 3*2^32 ≤ 2^50 by decide))
  exact le_of_eq (by ring)

end Erdos699.Peaks.Eight.Cubic025
