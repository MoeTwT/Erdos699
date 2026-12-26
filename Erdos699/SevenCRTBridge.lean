module

public import Erdos699.SevenCRTQuotient
public import Mathlib.Data.Nat.ModEq

/-!
# A lower bound from a representative of three residue classes
-/

@[expose] public section
namespace Erdos699.Seven.LargeCRT

private theorem bp_eq (p e : ℕ) : blockPow p e = p^e := by
  unfold blockPow square
  simp only [← pow_add]
  congr 1
  omega

theorem quotient_lower {b e f g q n : ℕ} (h : test021 b e f g q = true)
    (hn : 2 ≤ n) (h₂ : 2^e ∣ n) (h₃ : 3^g ∣ n-2) (h₅ : 5^f ∣ n-1) :
    2^b ≤ n := by
  simp only [test021, bp_eq, decide_eq_true_eq] at h
  obtain ⟨hq,hb,hx,hy⟩ := h
  have hx' : q*2^e ≡ 1 [MOD 5^f] := by
    conv => rhs; rw [← hx]
    exact (Nat.mod_modEq _ _).symm
  have hy' : q*2^e ≡ 2 [MOD 3^g] := by
    conv => rhs; rw [← hy]
    exact (Nat.mod_modEq _ _).symm
  have hx'' : q*2^e ≡ n [MOD 5^f] := hx'.trans ((Nat.modEq_iff_dvd' (by omega)).mpr h₅)
  have hy'' : q*2^e ≡ n [MOD 3^g] := hy'.trans ((Nat.modEq_iff_dvd' hn).mpr h₃)
  have hz : q*2^e ≡ n [MOD 2^e] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr h₂).symm
  have hxy := (Nat.modEq_and_modEq_iff_modEq_mul
    ((by decide : Nat.Coprime 5 3).pow f g)).mp ⟨hx'',hy''⟩
  have hco : Nat.Coprime (5^f * 3^g) (2^e) :=
    ((by decide : Nat.Coprime 5 2).pow f e).mul_left ((by decide : Nat.Coprime 3 2).pow g e)
  have hv := (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨hxy,hz⟩
  rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hq (Nat.pow_pos (by decide)))] at hv
  exact hb.trans (hv.trans_le (Nat.mod_le _ _))

end Erdos699.Seven.LargeCRT
