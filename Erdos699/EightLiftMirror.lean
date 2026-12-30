module

public import Erdos699.EightLiftForced
import all Erdos699.EightJoint76
import Mathlib.Tactic.FinCases

/-! # Evaluating the degree 76 system at the other column

The original column can stay in the lower half throughout the comparison.
Only the interpolation is evaluated at n-j. Reflection exchanges s and t-s,
and it interchanges the two axis weights and the two noncentral slopes.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit.Joint76
open Finset Slots Residual
open MvPolynomial Erdos699.JetCover.LineReduction
open Quint (grid_value indices_card eval_dvd_jet)
open Erdos699.JetCover.LineReduction.Joint76
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1100000000

local instance : Fact (Nat.Prime 13) := ⟨modulus⟩

def mirror (l : ℕ) := slope (14-l)

def reflectedOrder (t s : ℕ) := jet t (t-s)

theorem reflected_triangle :
    ∀ t ∈ range 8, ∀ s ∈ range (t+1),
      row t ≤ targetOrder right left mirror t s + reflectedOrder t s := by
  decide +kernel

theorem reflected_stock {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) :
    frame n j right left mirror ≤ n^165 :=
  frame_le (A:=71) (B:=76) (D:=18) hij hj
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
include hij hj

theorem reflected_witness (hn : 2^1100000000 ≤ n) :
    ∃ G : ℕ, 0 < G ∧ G ≤ 2^2000013 * n^76 ∧
      ∀ t s : ℕ, t < 8 → s ≤ t → Nat.gcd (n-t) (j-s) ^ reflectedOrder t s ∣ G := by
  have hsub : n-j ≤ n := Nat.sub_le _ _
  have hlarge : 8 < n-j := by clear hn; omega
  have ha := (checkSites_sound (S:=sample) (by decide +kernel)).1
  obtain ⟨F,df,bf,hz,hm⟩ := Quint.TopPair.exists_nonzero (p:=13) (k:=76)
    (by decide) (by decide) (by decide) hsub hn (coords sample)
    (Erdos699.JetCover.LineReduction.orders sample) ha onto
    (fits_sound first_degree) (Batch.columns_table (S:=sample) Batch.P13.valid first first_vanish)
    (fits_sound second_degree) (Batch.columns_table (S:=sample) Batch.P13.valid second second_vanish)
    coprime
  refine ⟨(eval ![(n:ℤ),((n-j:ℕ):ℤ)] F).natAbs, Int.natAbs_pos.mpr hz, ?_, ?_⟩
  · exact grid_value df bf (L:=13) (by rw [indices_card]; decide +kernel)
      (lt_of_lt_of_le (Nat.zero_lt_of_lt hlarge) hsub) hsub
  intro t s ht hs
  have hu := Nat.sub_le t s
  obtain ⟨i,hi,hj',ho⟩ := locate t (Finset.mem_range.mpr ht) (t-s)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hu))
  have he : (fun z => (coords sample i z : ℤ)) = ![(t:ℤ),((t-s:ℕ):ℤ)] := by
    funext z
    fin_cases z
    · exact congrArg (fun x : ℕ => (x : ℤ)) hi
    · exact congrArg (fun x : ℕ => (x : ℤ)) hj'
  have h := hm i
  rw [ho,he] at h
  have hc : Nat.gcd (n-t) (j-s) ∣ Nat.gcd (n-t) (n-j-(t-s)) := by
    rw [show n-j-(t-s) = n-t-(j-s) by clear * - hij hj ht hs; omega]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  exact (pow_dvd_pow_of_dvd hc _).trans
    (eval_dvd_jet ((ht.trans hlarge).le.trans hsub) (hu.trans (ht.trans hlarge).le) h)

end Erdos699.Peaks.Eight.LiftDigit.Joint76
