module

public import Erdos699.EightJetJoint76
public import Erdos699.EightDecicRoot
import Mathlib.Tactic.FinCases

/-! # An integral witness with different orders at all 36 grid points

The two leading forms are coprime modulo 13. Lifting both members of
the kernel ensures that at least one has nonzero value at (n,j).
The orders below leave room for two axis products and five lines.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LiftDigit.Joint76
open MvPolynomial Erdos699.JetCover.LineReduction
open Quint (grid_value indices_card eval_dvd_jet)
open Erdos699.JetCover.LineReduction.Joint76

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1100000000

local instance : Fact (Nat.Prime 13) := ⟨modulus⟩

def jet (t s : ℕ) : ℕ :=
  [15,11,10,10,3,11,22,16,14,23,12,16,11,16,14,0,10,5,
   3,11,1,0,10,19,12,20,11,1,0,5,15,17,17,16,6,0].getD (t*(t+1)/2+s) 0

private theorem locate :
    ∀ t ∈ Finset.range 8, ∀ s ∈ Finset.range (t+1),
      ∃ i : Fin sample.length,
        coords sample i 0 = t ∧ coords sample i 1 = s ∧ Erdos699.JetCover.LineReduction.orders sample i = jet t s := by
  decide +kernel

theorem witness {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^1100000000 ≤ n) :
    ∃ G : ℕ, 0 < G ∧ G ≤ 2^2000013 * n^76 ∧
      ∀ t s : ℕ, t < 8 → s ≤ t → Nat.gcd (n-t) (j-s) ^ jet t s ∣ G := by
  have hsub : j ≤ n := hj.trans (Nat.div_le_self _ _)
  have ha := (checkSites_sound (S:=sample) (by decide +kernel)).1
  obtain ⟨F,df,bf,hz,hm⟩ := Quint.TopPair.exists_nonzero (p:=13) (k:=76)
    (by decide) (by decide) (by decide) hsub hn (coords sample) (Erdos699.JetCover.LineReduction.orders sample) ha onto
    (fits_sound first_degree) (Batch.columns_table (S:=sample) Batch.P13.valid first first_vanish)
    (fits_sound second_degree) (Batch.columns_table (S:=sample) Batch.P13.valid second second_vanish)
    coprime
  refine ⟨(eval ![(n:ℤ),(j:ℤ)] F).natAbs, Int.natAbs_pos.mpr hz, ?_, ?_⟩
  · exact grid_value df bf (L:=13) (by rw [indices_card]; decide +kernel) (lt_of_lt_of_le (Nat.zero_lt_of_lt hij) hsub) hsub
  intro t s ht hs
  obtain ⟨i,hi,hj',ho⟩ := locate t (Finset.mem_range.mpr ht) s
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))
  have he : (fun z => (coords sample i z : ℤ)) = ![(t:ℤ),(s:ℤ)] := by
    funext z
    fin_cases z
    · exact congrArg (fun x : ℕ => (x : ℤ)) hi
    · exact congrArg (fun x : ℕ => (x : ℤ)) hj'
  have h := hm i
  rw [ho,he] at h
  exact eval_dvd_jet ((ht.trans hij).le.trans hsub) (hs.trans (ht.trans hij).le) h

end Erdos699.Peaks.Eight.LiftDigit.Joint76
