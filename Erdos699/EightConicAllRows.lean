module

public import Erdos699.Eight025ConicForce
public import Erdos699.EightConicSieve
public import Erdos699.EightRowDetect
import all Erdos699.EightPairMass

/-!
# No two fully supported pairs on a free row set

The conic through two pairs and one additional point must vanish at
(n,j). It then passes through a second point on the third row and two
on the fourth. Rows zero and one prohibit every irreducible possibility.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Conic025
open Finset

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000

private theorem detects_conic {n j r t u v a b c d e : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : r < 8) (hn : F t u v a b c d e n j = 0) :
    ∃ s : ℕ, s ≤ r ∧ ¬ smooth (F t u v a b c d e r s) := by
  obtain ⟨s,hs,hns⟩ := row_detect hij hj hbad hr
  have hd := grid_dvd (t:=t) (u:=u) (v:=v) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e)
    (by omega : r ≤ n) (by omega : s ≤ j)
  rw [hn,zero_sub,dvd_neg] at hd
  exact ⟨s,hs,fun h => hns 20 ((Int.natAbs_dvd_natAbs.mpr hd).trans h)⟩

theorem impossible_free_order {n j t u v w : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ho : (t,u,v,w) ∈ orders)
    (ht : t < 8) (hu : u < 8) (hv : v < 8) (hw : w < 8)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v)
    (hvm : v ∉ ({n%8,n%27,n%125,n%343} : Finset ℕ))
    (hwm : w ∉ ({n%8,n%27,n%125,n%343} : Finset ℕ))
    (htp : Paid n j t) (hup : Paid n j u) : False := by
  obtain ⟨a,b,hab,hb,hpa⟩ := htp
  obtain ⟨c,d,hcd,hd,hpc⟩ := hup
  obtain ⟨e,he,_,hge⟩ := thick_other hij hj hbad hv hvm (Nat.zero_le _)
  obtain ⟨i,hi,hie,hgi⟩ := thick_other hij hj hbad hv hvm he
  obtain ⟨f,hf,_,hgf⟩ := thick_other hij hj hbad hw hwm (Nat.zero_le _)
  obtain ⟨g,hg,hgf',hgg⟩ := thick_other hij hj hbad hw hwm hf
  have hn := force hij hj ht hu hv htu htv huv hab hb hcd hd he hpa hpc hge
  have root (r s : ℕ) (hr : r < 8) (hs : s ≤ r) (hgs : 2^48 < Nat.gcd (n-r) (j-s)) :
      F t u v a b c d e r s = 0 := by
    apply root_of_large hn (grid_dvd (by omega : r ≤ n) (by omega : s ≤ j))
    exact (value_bound (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) le_rfl (by omega) (by omega)).trans_lt
        (lt_trans (by decide : 2^18*7^2 < 2^48) hgs)
  have small : (2:ℕ)^48 ≤ 2^2000 := by decide
  obtain ⟨s,hs,h0⟩ := detects_conic hij hj hbad (by decide : 0 < 8) hn
  obtain ⟨r,hr,h1⟩ := detects_conic hij hj hbad (by decide : 1 < 8) hn
  obtain rfl : s = 0 := by omega
  have h1' : ¬ (smooth (F t u v a b c d e 1 0) ∧ smooth (F t u v a b c d e 1 1)) := by
    intro h
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact h1 h.1
    exact h1 h.2
  have hff := root w f hw hf (small.trans_lt hgf)
  have hgg' := root w g hw hg (small.trans_lt hgg)
  refine sieve ho htv.symm huv.symm (by omega) (by omega) hab hb hcd hd he hn h0 h1'
    ⟨i,hi,hie,root v i hv hi (small.trans_lt hgi)⟩ ?_ hij hj ?_
  · rcases lt_or_gt_of_ne hgf' with h|h
    · exact ⟨g,f,h,hf,hgg',hff⟩
    exact ⟨f,g,h,hg,hff,hgg'⟩
  intro x hx y _
  simp only [mem_insert,mem_singleton] at hx
  exact PairMass.separated hij hj hbad ht (by omega) hu htu

end Erdos699.Peaks.Eight.Conic025
