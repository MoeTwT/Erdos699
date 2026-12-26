module

public import Erdos699.SevenAP012
public import Erdos699.SevenJoint
public import Erdos699.SevenJetCaps58
public import Erdos699.SevenRatioFive

/-!
# Concentration at the power of 5 for offsets (2,1,0)

Reversing the endpoints preserves the product n*(n-2) used in the joint
estimates. One additional ordinary comparison, between 5 and 3, prevents
a large middle level. The lower bound on the weighted sum then gives
strict gaps between the level at 5 and each of the other two levels.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots Peaks.CapTree

set_option exponentiation.threshold 7000000
set_option maxHeartbeats 3000000

private def row210 : Ten.Row :=
  ⟨5, 3, 4, 7, 4375, 4374, 1, 625, 2187, 8, 12, 11, 16951, 9148,
   6534269246609699232639472309914437384,
   606680118514265114366206570749088364538112681768883461947240444413816698845095037903617393197374041816715856863894878249,
   126910911859329458158039084695205683194233735591738325946393744135646654294515855318,
   111, 1, 1535, 2, 1930, 3⟩

private theorem row210_ok : Ten.ok row210 = true := by decide +kernel

private theorem left210 {a b c : ℕ} (ha : a ≤ 2400) (hw : 405568 ≤ 59*a + 78*b + 95*c)
    (h0 : a ≤ 1789 ∨ c ≤ 1780) (h1 : a ≤ 1989 ∨ c ≤ 1749)
    (h2 : a ≤ 2159 ∨ c ≤ 1568) (h3 : a ≤ 1804 ∨ b ≤ 1430)
    (h4 : a ≤ 1741 ∨ b ≤ 1583 ∨ c ≤ 1159) (h5 : b ≤ 1718 ∨ a ≤ 1612) :
    a ≤ 1789 := by omega

private theorem middle210 {a b c : ℕ} (hb : b ≤ 2400) (hw : 405568 ≤ 59*a + 78*b + 95*c)
    (h0 : c ≤ 1273 ∨ b ≤ 2105) (h1 : c ≤ 1537 ∨ b ≤ 1933)
    (h2 : c ≤ 1671 ∨ b ≤ 1819) (h3 : c ≤ 1769 ∨ b ≤ 1761)
    (h4 : b ≤ 1718 ∨ a ≤ 1612) :
    b ≤ 1761 := by omega

private theorem gaps210 {a b c : ℕ} (ha : a ≤ 1789) (hb : b ≤ 1761)
    (hw : 405568 ≤ 59*a + 78*b + 95*c)
    (h0 : b ≤ 1718 ∨ a ≤ 1612) (h1 : b ≤ 1663 ∨ a ≤ 1692 ∨ c ≤ 983)
    (h2 : b ≤ 1605 ∨ a ≤ 1730 ∨ c ≤ 1176) (h3 : a ≤ 1741 ∨ b ≤ 1583 ∨ c ≤ 1159)
    (h4 : b ≤ 1528 ∨ a ≤ 1763 ∨ c ≤ 1120) :
    1808 ≤ c ∧ a + 100 ≤ c ∧ b + 62 ≤ c ∧ a + b ≤ 3410 := by
  by_cases h : a ≤ 1612
  · omega
  by_cases i : a ≤ 1692
  · omega
  by_cases j : a ≤ 1730
  · omega
  by_cases k : a ≤ 1741
  · omega
  by_cases l : a ≤ 1763
  · omega
  omega

theorem levels210 {n : ℕ} (hn : 2^524288 ≤ n)
    (h2 : top n 7 2 ∣ n-2) (h3 : top n 7 3 ∣ n-1) (h5 : top n 7 5 ∣ n)
    (hjoint : Joint n) (hmid : n % 9 = 1)
    (hw : 405568 ≤ 59 * Ten.level n 7 2 + 78 * Ten.level n 7 3 + 95 * Ten.level n 7 5) :
    Ten.level n 7 2 ≤ 1789 ∧ Ten.level n 7 3 ≤ 1761 ∧
    1808 ≤ Ten.level n 7 5 ∧ Ten.level n 7 2 + 100 ≤ Ten.level n 7 5 ∧
    Ten.level n 7 3 + 62 ≤ Ten.level n 7 5 ∧ Ten.level n 7 2 + Ten.level n 7 3 ≤ 3410 := by
  have hn7 : 7 ≤ n := by omega
  have ht (p : ℕ) := Ten.level_max (by decide : 1 ≤ 7) hn7 p
  have he (k : ℕ) (hk : k < jetRows58.length) :
      holds (Ten.level n 7) (Ten.edge jetRows58[k]) :=
    Ten.edge_sound (by decide) hn _ (List.all_eq_true.mp jet_rows58_ok _ (List.getElem_mem hk))
  obtain ⟨_,_,hc,_,hj,_⟩ := hjoint
  obtain ⟨e0,_,e1⟩ := hj hmid
  have hp : top n 7 2 * top n 7 5 ∣ n*(n-2) := by
    rw [Nat.mul_comm n]
    exact mul_dvd_mul h2 h5
  have ea : Ten.level n 7 3 ≤ 1718 ∨ Ten.level n 7 2 ≤ 1612 := by
    have h := AP.joint012a.bound hn h3 hp AP.joint012a_ok
    change Ten.level n 7 3 ≤ 1718 ∨ Ten.level n 7 2 ≤ 1612 ∨ Ten.level n 7 5 ≤ 936 at h
    exact h.imp_right (fun g => g.resolve_right (by omega))
  have ha := left210 (ht 2) hw (he 13 (by decide)) (he 14 (by decide)) (he 19 (by decide))
    e1 e0 ea
  have hb := middle210 (ht 3) hw (he 23 (by decide))
    (Ten.edge_sound (by decide : 7 ≤ 34) hn row210 row210_ok) (ratio53c hn)
    (he 27 (by decide)) ea
  exact ⟨ha, hb, gaps210 ha hb hw ea
    (AP.joint012b.bound hn h3 hp AP.joint012b_ok)
    (AP.joint012c.bound hn h3 hp AP.joint012c_ok) e0
    (AP.joint012h.bound hn h3 hp AP.joint012h_ok)⟩

end Erdos699.Seven
