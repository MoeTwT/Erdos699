module

public import Erdos699.EightSpanCrossInterp
public import Erdos699.EightSpanCrossLower
public import Erdos699.EightThreeSpan
import all Erdos699.EightThreeSpan
import all Erdos699.EightShortBand
import all Erdos699.EightAdaptiveGap

/-! # A uniform ten-power upper bound for rows from different families -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan
open Slots Nine Abs Polynomial Adaptive Three

set_option maxHeartbeats 1600000
set_option Elab.async false
set_option exponentiation.threshold 1000000

private def lookupOrder (K : Quad) (l : ℕ) : ℕ :=
  if l = 2 then K.a else if l = 3 then K.b else if l = 5 then K.c else K.d

private theorem lower_order {u v : Mark} {R l : ℕ} : R ≤ lookupOrder (Three.orders R u v) l := by
  unfold lookupOrder Three.orders
  split_ifs <;> simp only <;> omega

private theorem shifted_order {u v : Mark} {R i : ℕ} (hi : i ≤ R) :
    Three.orders (R-i) u v = Quad.pack (fun l => lookupOrder (Three.orders R u v) l-i) := by
  change Three.orders (R-i) u v =
    ⟨(Three.orders R u v).a-i, (Three.orders R u v).b-i, (Three.orders R u v).c-i, (Three.orders R u v).d-i⟩
  unfold Three.orders
  congr 1 <;> simp only <;> omega

theorem Three.cross_upper {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hc : Cross (residues n 3) (residues m 3))
    (hx : Profile (crossTable (residues n 3)) (levels n))
    (hy : Profile (crossTable (residues m 3)) (levels m)) : m < n^10 := by
  by_contra! hfar
  have hn1 : 1 < n := by omega
  have hn := large hij hj hbad
  have hpos := Nat.zero_lt_of_lt hn1
  let h := Nat.log n m
  have hl : 10 ≤ h := Nat.le_log_of_pow_le hn1 hfar
  have hlm : n^h ≤ m := Nat.pow_log_le_self _ (by clear * - hik hk; omega)
  have hum : m ≤ n^(h+1) := (Nat.lt_pow_succ_log_self hn1 m).le
  obtain ⟨p,q,d,hw⟩ := Three.schedule hl
  obtain ⟨P,Q,R,u,v,hx',hy',hR,htot,hbudget⟩ := cross_plan hc hx hy hw
  let K₀ := lookupOrder (Three.orders R u v)
  have ht0 : K₀ 2 + K₀ 3 + K₀ 5 + K₀ 7 = p+p+q+q := htot
  have hp : ∀ a, primeFor a ∈ indices 8 := by decide +kernel
  let s := fun a => n % (primeFor a)^3
  have hs (a : Fin 4) : s a < 8 := (abs_position hij hj hbad (hp a)).1
  let t := fun a => m % (primeFor a)^3
  have ht (a : Fin 4) : t a < 8 := (abs_position hik hk hbad' (hp a)).1
  obtain ⟨A,B,D,hA,hB,hD,ha,hb,hd,hne,hz⟩ := Three.cross_interpolate hw K₀ ht0 s t hs ht
  apply Three.impossible hw hn hlm hA hB hD ha hb hd hne
  apply jet_dvd
  intro i hi
  have hupper := Three.height hw le_rfl hn hlm hum hi hA hB hD ha hb hd
  have hir : i ≤ R := by clear * - hl hi hR; omega
  let K := fun l : ℕ => K₀ l-i
  by_contra hnz
  have hfac (l : ℕ) (hl' : l ∈ indices 8) :
      factor n m K l ∣ (jet (form A B D m) n i).natAbs := by
    obtain ⟨a,ha'⟩ : ∃ a : Fin 4, primeFor a = l := by
      rcases four_cases hl' with rfl|rfl|rfl|rfl <;> decide +kernel
    refine jet_factor (Nat.mod_le n (l^3)) (Nat.mod_le m (l^3))
      (abs_position hij hj hbad hl').2 (abs_position hik hk hbad' hl').2 ?_
    have he : K l + i = K₀ l := Nat.sub_add_cancel (hir.trans (lower_order (u:=u) (v:=v) (l:=l)))
    rw [he]
    simpa only [s,t,ha'] using hz a
  have hprod := Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) (product_dvd hfac)
  have fh (l : ℕ) (hl' : 0 < l) := factor_min (n:=n) (m:=m) K hl'
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (fh 2 (by decide)) (fh 3 (by decide))) (fh 5 (by decide))) (fh 7 (by decide))
  rw [← mul_pow, ← mul_pow, ← mul_pow] at hh
  have hlow := cross_lower (n:=n) (m:=m) (h:=h) (d:=d) (i:=i) (r:=R-i)
    (u:=u) (v:=v) (K:=Quad.pack K) (P:=P) (Q:=Q) (X:=levels n) (Y:=levels m)
    hpos hlm hum hx' hy' (shifted_order (u:=u) (v:=v) hir) (hbudget i hi)
  simp only [levels, Quad.pack] at hlow
  have hc' := hlow.trans hh
  have hc'' := hc'.trans (Nat.pow_le_pow_left hprod 1000000)
  exact hupper.not_ge hc''

end Erdos699.Peaks.Eight.ShortSpan
