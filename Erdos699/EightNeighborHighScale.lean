module

public import Erdos699.EightNeighborHighRank
import all Erdos699.EightNeighborCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Consecutive-pole estimates at height 1,100,000,000

Reuse the factorial and tangent-line certificates at the larger lower
bound on the scale. The start and overhead change, while the weights,
nodes, Hankel minor size per scale and supporting tangents stay fixed.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors.HighScale
open Real Polynomial Nine FourPoint Erdos699.Seven.Analytic
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 2000000000
set_option Elab.async false

private theorem rescale {g : Frame} {p : LinePlan} {r u : ℕ} (hp : Valid g p)
    (hr : 0 < r) (hu : 1 ≤ u) (hc : 100 * (p.H+51) + r ≤ u*r) :
    Valid g {p with start := r, fee := u} :=
  ⟨hp.inj, hp.rhoEq, hp.rhoPos, hp.qPos, hp.rPos, hp.sPos,
    hp.absBound, hp.gap, hp.poleGap, hp.decay, hp.order, hp.upper, hp.kPos,
    hr, hp.height, hu, hc, hp.weights, hp.gap₀, hp.gap₁, hp.support⟩

open Real57Second in
private theorem arch57 : ArchBound f57 2345 2979 4676 288 28695 26571 (-416549) := by
  have hv : Valid f57 {plan with start := 26571, fee := 110} :=
    rescale valid (by decide) (by decide) (by decide)
  have hA : Budget {plan with start := 26571, fee := 110} (-416549) := by
    norm_num [Budget, LinePlan.μ, plan]
  exact @arch_of_valid _ _ _ hv hA (by decide) (by decide) (by decide)

open Real35Third in
private theorem arch35 : ArchBound f35 2629 2837 4534 160 59787 12752 (-1702582) := by
  have hv : Valid f35 {plan with start := 12752, fee := 471} :=
    rescale valid (by decide) (by decide) (by decide)
  have hA : Budget {plan with start := 12752, fee := 471} (-1702582) := by
    norm_num [Budget, LinePlan.μ, plan]
  exact @arch_of_valid _ _ _ hv hA (by decide) (by decide) (by decide)

private theorem large_scale_choice {n r h : ℕ} (hn : 2^1100000000 ≤ n) (hh : 0 < h)
    (hs : r*h ≤ 762461898) :
    ∃ R : ℕ, r ≤ R ∧ (h:ℝ)*R ≤ log n ∧ log n < (h:ℝ)*((R:ℝ)+1) := by
  have hb : (2:ℝ)^1100000000 ≤ n := by
    have he := Nat.cast_le (α:=ℝ) |>.2 hn
    rwa [Nat.cast_pow,Nat.cast_ofNat] at he
  have hl := log_le_log (by positivity) hb
  rw [log_pow, Nat.cast_ofNat] at hl
  have hd : 0 < (h:ℝ) := by positivity
  have hr : (r:ℝ) * h ≤ 762461898 := by exact_mod_cast hs
  have hz : (r:ℝ) ≤ log n / h := by
    rw [le_div_iff₀ hd]
    linarith only [hr,hl,Six2061.log_two_bounds.1]
  let R := ⌊log n / h⌋₊
  have hu : log n / h < (R:ℝ)+1 := Nat.lt_floor_add_one _
  have hv : (R:ℝ) ≤ log n / h := Nat.floor_le ((Nat.cast_nonneg _).trans hz)
  rw [le_div_iff₀ hd,mul_comm] at hv
  rw [div_lt_iff₀ hd,mul_comm] at hu
  exact ⟨R,Nat.le_floor hz,hv,hu⟩

theorem large_price_lower35 {n : ℕ} {w : Quad} {x y z k H r B C : ℕ} {A : ℤ}
    (hrank : PairRank x y z 0 k r B) (harch : ArchBound f35 x y z k H r A)
    (hb : (C:ℤ)+A ≤ B) (hh : 0 < H) (hr : 0 < r) (hs : r*H ≤ 762461898)
    (hk : 0 < k) (hx : k < x) (hy : k < y) (hz : k < z)
    (hn : 2^1100000000 ≤ n) (hin : JointSlots.Input n w) :
    C*10000000 ≤ price35 (x+y) (x+z) k H (levels n).b (levels n).c := by
  obtain ⟨R,hR,hl,hu⟩ := large_scale_choice hn hh hs
  have hR₀ := lt_of_lt_of_le hr hR
  let m : Fin 4 → ℕ := ![x*R,y*R,z*R,0]
  obtain ⟨P,hp⟩ := some_target f35 n w.b w m
  obtain ⟨e,hq,hsupp,hnum⟩ := ranked_minor (f:=f35) (b:=w.b) hrank hR hR₀ hin hx hz hp
  have hc : target n w.b w 0 = 0 := by simp [target,shifts]
  have hnat := (by decide : 2 ≤ 14).trans hin.hn14
  have hreal := harch (a:=w.b) (b:=w.c) (c:=target n w.b w) (m:=m) e hnat hR hu
    hin.small.2.1 hin.small.2.2.1 hc rfl rfl rfl rfl rfl rfl hp hq
  have hm : 0 < m 0 := Nat.mul_pos (lt_trans hk hx) hR₀
  have hden := denominator_price35 (x:=x) (y:=y) (z:=z) (m:=m) (col:=e)
    hin hk hR₀ hl hm rfl rfl rfl rfl (by omega) (by omega) hp hq hsupp
  exact combine hk hR₀ hq hb hnum hreal hden

theorem large_price_lower57 {n : ℕ} {w : Quad} {x y z k H r B C : ℕ} {A : ℤ}
    (hrank : PairRank x y z 0 k r B) (harch : ArchBound f57 x y z k H r A)
    (hb : (C:ℤ)+A ≤ B) (hh : 0 < H) (hr : 0 < r) (hs : r*H ≤ 762461898)
    (hk : 0 < k) (hx : k < x) (hy : k < y) (hz : k < z)
    (hn : 2^1100000000 ≤ n) (hin : JointSlots.Input n w) :
    C*10000000 ≤ price57 (x+y) (x+z) k H (levels n).d (levels n).c := by
  obtain ⟨R,hR,hl,hu⟩ := large_scale_choice hn hh hs
  have hR₀ := lt_of_lt_of_le hr hR
  let m : Fin 4 → ℕ := ![x*R,y*R,z*R,0]
  obtain ⟨P,hp⟩ := some_target f57 n w.d w m
  obtain ⟨e,hq,hsupp,hnum⟩ := ranked_minor (f:=f57) (b:=w.d) hrank hR hR₀ hin hx hz hp
  have hc : target n w.d w 0 = 0 := by simp [target,shifts]
  have hnat := (by decide : 2 ≤ 14).trans hin.hn14
  have hreal := harch (a:=w.d) (b:=w.c) (c:=target n w.d w) (m:=m) e hnat hR hu
    hin.small.2.2.2 hin.small.2.2.1 hc rfl rfl rfl rfl rfl rfl hp hq
  have hm : 0 < m 0 := Nat.mul_pos (lt_trans hk hx) hR₀
  have hden := denominator_price57 (x:=x) (y:=y) (z:=z) (m:=m) (col:=e)
    hin hk hR₀ hl hm rfl rfl rfl rfl (by omega) (by omega) hp hq hsupp
  exact combine hk hR₀ hq hb hnum hreal hden


theorem high57 {n : ℕ} {w : Quad}
    (hn : 2^1100000000 ≤ n) (hin : JointSlots.Input n w) :
    4982750000000 ≤ price57 5324 7021 288 28695 (levels n).d (levels n).c := by
  have ht : PairRank 2345 2979 4676 0 288 26571 81726 := permute_rank rank57 le_rfl
  exact large_price_lower57 (n:=n) (w:=w) (x:=2345) (y:=2979) (z:=4676) (k:=288)
    (H:=28695) (r:=26571) (A:=-416549) (B:=81726) (C:=498275) ht arch57 (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hn hin

theorem high35 {n : ℕ} {w : Quad}
    (hn : 2^1100000000 ≤ n) (hin : JointSlots.Input n w) :
    18065690000000 ≤ price35 5466 7163 160 59787 (levels n).b (levels n).c := by
  exact large_price_lower35 (n:=n) (w:=w) (x:=2629) (y:=2837) (z:=4534) (k:=160)
    (H:=59787) (r:=12752) (A:=-1702582) (B:=103987) (C:=1806569) rank35 arch35 (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hn hin

theorem corner {n : ℕ} {w : Quad}
    (hn : 2^1100000000 ≤ n) (hin : JointSlots.Input n w) :
    (levels n).c < 771214 ∨ ((levels n).d < 684724 ∧ (levels n).b < 670719) := by
  by_cases hc : (levels n).c < 771214
  · exact .inl hc
  refine .inr ⟨?_,?_⟩
  · by_contra! hd
    have h := (high57 hn hin).trans (price57_anti (by decide) hd (le_of_not_gt hc))
    exact (by decide +kernel : ¬4982750000000 ≤ price57 5324 7021 288 28695 684724 771214) h
  · by_contra! hb
    have h := (high35 hn hin).trans (price35_anti (by decide) hb (le_of_not_gt hc))
    exact (by decide +kernel : ¬18065690000000 ≤ price35 5466 7163 160 59787 670719 771214) h

open Slots PeakBoundary in
theorem corner5102 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    (levels n).c < 771214 ∨ ((levels n).d < 684724 ∧ (levels n).b < 670719) := by
  choose pos ht hd using fun p => Slots.locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  exact corner (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr)))
    (JointSlots.input hij hj hbad he (hd 2) (hd 3) (hd 5) (hd 7))

end Erdos699.Peaks.Eight.Hk.Neighbors.HighScale
