module

public import Erdos699.EightNeighborDen
public import Erdos699.EightFourLocalScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integer level inequalities for the two consecutive-pole triples

The archimedean estimate and the good-prime rank estimate have independent
certificates. Given both, all finite-place costs apply to the same minor.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors
open Real Polynomial Nine FourPoint
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

def ArchBound (f : Frame) (x y z k H start : ℕ) (A : ℤ) : Prop :=
  ∀ {n R a b : ℕ} {m : Fin 4 → ℕ} {c : Fin 4 → ℚ} {P : ℚ[X]}
    (e : Fin (k*R) ↪ Fin (k*R+2)),
    2 ≤ n → start ≤ R → log n < (H:ℝ)*((R:ℝ)+1) →
    a ≤ 7 → b ≤ 7 → c 0 = 0 → c 1 = ((n-a:ℕ):ℚ) → c 2 = ((n-b:ℕ):ℚ) →
    m 0 = x*R → m 1 = y*R → m 2 = z*R → m 3 = 0 →
    (∀ i, (X-C (f.point i))^(m i) ∣ P-C (c i)) →
    ((hankel (denominator f.point m) P (k*R)).submatrix id e).det ≠ 0 →
    log |(((hankel (denominator f.point m) P (k*R)).submatrix id e).det:ℝ)| ≤
      (A:ℝ)/1000000 * ((k*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ)

private theorem scale_choice {n r h : ℕ} (hn : 2^500000000 ≤ n) (hh : 0 < h)
    (hs : r*h ≤ 346573590) :
    ∃ R : ℕ, r ≤ R ∧ (h:ℝ)*R ≤ log n ∧ log n < (h:ℝ)*((R:ℝ)+1) := by
  have hb : (2:ℝ)^500000000 ≤ n := by
    have he := Nat.cast_le (α:=ℝ) |>.2 hn
    rwa [Nat.cast_pow,Nat.cast_ofNat] at he
  have hl := log_le_log (by positivity) hb
  rw [log_pow, Nat.cast_ofNat] at hl
  have hd : 0 < (h:ℝ) := by positivity
  have hr : (r:ℝ) * h ≤ 346573590 := by exact_mod_cast hs
  have hz : (r:ℝ) ≤ log n / h := by
    rw [le_div_iff₀ hd]
    linarith only [hr,hl,Six2061.log_two_bounds.1]
  let R := ⌊log n / h⌋₊
  have hu : log n / h < (R:ℝ)+1 := Nat.lt_floor_add_one _
  have hv : (R:ℝ) ≤ log n / h := Nat.floor_le ((Nat.cast_nonneg _).trans hz)
  rw [le_div_iff₀ hd,mul_comm] at hv
  rw [div_lt_iff₀ hd,mul_comm] at hu
  exact ⟨R,Nat.le_floor hz,hv,hu⟩

private theorem combine {q : ℚ} {k R B C P : ℕ} {A : ℤ}
    (hk : 0 < k) (hR : 0 < R) (hq : q ≠ 0)
    (hb : (C:ℤ)+A ≤ B)
    (hnum : (B:ℝ)/1000000 * ((k*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) ≤ log (q.num.natAbs:ℝ))
    (hreal : log |(q:ℝ)| ≤ (A:ℝ)/1000000 * ((k*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ))
    (hden : 1000000000 * log (q.den:ℝ) ≤ (k:ℝ)*R*R * (P:ℝ)) :
    C*10000000 ≤ P := by
  rw [← Local.log_gap hq] at hden
  have hpos : 0 < (k:ℝ)*R*R := by positivity
  have hc := mul_le_mul_of_nonneg_right (Int.cast_le (R:=ℝ) |>.2 hb) hpos.le
  apply (Nat.cast_le (α:=ℝ)).mp
  apply (mul_le_mul_iff_right₀ hpos).mp
  push_cast at hc hnum hreal ⊢
  linarith only [hc,hnum,hreal,hden]

theorem price_lower35 {n : ℕ} {w : Quad} {x y z k H r B C : ℕ} {A : ℤ}
    (hrank : PairRank x y z 0 k r B) (harch : ArchBound f35 x y z k H r A)
    (hb : (C:ℤ)+A ≤ B) (hh : 0 < H) (hr : 0 < r) (hs : r*H ≤ 346573590)
    (hk : 0 < k) (hx : k < x) (hy : k < y) (hz : k < z)
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    C*10000000 ≤ price35 (x+y) (x+z) k H (levels n).b (levels n).c := by
  obtain ⟨R,hR,hl,hu⟩ := scale_choice hn hh hs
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

theorem price_lower57 {n : ℕ} {w : Quad} {x y z k H r B C : ℕ} {A : ℤ}
    (hrank : PairRank x y z 0 k r B) (harch : ArchBound f57 x y z k H r A)
    (hb : (C:ℤ)+A ≤ B) (hh : 0 < H) (hr : 0 < r) (hs : r*H ≤ 346573590)
    (hk : 0 < k) (hx : k < x) (hy : k < y) (hz : k < z)
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    C*10000000 ≤ price57 (x+y) (x+z) k H (levels n).d (levels n).c := by
  obtain ⟨R,hR,hl,hu⟩ := scale_choice hn hh hs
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

end Erdos699.Peaks.Eight.Hk.Neighbors
