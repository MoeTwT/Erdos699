module

public import Erdos699.Eight025CubicRoots
import Mathlib.Tactic.Ring

/-!
# The cubic height estimate

The degree-four terms cancel in H. Telescoping the difference of
the two monic cubics gives a bound of 21 N² for that difference.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025

set_option Elab.async false
set_option maxHeartbeats 4000000

variable {n j t u v w : ℕ} {A B : Tri} {e f g N : ℕ}

private theorem mul {a b : ℤ} {x y : ℕ} (h : a.natAbs ≤ x) (k : b.natAbs ≤ y) :
    (a*b).natAbs ≤ x*y := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul h k

private theorem plus {a b : ℤ} {x y : ℕ} (h : a.natAbs ≤ x) (k : b.natAbs ≤ y) :
    (a+b).natAbs ≤ x+y := (Int.natAbs_add_le ..).trans (Nat.add_le_add h k)

private theorem minus {a b : ℤ} {x y : ℕ} (h : a.natAbs ≤ x) (k : b.natAbs ≤ y) :
    (a-b).natAbs ≤ x+y := (Int.natAbs_sub_le ..).trans (Nat.add_le_add h k)

private theorem diff {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    ((a:ℤ)-b).natAbs ≤ N := by omega

private theorem cast {a : ℕ} (ha : a ≤ N) : (a:ℤ).natAbs ≤ N := by simpa using ha

private theorem h_bound (ht : t ≤ 7) (hu : u ≤ 7) (ha : A.good t) (hb : B.good u)
    (hl : 7 ≤ N) (hn : n ≤ N) (hj : j ≤ N) :
    (H t u A B n j).natAbs ≤ 28*N^3 := by
  unfold Tri.good at ha hb
  have a : A.a ≤ 7 := by omega
  have b : A.b ≤ 7 := by omega
  have c : A.c ≤ 7 := by omega
  have d : B.a ≤ 7 := by omega
  have i : B.b ≤ 7 := by omega
  have f : B.c ≤ 7 := by omega
  have pa := diff hj (a.trans hl)
  have pb := diff hj (b.trans hl)
  have pc := diff hj (c.trans hl)
  have pd := diff hj (d.trans hl)
  have pi := diff hj (i.trans hl)
  have hp : (B.P j - A.P j).natAbs ≤ 21*N^2 := by
    rw [show B.P j - A.P j =
        ((A.a:ℤ)-B.a)*(j-A.b)*(j-A.c) +
        ((j:ℤ)-B.a)*(A.b-B.b)*(j-A.c) +
        ((j:ℤ)-B.a)*(j-B.b)*(A.c-B.c) by unfold Tri.P; ring]
    apply (plus (plus (mul (mul (diff a d) pb) pc) (mul (mul pd (diff b i)) pc))
      (mul (mul pd pi) (diff c f))).trans
    exact le_of_eq (by ring)
  rw [show H t u A B n j = ((u:ℤ)-t)*A.P j + ((n:ℤ)-t)*(B.P j-A.P j) by unfold H; ring]
  apply (plus (mul (diff hu ht) (mul (mul pa pb) pc)) (mul (diff hn (ht.trans hl)) hp)).trans
  exact le_of_eq (by ring)

theorem coeff_bound (ho : ordering t u v w) (ha : A.good t) (hb : B.good u)
    (hef : e < f) (hf : f ≤ w) (hg : g ≤ v) :
    let r := coeff t u v w A B e f g
    r.K.natAbs ≤ 2^20 ∧ r.L.natAbs ≤ 2^32 ∧ r.M.natAbs ≤ 2^32 ∧ r.R.natAbs ≤ 2^32 := by
  have ht : t ≤ 7 := by unfold ordering at ho; omega
  have hu : u ≤ 7 := by unfold ordering at ho; omega
  have hv : v ≤ 7 := by unfold ordering at ho; omega
  have hw : w ≤ 7 := by unfold ordering at ho; omega
  have hfv := hf.trans hw
  have hev := hef.le.trans hfv
  have hgv := hg.trans hv
  have hp := mul (diff hv ht) (diff hv hu)
  have hq := mul (diff hw ht) (diff hw hu)
  have hy := diff hfv hev
  have hx := diff hv hw
  have hE := h_bound ht hu ha hb le_rfl hw hev
  have hF := h_bound ht hu ha hb le_rfl hw hfv
  have hG := h_bound ht hu ha hb le_rfl hv hgv
  have hFE := minus hF hE
  have l := mul (mul (mul (show (-(H t u A B w e)).natAbs ≤ 28*7^3 by
    rw [Int.natAbs_neg]; exact hE) hp) hy) hx
  have m := plus (plus (mul (mul (show (-(H t u A B v g)).natAbs ≤ 28*7^3 by
    rw [Int.natAbs_neg]; exact hG) hq) hy) (mul (mul hE hp) hy))
    (mul (mul hFE hp) (diff hgv hev))
  have r := mul (mul (show (-(H t u A B w f-H t u A B w e)).natAbs ≤ 28*7^3 + 28*7^3 by
    rw [Int.natAbs_neg]; exact hFE) hp) hx
  exact ⟨(mul (mul (mul hq hp) hy) hx).trans (by decide),
    (minus (minus l (mul m (cast hw))) (mul r (cast hev))).trans (by decide),
    m.trans (by decide), r.trans (by decide)⟩

theorem value_bound (ho : ordering t u v w) (ha : A.good t) (hb : B.good u)
    (hef : e < f) (hf : f ≤ w) (hg : g ≤ v)
    (hl : 7 ≤ N) (hn : n ≤ N) (hj : j ≤ N) :
    (F t u v w A B e f g n j).natAbs ≤ 2^50*N^3 := by
  have ht : t ≤ 7 := by unfold ordering at ho; omega
  have hu : u ≤ 7 := by unfold ordering at ho; omega
  obtain ⟨hk,hL,hM,hR⟩ := coeff_bound ho ha hb hef hf hg
  have hL' := hL.trans (Nat.le_mul_of_pos_right _ (show 0 < N by omega))
  have hD := mul (diff hn (ht.trans hl)) (diff hn (hu.trans hl))
  have hH := h_bound ht hu ha hb hl hn hj
  apply (plus (mul hk hH)
    (mul hD (plus (plus hL' (mul hM (cast hn))) (mul hR (cast hj))))).trans
  apply le_trans _ (Nat.mul_le_mul_right (N^3) (show 2^20*28 + 3*2^32 ≤ 2^50 by decide))
  exact le_of_eq (by ring)

end Erdos699.Peaks.Eight.Cubic025
