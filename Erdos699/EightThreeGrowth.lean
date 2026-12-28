module

public import Erdos699.EightThreeForms
import all Erdos699.EightShortExactPos
import all Erdos699.EightShortBudget

/-!
# Separation among three placements

For distinct placements three comparisons using simple contacts force
the exponent of the larger row past 1.720. A fourth comparison uses
double contacts and a dominant fourth-degree term to reach 1.900.
All comparisons use integer powers. Equal placements already have
the stronger separation with exponent 2.719.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Abs Polynomial

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1000000000

private def mass (x y : Quad) (k l : ℕ) :=
  min (1000*k*x.a) (l*y.a) + min (1000*k*x.b) (l*y.b) +
  min (1000*k*x.c) (l*y.c) + min (1000*k*x.d) (l*y.d)

private theorem budgets {x y : Quad} (hx : ThreeBounds x) (hy : ThreeBounds y) :
    1000000*(1000+1350)+2000 ≤ mass x y 1 1000 ∧
    1000000*(1000+1600)+2000 ≤ mass x y 1 1350 ∧
    1000000*(1000+1720)+2000 ≤ mass x y 1 1600 ∧
    1000000*4000+2000 ≤ mass x y 2 1720 := by
  unfold ThreeBounds Quad.sum at hx hy
  unfold mass
  refine ⟨?_,?_,?_,?_⟩ <;> apply ShortSpan.four_min <;> omega

private theorem either_sign {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    {u l : ℕ} (hlm : n^l ≤ m^1000) {A B D : ℤ[X]}
    (hne : (form A B D m).eval (n:ℤ) ≠ 0)
    (hz : ∀ p ∈ indices 8, ∀ i < u, jet (form A B D (m % p^3)) (n % p^3) i = 0) :
    n^mass (levels n) (levels m) u l ≤
      ((form A B D m).eval (n:ℤ)).natAbs^(1000000*1000) := by
  rcases lt_or_gt_of_ne hne with hn | hp
  · have he (t : ℕ) : form (-A) (-B) (-D) t = -form A B D t := by
      unfold form
      ring
    have hpos : 0 < (form (-A) (-B) (-D) m).eval (n:ℤ) := by
      rw [he, eval_neg]
      exact neg_pos.mpr hn
    have hz' : ∀ p ∈ indices 8, ∀ i < u,
        jet (form (-A) (-B) (-D) (m % p^3)) (n % p^3) i = 0 := by
      intro p h i hi
      rw [he, jet, map_neg, coeff_neg]
      exact neg_eq_zero.mpr (hz p h i hi)
    have hl := value_lower hij hj hbad hik hk hbad' (K:=fun _ => u) hlm hpos hz'
    rw [he, eval_neg, Int.natAbs_neg] at hl
    exact hl
  · exact value_lower hij hj hbad hik hk hbad' (K:=fun _ => u) hlm hp hz

private theorem exclude {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    {u l v t : ℕ} (hu : u ≤ 2) (hlm : n^l ≤ m^1000)
    (ht : t^1000 ≤ n^v) (hb : 1000000*v+2000 ≤ mass (levels n) (levels m) u l)
    {q : Coeff} (hc : q.contacts u (residues n 3) (residues m 3))
    (hne : q.val n m ≠ 0) (he : |q.val n m| ≤ 2^30*(t:ℤ)) : False := by
  have hl := either_sign hij hj hbad hik hk hbad' hlm
    (by rw [Coeff.eval]; exact hne) (Coeff.vanish hu hc)
  rw [Coeff.eval] at hl
  have hh : (q.val n m).natAbs ≤ 2^30*t := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact he
  have hs := ShortSpan.scale (by decide : 30 ≤ 152) le_rfl (large hij hj hbad) ht
    (by decide : 2000 ≤ 2000)
  exact hs.not_ge ((Nat.pow_le_pow_right (by omega : 0 < n) hb).trans
    (hl.trans (Nat.pow_le_pow_left hh _)))

private theorem small_m {n m e : ℕ} (he : 30*1000 ≤ e) (hn : 2^e ≤ n) (ht : m^1000 ≤ n^1900) :
    2^30*m ≤ n^2 := by
  apply (Nat.pow_le_pow_iff_left (by decide : (1000:ℕ) ≠ 0)).mp
  rw [mul_pow, ← pow_mul, ← pow_mul]
  have h := (Nat.pow_le_pow_right (by decide : 0 < 2)
    he).trans hn
  have hn0 : 0 < n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  refine (Nat.mul_le_mul h ht).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right hn0 (by decide)

private theorem growth_aux {n m j k e : ℕ}
    (he : 30*1000 ≤ e) (hn : 2^e ≤ n)
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hr : placement (residues n 3)) (hs : placement (residues m 3))
    (hx : ThreeBounds (levels n)) (hy : ThreeBounds (levels m))
    (hlt : n < m) : n^1900 ≤ m^1000 := by
  by_cases h : residues n 3 = residues m 3
  · have dense {x : Quad} (hw : ThreeBounds x) : Dense x := by
      unfold ThreeBounds at hw
      unfold Dense
      omega
    have sep := separation hij hj hbad hik hk hbad' hlt h (dense hx) (dense hy)
    exact (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 1900 ≤ 2719)).trans
      (sep.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
  obtain ⟨p,q,hp,hq,hpc,hqc⟩ := Coeff.pair hr hs h
  obtain ⟨b₀,b₁,b₂,b₃⟩ := budgets hx hy
  have hn' : 2^30 ≤ n := (Nat.pow_le_pow_right (by decide)
    ((by decide : 30 ≤ 30*1000).trans he)).trans hn
  have hnm : (n:ℤ) ≤ m := by exact_mod_cast hlt.le
  have h1 : 2^30 ≤ (n:ℤ) := by exact_mod_cast hn'
  obtain ⟨hnz,hh⟩ := Coeff.simple_bounds hp (by clear * - h1; omega : 1024 ≤ (n:ℤ)) hnm
  have step {l r : ℕ} (hl : n^l ≤ m^1000)
      (hb : 1000000*(1000+r)+2000 ≤ mass (levels n) (levels m) 1 l) : n^r ≤ m^1000 := by
    by_contra! hu
    have ht : (n*m)^1000 ≤ n^(1000+r) := by
      rw [mul_pow, pow_add]
      exact Nat.mul_le_mul_left _ hu.le
    exact exclude hij hj hbad hik hk hbad' (by decide : 1 ≤ 2) hl ht hb hpc hnz
      (by rw [Nat.cast_mul]; exact hh)
  have h1720 := step (step (step (Nat.pow_le_pow_left hlt.le _) b₀) b₁) b₂
  by_contra! h1900
  have h2 : 2^30*(m:ℤ) ≤ (n:ℤ)^2 := by exact_mod_cast small_m he hn h1900.le
  obtain ⟨hpos,he⟩ := Coeff.double_bounds hq h1 hnm h2
  have ht : (n^4)^1000 ≤ n^4000 := by rw [← pow_mul]
  exact exclude hij hj hbad hik hk hbad' le_rfl h1720 ht b₃ hqc hpos.ne'
    (by rw [Nat.cast_pow]; exact he)

theorem growth {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hr : placement (residues n 3)) (hs : placement (residues m 3))
    (hx : ThreeBounds (levels n)) (hy : ThreeBounds (levels m))
    (hlt : n < m) : n^1900 ≤ m^1000 :=
  growth_aux (by decide : 30*1000 ≤ 100000000) (large hij hj hbad)
    hij hj hbad hik hk hbad' hr hs hx hy hlt

end Erdos699.Peaks.Eight.ShortSpan.Three
