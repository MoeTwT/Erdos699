module

public import Erdos699.EightEarlyCompare
public import Erdos699.SevenIntervals

/-!
# Pairwise obstructions for the eight consecutive numerator factors

An edge at p and q rules out a pair of large powers by testing the
seven possible nonzero distances, in both directions. A CapTree combines
these edges into a product bound on each half-open interval of rows.
-/

@[expose] public section
namespace Erdos699.Peaks.EightCRT
open Finset CapTree Slots

def test (x y z N : ℕ) : Bool :=
  decide (z*x % y = 1 ∧ N ≤ x*y) &&
  (List.range' 1 7).all fun d =>
    let r := z*d % y
    decide (N ≤ x*r ∧ N ≤ x*(y-r))

private theorem test_sound {x y z N X Y : ℕ} (h : test x y z N = true)
    (hX : x ∣ X) (hY : y ∣ Y) (hx : 0 < X) (hxN : X < N)
    (hxy : X ≤ Y + 7) (hyx : Y ≤ X + 7) : False := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1] at h
  obtain ⟨u,rfl⟩ := hX
  have hu : 0 < u := Nat.pos_of_mul_pos_left hx
  have he : z * (x*u) % y = u % y := by
    rw [← Nat.mul_assoc, Nat.mul_mod, h.1.1, one_mul, Nat.mod_mod]
  have hz : z*Y % y = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hY z)
  have hn : ∀ t, N ≤ x*t → t ≤ u → False :=
    fun _ hN htu => (not_lt_of_ge (hN.trans (Nat.mul_le_mul_left _ htu))) hxN
  rcases lt_trichotomy Y (x*u) with hlt | heq | hgt
  · let d := x*u - Y
    have hd : d ∈ Set.Ico 1 8 := by unfold d; constructor <;> omega
    have hv : z*d % y = u % y := by
      conv_rhs => rw [← he, show x*u = Y+d by unfold d; omega, Nat.mul_add, Nat.add_mod, hz]
      rw [zero_add, Nat.mod_mod]
    exact hn _ (h.2 d hd).1 (hv.trans_le (Nat.mod_le _ _))
  · rw [← heq, hz] at he
    exact hn _ h.1.2 (Nat.le_of_dvd hu (Nat.dvd_of_mod_eq_zero he.symm))
  · let d := Y - x*u
    have hd : d ∈ Set.Ico 1 8 := by unfold d; constructor <;> omega
    have hv : (u + z*d%y) % y = 0 := by
      rw [Nat.add_mod_mod, Nat.add_mod, ← he, ← Nat.add_mod, ← Nat.mul_add]
      rw [show x*u+d = Y by unfold d; omega]
      exact hz
    have he' := Nat.le_of_dvd (by omega : 0 < u + z*d%y) (Nat.dvd_of_mod_eq_zero hv)
    exact hn _ (h.2 d hd).2 (by omega)

abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def edge (r : Entry) : Edge :=
  let (p,q,_,_,_,u,v) := r
  (p,u,q,v)

def ok (b : ℕ) (r : Entry) : Bool :=
  let (p,q,e,f,z,u,v) := r
  decide (0 < p ∧ 0 < q ∧ p^(e*8) ≤ 2^u ∧ q^(f*8) ≤ 2^v) &&
    test (p^(e+1)) (q^(f+1)) (SevenCRT.inverse (p^(e+1)) q z 20 (f+1)) b

def level (n p : ℕ) := Nat.clog 2 (top n 8 p ^ 8)

private theorem edge_sound {b n : ℕ} (hn : 8 ≤ n) (hb : n < b)
    {r : Entry} (h : ok b r = true) : holds (level n) (edge r) := by
  rcases r with ⟨p,q,e,f,z,u,v⟩
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  change level n p ≤ u ∨ level n q ≤ v
  by_contra! hw
  have hp : p^e < top n 8 p := by
    by_contra! h'
    apply (not_lt_of_ge (Nat.clog_le_of_le_pow (b := 2) (x := top n 8 p ^ 8) (y := u) _)) hw.1
    exact (Nat.pow_le_pow_left h' _).trans (by rw [← pow_mul]; exact h.1.2.2.1)
  have hq : q^f < top n 8 q := by
    by_contra! h'
    apply (not_lt_of_ge (Nat.clog_le_of_le_pow (b := 2) (x := top n 8 q ^ 8) (y := v) _)) hw.2
    exact (Nat.pow_le_pow_left h' _).trans (by rw [← pow_mul]; exact h.1.2.2.2)
  obtain ⟨r,hr,h1⟩ := locate (by decide : 1 ≤ 8) n p
  obtain ⟨s,hs,h2⟩ := locate (by decide : 1 ≤ 8) n q
  exact test_sound h.2 ((forced h.1.1 hp).trans h1)
    ((forced h.1.2.1 hq).trans h2)
    (by omega) (by omega) (by omega) (by omega)

abbrev Band := ℕ × ℕ × ℕ × List Entry × Tree

def valid (a : ℕ) (r : Band) : Bool :=
  let (b,d,t,L,w) := r
  decide (b^8 ≤ 2^d ∧ 2^t ≤ 2^17 * a^19) && L.all (ok b) &&
    check (L.map edge) t (initial [2,3,5,7] d) w

def run (b : ℕ) : ℕ → List Band → Bool
  | a, [] => decide (b ≤ a)
  | a, (u,d,t,L,w) :: rest => valid a (u,d,t,L,w) && run b u rest

private theorem step {a b n d t : ℕ} {L : List Entry} {w : Tree} (hn : 8 ≤ n)
    (ha : a ≤ n) (hb : n < b) (h : valid a (b,d,t,L,w) = true) :
    mass n 8 ^ 8 ≤ 2^17 * n^19 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hd,ht⟩,hc⟩,hw⟩ := h
  have he : ∀ e ∈ L.map edge, holds (level n) e := by
    intro e he'
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he'
    exact edge_sound hn hb (hc r hr)
  have hm (p : ℕ) : level n p ≤ d := Nat.clog_le_of_le_pow
    ((Nat.pow_le_pow_left ((peak_le hn p).trans hb.le) 8).trans hd)
  have hs := sum_bound (ps := [2,3,5,7]) (i := 8) (by decide +kernel) hm he hw
  have hpow : mass n 8 ^ 8 ≤ 2 ^ ∑ p ∈ indices 8, level n p := by
    unfold mass
    rw [← prod_pow, ← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun p _ => Nat.le_pow_clog (by decide : 1 < 2) _)
  exact hpow.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans
    (ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))))

theorem segment {a b n : ℕ} {L : List Band} (hn : 8 ≤ n) (ha : a ≤ n) (hb : n < b)
    (h : run b a L = true) : mass n 8 ^ 8 ≤ 2^17 * n^19 := by
  induction L generalizing a with
  | nil =>
    simp only [run, decide_eq_true_eq] at h
    exact (hb.not_ge (h.trans ha)).elim
  | cons r L ih =>
    rcases r with ⟨u,d,t,M,w⟩
    simp only [run, Bool.and_eq_true] at h
    rcases lt_or_ge n u with hu | hu
    · exact step hn ha hu h.1
    · exact ih hu h.2

end Erdos699.Peaks.EightCRT
