module

public import Erdos699.CapTree

/-!
# A finite sequence of intervals for the prime-power product

Suppose x divides X, y divides Y, and both X,Y belong to [n-6,n].
An inverse of x modulo y determines the quotient X/x modulo y from
the difference X-Y. Comparing 6 positive and 6 negative differences
and the possibility X=Y is enough to exclude all such pairs at once.
-/

@[expose] public section

namespace Erdos699.Peaks.SevenCRT
open Finset CapTree

def height (n p : ℕ) := (range 7).sup fun t => (n-t).factorization p
def peak (n p : ℕ) := p ^ height n p
def total (n i : ℕ) := ∏ p ∈ indices i, peak n p

theorem witness (n p : ℕ) : ∃ t < 7, peak n p ∣ n-t := by
  obtain ⟨t, ht, he⟩ := exists_mem_eq_sup (s := range 7)
    (by exact ⟨0, by simp⟩) (fun t => (n-t).factorization p)
  refine ⟨t, mem_range.mp ht, ?_⟩
  unfold peak height
  rw [he]
  exact Nat.ordProj_dvd _ _

theorem peak_le {n : ℕ} (hn : 7 ≤ n) (p : ℕ) : peak n p ≤ n := by
  obtain ⟨t, ht, h⟩ := witness n p
  exact (Nat.le_of_dvd (by omega : 0 < n-t) h).trans (by omega)

theorem carry_peak {n i p d : ℕ} (hn : 7 ≤ n) (hi : i ≤ 7) (hp : p.Prime)
    (hd : 1 ≤ d) (hc : p^d ≤ i%p^d + (n-i)%p^d) : p^d ≤ peak n p := by
  have hq : 1 < p^d := one_lt_pow₀ hp.one_lt (by omega)
  have hh := E699Whole.carry_residue (by omega : i ≤ n) hq hc
  have hl := Nat.mod_lt (n-i) (show 0 < p^d by omega)
  have ht : n % p^d < 7 := by have := Nat.mod_le i (p^d); omega
  have hdv : p^d ∣ n - n%p^d := Nat.dvd_sub_mod n
  have he := (hp.pow_dvd_iff_le_factorization (by omega : n-n%p^d ≠ 0)).mp hdv
  apply Nat.pow_le_pow_right hp.pos
  exact he.trans (le_sup (f := fun t => (n-t).factorization p) (mem_range.mpr ht))

theorem forced {n p e T : ℕ} (hp : 0 < p) (hs : p^e ≤ T*p) (h : T < peak n p) :
    p^e ∣ peak n p := by
  apply pow_dvd_pow
  by_contra! he
  have hw : peak n p * p ≤ p^e := by
    unfold peak
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hp he
  exact (not_lt_of_ge (hw.trans hs)) (Nat.mul_lt_mul_of_pos_right h hp)

theorem log_peak {n p i : ℕ} (hn : 7 ≤ n) (hp : p.Prime) (hi : 1 ≤ i) (hu : i ≤ 7) :
    Nat.log p (i-1) ≤ Nat.log p (peak n p) := by
  by_cases h : i = 1
  · simp [h]
  let d := Nat.log p (i-1)
  have hq : p^d ≤ i-1 := Nat.pow_log_le_self _ (by omega)
  have ht : n % p^d < 7 := (Nat.mod_lt _ (pow_pos hp.pos d)).trans_le (by omega)
  have hdv : p^d ∣ n - n%p^d := Nat.dvd_sub_mod n
  have he := (hp.pow_dvd_iff_le_factorization (by omega : n-n%p^d ≠ 0)).mp hdv
  unfold peak
  rw [Nat.log_pow hp.one_lt]
  exact he.trans (le_sup (f := fun t => (n-t).factorization p) (mem_range.mpr ht))

def test (x y z N : ℕ) : Bool :=
  decide (z*x % y = 1 ∧ N ≤ x*y) &&
  (List.range' 1 6).all fun d =>
    let r := z*d % y
    decide (N ≤ x*r ∧ N ≤ x*(y-r))

private theorem test_sound {x y z N X Y : ℕ} (h : test x y z N = true)
    (hX : x ∣ X) (hY : y ∣ Y) (hx : 0 < X) (hxN : X < N)
    (hxy : X ≤ Y + 6) (hyx : Y ≤ X + 6) : False := by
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
    have hd : d ∈ Set.Ico 1 7 := by unfold d; constructor <;> omega
    have hv : z*d % y = u % y := by
      conv_rhs => rw [← he, show x*u = Y+d by unfold d; omega, Nat.mul_add, Nat.add_mod, hz]
      rw [zero_add, Nat.mod_mod]
    exact hn _ (h.2 d hd).1 (hv.trans_le (Nat.mod_le _ _))
  · rw [← heq, hz] at he
    exact hn _ h.1.2 (Nat.le_of_dvd hu (Nat.dvd_of_mod_eq_zero he.symm))
  · let d := Y - x*u
    have hd : d ∈ Set.Ico 1 7 := by unfold d; constructor <;> omega
    have hv : (u + z*d%y) % y = 0 := by
      rw [Nat.add_mod_mod, Nat.add_mod, ← he, ← Nat.add_mod, ← Nat.mul_add]
      rw [show x*u+d = Y by unfold d; omega]
      exact hz
    have he' := Nat.le_of_dvd (by omega : 0 < u + z*d%y) (Nat.dvd_of_mod_eq_zero hv)
    exact hn _ (h.2 d hd).2 (by omega)

set_option exponentiation.threshold 3000000

abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def edge (r : Entry) : Edge :=
  let (p,q,_,_,_,u,v) := r
  (p,u,q,v)

/-- Lift a proposed inverse modulo q by successively doubling the precision.
The final congruence is checked independently. -/
def inverse (x q z : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => z
  | k+1, a => if a ≤ 1 then z else
    let w := inverse x q z k ((a+1)/2)
    let m := q^a
    w*(m+2-x*w%m)%m

def ok (b : ℕ) (r : Entry) : Bool :=
  let (p,q,e,f,z,u,v) := r
  decide (0 < p ∧ 0 < q ∧ p^(e*3) ≤ 2^u ∧ q^(f*3) ≤ 2^v) &&
    test (p^(e+1)) (q^(f+1)) (inverse (p^(e+1)) q z 20 (f+1)) (2^b)

def level (n p : ℕ) := Nat.clog 2 (peak n p ^ 3)

private theorem edge_sound {b n : ℕ} (hn : 7 ≤ n) (hb : n < 2^b)
    {r : Entry} (h : ok b r = true) : holds (level n) (edge r) := by
  rcases r with ⟨p,q,e,f,z,u,v⟩
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  change level n p ≤ u ∨ level n q ≤ v
  by_contra! hw
  have hp : p^e < peak n p := by
    by_contra! h'
    apply (not_lt_of_ge (Nat.clog_le_of_le_pow (b := 2) (x := peak n p ^ 3) (y := u) _)) hw.1
    exact (Nat.pow_le_pow_left h' _).trans (by rw [← pow_mul]; exact h.1.2.2.1)
  have hq : q^f < peak n q := by
    by_contra! h'
    apply (not_lt_of_ge (Nat.clog_le_of_le_pow (b := 2) (x := peak n q ^ 3) (y := v) _)) hw.2
    exact (Nat.pow_le_pow_left h' _).trans (by rw [← pow_mul]; exact h.1.2.2.2)
  obtain ⟨r,hr,h1⟩ := witness n p
  obtain ⟨s,hs,h2⟩ := witness n q
  exact test_sound h.2 ((forced h.1.1 (le_of_eq (pow_succ p e)) hp).trans h1)
    ((forced h.1.2.1 (le_of_eq (pow_succ q f)) hq).trans h2)
    (by omega) (by omega) (by omega) (by omega)

abbrev Tier := ℕ × ℕ × ℕ × List ℕ

def tiers : List Tier :=
  [(7,3,1,[2,3,5])]

def checkTier (a b : ℕ) (L : List Edge) (w : Tier × Tree) : Bool :=
  let ((i,d,c,ps),t) := w
  let s := (indices i).card
  decide (ps.Nodup ∧ ps.toFinset = indices i ∧ d ≤ 3*s ∧ 3*c ≤ a*(3*s-d)) &&
    check L (a*(3*s-d)-3*c) (initial ps (3*b)) t

private theorem extend {n i j d C : ℕ} (hn : 7 ≤ n) (hi : j ≤ i)
    (hd : d ≤ 3*(indices j).card) (h : (C * total n j)^3 ≤ n ^ (3*(indices j).card-d)) :
    (C * total n i)^3 ≤ n ^ (3*(indices i).card-d) := by
  have hs : indices j ⊆ indices i := Finset.filter_subset_filter _ (Finset.range_mono hi)
  have hc := card_le_card hs
  have hu : ∏ p ∈ indices i \ indices j, peak n p ≤ n ^ ((indices i).card - (indices j).card) := by
    rw [← card_sdiff_of_subset hs, ← prod_const]
    exact prod_le_prod (fun p _ => peak_le hn p)
  have he : total n i = total n j * ∏ p ∈ indices i \ indices j, peak n p := by
    unfold total
    rw [← prod_sdiff hs, Nat.mul_comm]
  rw [he, ← mul_assoc, mul_pow]
  exact (Nat.mul_le_mul h (Nat.pow_le_pow_left hu _)).trans (by
    rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))

private theorem checkTier_sound {a b n j i d c : ℕ} {ps : List ℕ} {L : List Edge} {t : Tree}
    (hi : j ≤ i) (hn : 7 ≤ n) (ha : 2^a ≤ n) (hb : n < 2^b)
    (he : ∀ e ∈ L, holds (level n) e) (h : checkTier a b L ((j,d,c,ps),t) = true) :
    (2^c * total n i)^3 ≤ n ^ (3*(indices i).card - d) := by
  simp only [checkTier, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hps,hj,hd,hc⟩,ht⟩ := h
  have hm (p : ℕ) : level n p ≤ 3*b := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left ((peak_le hn p).trans hb.le) _
  have hs := sum_bound (ps := ps) (i := j) ⟨hps,hj⟩ hm he ht
  have hpow : total n j ^ 3 ≤ 2 ^ ∑ p ∈ indices j, level n p := by
    unfold total
    rw [← prod_pow, ← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun p _ => Nat.le_pow_clog (by decide : 1 < 2) _)
  apply extend hn hi hd
  rw [mul_pow]
  calc
    _ ≤ (2^c)^3 * 2 ^ ∑ p ∈ indices j, level n p := Nat.mul_le_mul_left _ hpow
    _ ≤ (2^a)^(3*(indices j).card-d) := by
      rw [← pow_mul, ← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left ha _

abbrev Band := ℕ × List Entry × List (Tier × Tree)

def valid (a : ℕ) (r : Band) : Bool :=
  let (b,L,K) := r
  decide (K.map Prod.fst = tiers) && L.all (ok b) && K.all (checkTier a b (L.map edge))

def run (b : ℕ) : ℕ → List Band → Bool
  | a, [] => decide (b ≤ a)
  | a, (u,L,K) :: rest => valid a (u,L,K) && run b u rest

theorem segment {a b n i j d c : ℕ} {ps : List ℕ} {M : List Band}
    (hi : j ≤ i) (ht : (j,d,c,ps) ∈ tiers) (hn : 7 ≤ n) (ha : 2^a ≤ n) (hb : n < 2^b)
    (h : run b a M = true) : (2^c * total n i)^3 ≤ n ^ (3*(indices i).card - d) := by
  induction M generalizing a with
  | nil =>
    simp only [run, decide_eq_true_eq] at h
    exact ((not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans ha)) hb).elim
  | cons r M ih =>
    rcases r with ⟨u,L,K⟩
    simp only [run, Bool.and_eq_true] at h
    rcases lt_or_ge n (2^u) with hu | hu
    · have hv := h.1
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      have he : ∀ e ∈ L.map edge, holds (level n) e := by
        intro e he'
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he'
        exact edge_sound hn hu (hv.1.2 r hr)
      rw [← hv.1.1] at ht
      obtain ⟨⟨z,t⟩,hz,hz'⟩ := List.mem_map.mp ht
      dsimp only at hz'
      subst z
      exact checkTier_sound hi hn ha hu he (hv.2 (_,t) hz)
    · exact ih hu h.2

end Erdos699.Peaks.SevenCRT
