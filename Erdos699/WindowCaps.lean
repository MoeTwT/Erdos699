module

public import Erdos699.SevenJetCaps013
public import Erdos699.SevenTightRefined
public import Erdos699.SevenCaps

/-!
# Transporting prime-power bounds through a translated window

Only the selected peaks must occur in the shorter comparison window.
Changing the base of the ceiling logarithm costs nothing in this direction.
Three new trees use arithmetic bounds from column seven without assuming
failure there, or making any assumption on the second column.
-/

@[expose] public section
namespace Erdos699.Peaks.Window
open Slots CapTree Erdos699.Seven

set_option exponentiation.threshold 1000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

/-- A peak attained in a comparison window has no larger normalized height
in the original row. The width and the logarithmic scale are arbitrary. -/
theorem level_le {n i s w p t : ℕ} (d : ℕ) (hp : p.Prime)
    (hn : 1 < n-s) (hw : w ≤ n-s) (ht : t < w) (hd : top n i p ∣ n-(s+t)) :
    Nat.clog n (top n i p ^ d) ≤ Nat.clog (n-s) (top (n-s) w p ^ d) := by
  rw [← Nat.sub_sub] at hd
  have hl := (hp.pow_dvd_iff_le_factorization (show n-s-t ≠ 0 by omega)).mp hd
  have he : depth n i p ≤ depth (n-s) w p :=
    hl.trans (Finset.le_sup (f := fun r => (n-s-r).factorization p) (Finset.mem_range.mpr ht))
  exact Nat.clog_mono hn (Nat.sub_le _ _)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos he) d)

private def extra : List Edge :=
  jetRatios ++ [(5,1751,3,1755), (5,1730,3,1771), (5,1709,3,1776)]

private theorem valid {n : ℕ} (hn : 2^524288 ≤ n) :
    ∀ e ∈ extra, holds (Ten.level n 7) e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact jet_ratios_ok hn _ h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact tightRefined1 hn
  · exact tightRefined3 hn
  · exact tightRefined4 hn

private def total : Tree :=
  (.split 23 (.split 21 .leaf .leaf)
    (.split 38 (.split 52 (.split 53 (.split 21 .leaf .leaf) .leaf)
      (.split 13 (.split 28 .leaf (.split 8 (.split 34 .leaf .leaf) .leaf))
        (.split 65 (.split 66 .leaf .leaf) (.split 37 .leaf .leaf))))
    (.split 55 (.split 15 .leaf (.split 18
      (.split 39 .leaf (.split 56 (.split 16 .leaf (.split 41 .leaf .leaf)) .leaf))
      (.split 63 (.split 19 .leaf (.split 61 .leaf .leaf)) .leaf)))
    (.split 53 (.split 21 .leaf .leaf) (.split 67 .leaf .leaf)))))

private def pair25 : Tree :=
  (.split 0 .leaf (.split 1 .leaf (.split 2 .leaf (.split 3 .leaf (.split 4 .leaf
    (.split 6 .leaf (.split 8 .leaf (.split 10 .leaf (.split 13 .leaf
    (.split 14 .leaf (.split 16 .leaf (.split 18 .leaf (.split 20
    (.split 43 .leaf (.split 44 .leaf .leaf)) (.split 45 .leaf .leaf))))))))))))))

private def pair35 : Tree :=
  (.split 23 .leaf (.split 24 .leaf (.split 25 .leaf (.split 27 .leaf
    (.split 28 .leaf (.split 29 .leaf (.split 31 .leaf (.split 33 .leaf
    (.split 34 .leaf (.split 35 .leaf (.split 36 .leaf .leaf)))))))))))

/-- The three pair bounds, the total, and two oriented bounds for 2 and 3. -/
def Caps (a b c : ℕ) : Prop :=
  a + b ≤ 3922 ∧ a + c ≤ 3796 ∧ b + c ≤ 3686 ∧ a + b + c ≤ 5522 ∧
  (b ≤ 1768 ∨ a ≤ 2007) ∧ (b ≤ 1829 ∨ a ≤ 1731)

private theorem seven {n : ℕ} (hn : 2^524288 ≤ n) :
    Caps (Ten.level n 7 2) (Ten.level n 7 3) (Ten.level n 7 5) := by
  have hc := checked_weight (T := 5522) hn (fun _ => 1) rows013_ok
    (valid hn) total (by decide +kernel)
  have hu := checked_weight (T := 3796) hn (fun p => if p = 3 then 0 else 1) rows013_ok
    (valid hn) pair25 (by decide +kernel)
  have hv := checked_weight (T := 3686) hn (fun p => if p = 2 then 0 else 1) rows013_ok
    (valid hn) pair35 (by decide +kernel)
  exact ⟨(pair_sums hn).1, by simpa using hu, by simpa using hv, by simpa using hc,
    ratio32a hn, cap0 hn⟩

/-- Move the entire certificate along the row. This covers, for example,
offsets 1 through 7 in column eight when none of the three peaks is at 0. -/
theorem shifted {n i s : ℕ} (hn : 2^524288 ≤ n-s)
    (h : ∀ p ∈ ({2,3,5} : Finset ℕ), ∃ t < 7, top n i p ∣ n-(s+t)) :
    Caps (Ten.level n i 2) (Ten.level n i 3) (Ten.level n i 5) := by
  have le (p : ℕ) (hp : p.Prime) (hm : p ∈ ({2,3,5} : Finset ℕ)) :
      Ten.level n i p ≤ Ten.level (n-s) 7 p := by
    obtain ⟨t,ht,hd⟩ := h p hm
    exact level_le 2400 hp (by omega) (by omega) ht hd
  have h₂ := le 2 Nat.prime_two (by decide)
  have h₃ := le 3 Nat.prime_three (by decide)
  have h₅ := le 5 (by decide) (by decide)
  obtain ⟨hab,hac,hbc,habc,hba,hab'⟩ := seven hn
  exact ⟨(Nat.add_le_add h₂ h₃).trans hab, (Nat.add_le_add h₂ h₅).trans hac,
    (Nat.add_le_add h₃ h₅).trans hbc, (Nat.add_le_add (Nat.add_le_add h₂ h₃) h₅).trans habc,
    hba.imp (h₃.trans ·) (h₂.trans ·), hab'.imp (h₃.trans ·) (h₂.trans ·)⟩

/-- All columns of width at most seven satisfy the same bounds. -/
theorem short {n i : ℕ} (hn : 2^524288 ≤ n) (hi : 1 ≤ i) (hw : i ≤ 7) :
    Caps (Ten.level n i 2) (Ten.level n i 3) (Ten.level n i 5) := by
  apply shifted (s := 0) hn
  intro p _
  obtain ⟨t,ht,hd⟩ := locate hi n p
  exact ⟨t,ht.trans_le hw,by simpa using hd⟩

/-- An unconditional three-prime product bound for the sixth column. -/
theorem six_mass {n : ℕ} (hn : 2^524288 ≤ n) :
    mass n 6 ^ 2400 ≤ n ^ 5522 := by
  have hn' : 1 < n := by omega
  have hu := (short (i := 6) hn (by decide) (by decide)).2.2.2.1
  rw [mass, show indices 6 = {2,3,5} by decide +kernel]
  simp only [Finset.prod_insert (by decide : 2 ∉ ({3,5} : Finset ℕ)),
    Finset.prod_insert (by decide : 3 ∉ ({5} : Finset ℕ)), Finset.prod_singleton,
    ← mul_assoc, mul_pow]
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < n) hu)
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_pow_clog hn' _) (Nat.le_pow_clog hn' _))
    (Nat.le_pow_clog hn' _)

/-- In column six no two distinct small primes can occupy the high and
medium ranges simultaneously. There is no assumption on total mass. -/
theorem six_two {n p q : ℕ} (hn : 2^524288 ≤ n)
    (hp : p ∈ indices 6) (hq : q ∈ indices 6) (hpq : p ≠ q) :
    top n 6 p ^ 2400 ≤ n ^ 2028 ∨ top n 6 q ^ 2400 ≤ n ^ 1768 := by
  have hn' : 1 < n := by omega
  have small (r k : ℕ) (h : Ten.level n 6 r ≤ k) : top n 6 r ^ 2400 ≤ n ^ k :=
    (Nat.le_pow_clog hn' _).trans (Nat.pow_le_pow_right (by omega) h)
  apply Or.imp (small p 2028) (small q 1768)
  rw [show indices 6 = {2,3,5} by decide +kernel] at hp hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  obtain ⟨_,hac,hbc,_,hba,hab⟩ := short (i := 6) hn (by decide) (by decide)
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> omega

private def broadTree : Tree :=
  (.split 13 (.split 23 .leaf (.split 25 .leaf (.split 9 (.split 32 .leaf .leaf) .leaf)))
    (.split 21 (.split 14 .leaf (.split 16 .leaf (.split 18 .leaf
      (.split 20 (.split 43 .leaf (.split 44 .leaf .leaf)) (.split 45 .leaf .leaf)))))
    (.split 23 .leaf .leaf)))

/-- The ordinary Padé rows alone can be checked on any window of width
at most 34. No restriction on the three peak positions is needed. -/
theorem broad {n i : ℕ} (hn : 2^524288 ≤ n) (hi : 1 ≤ i) (hw : i ≤ 34) :
    Ten.level n i 2 + Ten.level n i 3 + Ten.level n i 5 ≤ 5625 := by
  have he : ∀ e ∈ rows013.map Ten.edge, holds (Ten.level n i) e := by
    intro e h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact Ten.edge_sound hw hn r (List.all_eq_true.mp rows013_ok _ hr)
  have hb : ∀ x ∈ initial [2,3,5] 2400, Ten.level n i x.1 ≤ x.2 := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact Ten.level_max hi (by omega) p
  have h := check_sound (T:=5625) he _ broadTree hb (by decide +kernel)
  simpa only [initial, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, add_assoc] using h

/-- In column eight, exceeding the sharper cap forces the three primes
to use both extreme offsets. This concerns every choice of peak positions. -/
theorem eight_endpoints {n : ℕ} (hn : 2^524288 + 1 ≤ n) (pos : ℕ → ℕ)
    (ht : ∀ p ∈ ({2,3,5} : Finset ℕ), pos p < 8)
    (hd : ∀ p ∈ ({2,3,5} : Finset ℕ), top n 8 p ∣ n-pos p)
    (h : 5522 < Ten.level n 8 2 + Ten.level n 8 3 + Ten.level n 8 5) :
    (∃ p ∈ ({2,3,5} : Finset ℕ), pos p = 0) ∧
    (∃ p ∈ ({2,3,5} : Finset ℕ), pos p = 7) := by
  have force (s : ℕ) (hs : s ≤ 1)
      (hw : ∀ p ∈ ({2,3,5} : Finset ℕ), s ≤ pos p ∧ pos p < s+7) : False := by
    apply h.not_ge
    have hc : Caps (Ten.level n 8 2) (Ten.level n 8 3) (Ten.level n 8 5) := by
      apply shifted (s:=s) (by omega)
      intro p hp
      obtain ⟨hl,hu⟩ := hw p hp
      exact ⟨pos p-s,by omega,by rw [Nat.add_sub_of_le hl]; exact hd p hp⟩
    exact hc.2.2.2.1
  constructor
  · by_contra! h0
    exact force 1 (by decide) fun p hp => by have := ht p hp; have := h0 p hp; omega
  · by_contra! h7
    exact force 0 (by decide) fun p hp => by have := ht p hp; have := h7 p hp; omega

end Erdos699.Peaks.Window
