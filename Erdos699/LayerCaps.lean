module

public import Erdos699.EightOrdThreeValid
public import Erdos699.EightAbsProfile
public import Erdos699.EightThreeCount
public import Mathlib.Algebra.BigOperators.Fin
import Erdos699.EightTriple
import Erdos699.EightAPBridge
import all Erdos699.EightShortGap
import all Erdos699.EightGrowth

/-!
# A smaller three-prime cap for every exceptional eighth-column row

The estimates in the interpolation tables hold independently of the
placement. Eight of them already bound the total at 2, 3 and 7.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Layers
open Slots Nine Nine.Combine ProductTree

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1000000000

private theorem triple_arith {a b d : ℕ} (hb : b ≤ 999999) (hd : d ≤ 999999)
    (had : a+d ≤ 1664957)
    (r0 : min a 569605 + min b 940419 < 1502135)
    (r14 : min a 706527 + min b 746545 < 1417000)
    (r97 : min b 888901 + min d 835149 < 1722453)
    (r159 : min a 555290 + min d 944786 < 1498781)
    (r160 : min b 874678 + min d 901392 < 1775560)
    (r171 : min a 537633 + min b 856999 + min d 983221 < 2352496)
    (r185 : min a 526338 + min b 848750 + min d 785000 < 2160088)
    (r616 : min a 628929 + min b 797465 + min d 894586 < 2269957) :
    a + b + d ≤ 2387999 := by
  by_contra! ht
  have ha : a ≤ 670454 := by
    clear * - had ht r14 r159 hd
    omega
  have hdl : 785000 ≤ d := by
    clear * - ha ht r0 hb
    omega
  have hal : 526338 ≤ a := by
    clear * - ht hb hd r97 r160 r171
    omega
  have hbu : b ≤ 848749 := by
    clear * - hal hdl r185
    omega
  have hdu : d ≤ 944785 := by
    clear * - ht hd hbu r159 r171
    omega
  clear * - ha ht hdu hbu r616
  omega

theorem triple237 {x : Quad} (hv : Valid OrdThree.table x) (hp : pairedBounds x)
    (hm : x.LE ⟨999999,999999,999999,999999⟩) :
    x.a + x.b + x.d ≤ 2387999 := by
  have had := hp.2.2.2.1
  have r0 : (⟨⟨1,1,0,0⟩, ⟨569605,940419,0,0⟩, 1502135⟩ : Combine.Row).holds x := valid_fetch hv 0
  have r14 : (⟨⟨1,1,0,0⟩, ⟨706527,746545,0,0⟩, 1417000⟩ : Combine.Row).holds x := valid_fetch hv 14
  have r97 : (⟨⟨0,1,0,1⟩, ⟨0,888901,0,835149⟩, 1722453⟩ : Combine.Row).holds x := valid_fetch hv 97
  have r159 : (⟨⟨1,0,0,1⟩, ⟨555290,0,0,944786⟩, 1498781⟩ : Combine.Row).holds x := valid_fetch hv 159
  have r160 : (⟨⟨0,1,0,1⟩, ⟨0,874678,0,901392⟩, 1775560⟩ : Combine.Row).holds x := valid_fetch hv 160
  have r171 : (⟨⟨1,1,0,1⟩, ⟨537633,856999,0,983221⟩, 2352496⟩ : Combine.Row).holds x := valid_fetch hv 171
  have r185 : (⟨⟨1,1,0,1⟩, ⟨526338,848750,0,785000⟩, 2160088⟩ : Combine.Row).holds x := valid_fetch hv 185
  have r616 : (⟨⟨1,1,0,1⟩, ⟨628929,797465,0,894586⟩, 2269957⟩ : Combine.Row).holds x := valid_fetch hv 616
  simp only [Combine.Row.holds, Combine.Row.value, Nat.zero_mul, Nat.one_mul, min_self, Nat.zero_add,
    Nat.add_zero] at r0 r14 r97 r159 r160 r171 r185 r616
  exact triple_arith hm.2.1 hm.2.2.2 had r0 r14 r97 r159 r160 r171 r185 r616

theorem triple237_of_failure {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    (levels n).a + (levels n).b + (levels n).d ≤ 2387999 := by
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 8) n p
  have hs : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  exact triple237 (OrdThree.valid hin) (paired_bounds hij hj hbad) (levels_max (by omega))

section
variable {ι : Type*} [Fintype ι]

def size (s : ι → Bool) := ∑ i, (s i).toNat
def part (s : ι → Bool) (x : ι → ℕ) := ∑ i, (s i).toNat * x i

/-- A lower bound for each subset sum, indexed by its size and whether
it contains a distinguished coordinate, gives a bound for the overlap of
two scaled vectors. No ordering relation between the coordinates of the
two vectors is needed. -/
theorem overlap {x y : ι → ℕ} {p q : ℕ → Bool → ℕ} {mark : ι} {T u v : ℕ}
    (hx : ∀ s, p (size s) (s mark) ≤ part s x)
    (hy : ∀ s, q (size s) (s mark) ≤ part s y)
    (hcut : ∀ k ≤ Fintype.card ι, ∀ b : Bool, T ≤ u * p k b + v * q (Fintype.card ι - k) (!b)) :
    T ≤ ∑ i, min (u * x i) (v * y i) := by
  let s : ι → Bool := fun i => decide (u*x i ≤ v*y i)
  let t : ι → Bool := fun i => !(s i)
  have hcard : size s + size t = Fintype.card ι := by
    unfold size
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : ι, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        change (s i).toNat + (!(s i)).toNat = 1
        cases s i <;> rfl
      _ = _ := by simp
  have ht := hcut (size s) (by omega) (s mark)
  rw [show Fintype.card ι - size s = size t by omega] at ht
  refine (ht.trans (Nat.add_le_add (Nat.mul_le_mul_left u (hx s))
    (Nat.mul_le_mul_left v (hy t)))).trans_eq ?_
  unfold part
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : u*x i ≤ v*y i
  · simp [t,s,h]
  · simp [t,s,h,min_eq_right (le_of_not_ge h)]

end

private def vector (x : Quad) : Fin 4 → ℕ := ![x.a,x.b,x.c,x.d]

/-- The only pair cap above 1,664,957 is the one on primes 3 and 7.
Remembering whether prime 3 is present avoids using that cap on both
sides of a two versus two split. -/
private def bound : ℕ → Bool → ℕ
  | 0,_ => 0
  | 1,_ => 82585
  | 2,true => 805627
  | 2,false => 592565
  | 3,_ => 1470585
  | _,_ => 2470584

private theorem lower_profile {x : Quad} (hp : pairedBounds x)
    (hm : x.LE ⟨999999,999999,999999,999999⟩)
    (h1 : x.a + x.b + x.c ≤ 2322000) (h2 : x.a + x.b + x.d ≤ 2387999)
    (h3 : x.a + x.c + x.d ≤ 2318000) (h4 : x.b + x.c + x.d ≤ 2372000)
    (s : Fin 4 → Bool) :
    bound (size s) (s 1) ≤ part s (vector x) := by
  simp only [pairedBounds, Quad.LE, Quad.sum] at hp hm
  simp [size, part, Fin.sum_univ_four, vector]
  generalize s 0 = a
  generalize s 1 = b
  generalize s 2 = c
  generalize s 3 = d
  cases a <;> cases b <;> cases c <;> cases d <;> simp [bound] <;> omega

private theorem profile {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    ∀ s, bound (size s) (s 1) ≤ part s (vector (levels n)) := by
  have hn14 : 14 ≤ n := by omega
  have hn := large hij hj hbad
  have htr := triples_sharp hn hn14
  have heq {p : ℕ} (h : p ∈ indices 8) : low 8 1000000 n p = low 9 1000000 n p := by
    obtain ⟨t,ht,hd⟩ := locate (by decide : 1 ≤ 8) n p
    unfold low levelAt top
    rw [ninth_eq hij hj hbad h ht hd]
  dsimp only at htr
  rw [heq (p:=2) (by decide), heq (p:=3) (by decide),
    heq (p:=5) (by decide), heq (p:=7) (by decide)] at htr
  exact lower_profile (paired_bounds hij hj hbad) (levels_max ((by decide : 9 ≤ 14).trans hn14))
    htr.1 (triple237_of_failure hij hj hbad) htr.2.2.1 htr.2.2.2

private theorem certificate : ∀ k : Fin 5, ∀ b : Bool,
    109000001 ≤ 68 * bound k.val b + 109 * bound (4-k.val) (!b) := by decide

theorem same_growth {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (heq : residues n 3 = residues m 3) :
    n^109 ≤ (m-n)^68 := by
  apply growth_of_sum hij hj hbad hik hk hbad' hlt heq
  have h := overlap (T:=109000001) (u:=68) (v:=109) (mark:=(1 : Fin 4))
    (profile hij hj hbad) (profile hik hk hbad') (by
      rw [Fintype.card_fin]
      exact fun l hl => certificate ⟨l,Nat.lt_succ_of_le hl⟩)
  simpa [Fin.sum_univ_four, vector, Nat.lt_iff_add_one_le, Nat.add_assoc] using h

open Finset Erdos699.CyclicEight

private theorem steps (t k : ℕ) (h : 147*t ≤ 100*k) :
    2^t * 68^k ≤ 109^k := by
  apply (Nat.pow_le_pow_iff_left (by decide : 147 ≠ 0)).mp
  calc
    _ = 2^(147*t) * (68^147)^k := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm t, ← pow_mul, Nat.mul_comm k, pow_mul 68]
    _ ≤ 2^(100*k) * (68^147)^k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
    _ = (2^100 * 68^147)^k := by rw [mul_pow, pow_mul]
    _ ≤ (109^147)^k := Nat.pow_le_pow_left (by decide +kernel) k
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]

theorem count_classes {s : Finset ℕ} (t k : ℕ) (placements : List Quad)
    (hcover : 2^t * 68^k ≤ 109^k)
    (hc : ∀ n ∈ s, residues n 3 ∈ placements)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ k * placements.length := by
  have hmem (n : ℕ) (hn : n ∈ s) : residues n 3 ∈ placements.toFinset :=
    List.mem_toFinset.mpr (hc n hn)
  refine le_trans (card_le_mul_card_image_of_maps_to hmem k ?_)
    (Nat.mul_le_mul_left _ placements.toFinset_card_le)
  intro b _
  let z := s.filter fun n => residues n 3 = b
  change z.card ≤ k
  by_contra! hs
  have hp (n : ℕ) (hn : n ∈ z) : 1 < n := by
    obtain ⟨_,j,hij,hj,_⟩ := hbad n (mem_filter.mp hn).1
    omega
  have hg (n : ℕ) (hn : n ∈ z) (m : ℕ) (hm : m ∈ z) (hlt : n < m) : n^109 ≤ m^68 := by
    obtain ⟨_,j,hij,hj,h⟩ := hbad n (mem_filter.mp hn).1
    obtain ⟨_,l,hil,hl,h'⟩ := hbad m (mem_filter.mp hm).1
    have he := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
    exact (same_growth hij hj h hil hl h' hlt he).trans
      (Nat.pow_le_pow_left (Nat.sub_le m n) _)
  obtain ⟨n,hn,m,hm,hspan⟩ := ShortSpan.span_of_chain (by decide : 0 < 68) hcover hs hp hg
  obtain ⟨_,j,hij,hj,h⟩ := hbad n (mem_filter.mp hn).1
  have hu := (hbad m (mem_filter.mp hm).1).1
  rw [pow_mul] at hu
  exact hu.not_ge ((Nat.pow_le_pow_left (large hij hj h) _).trans hspan)

theorem scaled_count {s : Finset ℕ} (t : ℕ)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ ((147*t+99)/100) * 63 + 2 := by
  let P := fun n : ℕ => outsideFive (n % 9261000) = true
  rw [← card_filter_add_card_filter_not (s:=s) P]
  refine Nat.add_le_add ?_ ?_
  · have h8 (n : ℕ) (hn : n ∈ s) : n < 2^(100000000 * 2^t) ∧
        ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
          ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
      obtain ⟨hu,i,j,hi,hij,hj,h⟩ := hbad n hn
      obtain rfl := failure_ge_seven hi hij hj h
      exact ⟨hu,j,hij,hj,h⟩
    rw [← (show (positionsOf remaining63).length = 63 by simp [positionsOf, remaining63_length])]
    refine count_classes t _ _ (steps _ _ (by omega)) ?_ (fun n hn => h8 n (mem_filter.mp hn).1)
    intro n hn
    obtain ⟨_,j,hij,hj,h⟩ := h8 n (mem_filter.mp hn).1
    exact (cover68.filtered outsideFive hij hj h le_rfl (by decide) (mem_filter.mp hn).2).2
  · refine five_residues_count ?_ (fun n hn => (hbad n (mem_filter.mp hn).1).2)
    intro n hn
    have h := (mem_filter.mp hn).2
    unfold P outsideFive at h
    rw [decide_eq_true_eq] at h
    by_cases hs : InPair (n % 9261000)
    · exact Or.inl hs
    exact Or.inr (Classical.byContradiction fun hnt => h ⟨hs,hnt⟩)

end Erdos699.Peaks.Eight.Layers
