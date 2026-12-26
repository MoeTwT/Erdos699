module

public import Erdos699.EightEarlyCoincidentRows
public import Erdos699.EightEarlyPositions
public import Erdos699.EightSum

/-!
# A total bound when two small primes peak at one position

A collision bounds the two coincident exponents by one. Five choices
of the complementary pair have a short direct bound. For the remaining
pair, 3 and 7, we use the three-prime bounds at the coincident position
of 2 and 5 together with the individual pair estimates.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine Fourteen Finset

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

namespace Coincident

private def gain (A : Quad) (r : Combine.Row) : ℕ :=
  let e := r.excess A
  if e = 0 then 0 else e + min (A.a-r.cap.a) (min (A.b-r.cap.b) (A.c-r.cap.c))

private theorem gap {x X : ℕ} (h : x ≤ X) (u : ℕ) :
    let v := min X u - min x u
    v ≤ X-x ∧ (0 < v → v+(X-u) ≤ X-x) := by
  dsimp
  omega

private theorem pay {a b c u v w A B C e : ℕ}
    (ha : a ≤ A ∧ (0 < a → a+u ≤ A)) (hb : b ≤ B ∧ (0 < b → b+v ≤ B))
    (hc : c ≤ C ∧ (0 < c → c+w ≤ C)) (he : e ≤ a+b+c) :
    (if e = 0 then 0 else e + min u (min v w)) ≤ A + B + C := by
  split <;> omega

private theorem charged {x A : Quad} {r : Combine.Row} (hx : x.LE A)
    (hr : r.holds x) (hw : r.w = ⟨1,1,1,0⟩) : x.sum + gain A r ≤ A.sum := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  have he : r.excess A ≤ (min A.a r.cap.a - min x.a r.cap.a) +
      (min A.b r.cap.b - min x.b r.cap.b) + (min A.c r.cap.c - min x.c r.cap.c) := by
    simp only [Combine.Row.excess, Combine.Row.holds, Combine.Row.value, hw, one_mul, zero_mul,
      Nat.zero_min, Nat.add_zero] at hr ⊢
    omega
  have h : gain A r ≤ A.a-x.a + (A.b-x.b) + (A.c-x.c) :=
    pay (gap ha r.cap.a) (gap hb r.cap.b) (gap hc r.cap.c) he
  clear he hr hw
  unfold Quad.sum
  omega

private def acceptable (A : Quad) : Bool :=
  decide (A.b+A.d ≤ 1665000 ∨ A.sum ≤ 2665000 + gain A cut1 ∨
    A.sum ≤ 2665000 + gain A cut2 ∨ A.sum ≤ 2665000 + gain A cut3 ∨
    A.sum ≤ 2665000 + gain A cut4)

private def edges : List Fourteen.Edge :=
  Envelope.baseEdges ++ PairBounds.edges ++ PeakPairs.edges ++ MoreEdges.edges ++ TwoThree.edges

private theorem edges_hold {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n edges :=
  holds_append (holds_append (holds_append (holds_append
    (Envelope.verified hn hn14) (PairBounds.verified hn hn14)) (PeakPairs.verified hn hn14))
    (MoreEdges.verified hn hn14)) (TwoThree.verified hn hn14)

private def inspect : (ℕ → ℕ) → Fourteen.Tree → Bool
  | U, .leaf => acceptable (Quad.pack U)
  | U, .split i l r =>
    match edges[i]? with
    | none => false
    | some (p,q,u,v) => inspect (tighten U p u) l && inspect (tighten U q v) r

private theorem sound {n : ℕ} {U : ℕ → ℕ} {t : Fourteen.Tree}
    (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) (he : Fourteen.Holds n edges)
    (ht : Together n) (hac : (levels n).a + (levels n).c < 1000000)
    (hu : ∀ p, Fourteen.level 1000000 n p ≤ U p)
    (hw : inspect U t = true) : (levels n).sum ≤ 2665000 := by
  induction t generalizing U with
  | leaf =>
    have hn9 := (show 9 ≤ 14 by decide).trans hn14
    have hx : (levels n).LE (Quad.pack U) :=
      ⟨(Envelope.compare (by decide)).trans (hu 2), (Envelope.compare (by decide)).trans (hu 3),
       (Envelope.compare (by decide)).trans (hu 5), (Envelope.compare (by decide)).trans (hu 7)⟩
    simp only [inspect, acceptable, decide_eq_true_eq] at hw
    rcases hw with h|h|h|h|h
    · clear hn
      obtain ⟨_,hb,_,hd⟩ := hx
      unfold Quad.sum
      omega
    · exact Nat.le_of_add_le_add_right ((charged hx (cut1_holds hn hn9 ht) rfl).trans h)
    · exact Nat.le_of_add_le_add_right ((charged hx (cut2_holds hn hn9 ht) rfl).trans h)
    · exact Nat.le_of_add_le_add_right ((charged hx (cut3_holds hn hn9 ht) rfl).trans h)
    · exact Nat.le_of_add_le_add_right ((charged hx (cut4_holds hn hn9 ht) rfl).trans h)
  | split i l r ihl ihr =>
    have shrink {p u : ℕ} (h : Fourteen.level 1000000 n p ≤ u)
        (q : ℕ) : Fourteen.level 1000000 n q ≤ tighten U p u q := by
      unfold tighten
      split
      · rename_i hq
        subst q
        exact le_min (hu p) h
      · exact hu q
    cases hi : edges[i]? with
    | none => simp [inspect, hi] at hw
    | some e =>
      rcases e with ⟨p,q,u,v⟩
      simp only [inspect, hi, Bool.and_eq_true] at hw
      rcases he _ (List.mem_of_getElem? hi) with h | h
      · exact ihl (shrink h) hw.1
      · exact ihr (shrink h) hw.2

private def tree : Fourteen.Tree :=
  (.split 17
    (.split 40
      (.split 94
        (.split 68
          (.split 6
            (.split 119 .leaf .leaf) .leaf)
          (.split 93
            (.split 92
              (.split 67 .leaf .leaf)
              (.split 67 .leaf .leaf))
            (.split 37
              (.split 0 .leaf .leaf) .leaf)))
        (.split 99
          (.split 12
            (.split 0
              (.split 93 .leaf .leaf) .leaf)
            (.split 67
              (.split 92 .leaf .leaf)
              (.split 69 .leaf .leaf))) .leaf))
      (.split 80
        (.split 43 .leaf .leaf)
        (.split 9
          (.split 37 .leaf .leaf) .leaf)))
    (.split 9
      (.split 67
        (.split 93
          (.split 92
            (.split 94 .leaf .leaf)
            (.split 12 .leaf .leaf))
          (.split 37
            (.split 0 .leaf .leaf) .leaf))
        (.split 18
          (.split 109
            (.split 94
              (.split 36 .leaf .leaf)
              (.split 69 .leaf .leaf)) .leaf)
          (.split 69
            (.split 129 .leaf .leaf) .leaf))) .leaf))

private theorem verified : inspect (fun _ => 1000000) tree = true := by decide +kernel

private theorem edge9 {n p q u v : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Fourteen.holds n (p,q,u,v)) :
    low 9 1000000 n p ≤ u ∨ low 9 1000000 n q ≤ v :=
  h.imp ((Envelope.compare hp).trans ·) ((Envelope.compare hq).trans ·)

private theorem others {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    let x := levels n
    x.a+x.b ≤ 1665000 ∧ x.a+x.c ≤ 1665000 ∧ x.a+x.d ≤ 1665000 ∧
    x.b+x.c ≤ 1665000 ∧ x.c+x.d ≤ 1665000 := by
  have he := edges_hold hn hn14
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hn14)
  simp only [Quad.LE, levels, Quad.pack] at hm
  simp only [levels, Quad.pack]
  clear hn hn14
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h0 : low 9 1000000 n 2 ≤ 902612 ∨ low 9 1000000 n 3 ≤ 617533 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    have h1 : low 9 1000000 n 2 ≤ 676110 ∨ low 9 1000000 n 3 ≤ 747321 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    have h2 : low 9 1000000 n 2 ≤ 632612 ∨ low 9 1000000 n 3 ≤ 911987 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    omega
  · have h0 : low 9 1000000 n 2 ≤ 885112 ∨ low 9 1000000 n 5 ≤ 639951 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    have h1 : low 9 1000000 n 2 ≤ 747612 ∨ low 9 1000000 n 5 ≤ 743221 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    have h2 : low 9 1000000 n 2 ≤ 647612 ∨ low 9 1000000 n 5 ≤ 880894 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    omega
  · have h0 : low 9 1000000 n 2 ≤ 933110 ∨ low 9 1000000 n 7 ≤ 664958 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    have h1 : low 9 1000000 n 2 ≤ 734080 ∨ low 9 1000000 n 7 ≤ 696629 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    have h2 : low 9 1000000 n 2 ≤ 630105 ∨ low 9 1000000 n 7 ≤ 883253 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    omega
  · have h0 : low 9 1000000 n 3 ≤ 782080 ∨ low 9 1000000 n 5 ≤ 664328 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    have h1 : low 9 1000000 n 3 ≤ 628110 ∨ low 9 1000000 n 5 ≤ 863028 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    omega
  · have h0 : low 9 1000000 n 5 ≤ 918080 ∨ low 9 1000000 n 7 ≤ 598910 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    have h1 : low 9 1000000 n 5 ≤ 718080 ∨ low 9 1000000 n 7 ≤ 742313 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    have h2 : low 9 1000000 n 5 ≤ 438080 ∨ low 9 1000000 n 7 ≤ 936068 :=
      edge9 (by decide) (by decide) (he _ (by decide +kernel))
    omega

end Coincident

/-- The ninth position cannot displace any of the four large prime powers. -/
theorem ninth_dvd {n j p t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p ∈ indices 8) (ht : t < 8) (hd : top n 8 p ∣ n-t) :
    top n 9 p ∣ n-t := by
  have hh : 3 ≤ 100*threshold p := by
    rcases four_cases hp with rfl|rfl|rfl|rfl <;> decide
  have hl : 2^3 < top n 8 p :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans_lt (top_lower hij hj hbad hp)
  have hinc : depth n 8 p ≤ depth n 9 p := Finset.sup_le
    (fun s hs => le_sup (f:=fun u => (n-u).factorization p) (range_mono (by decide : 8 ≤ 9) hs))
  obtain ⟨s,hs,h⟩ := locate (by decide : 1 ≤ 9) n p
  have hs' : s % top n 8 p = n % top n 8 p :=
    (Nat.modEq_iff_dvd' (by omega : s ≤ n)).mpr ((pow_dvd_pow p hinc).trans h)
  rw [Nat.mod_eq_of_lt (by omega : s < top n 8 p), position_fixed hij hj hbad hp ht hd] at hs'
  rwa [← hs']

theorem collision_sum {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hc : ¬ Set.InjOn pos (indices 8)) : (levels n).sum ≤ 2665000 := by
  have hn := large hij hj hbad
  have hn14 : 14 ≤ n := by clear hn; omega
  have hdiv (p : ℕ) (hp : p ∈ indices 8) : top n 9 p ∣ n-pos p :=
    ninth_dvd hij hj hbad hp (ht p) (hd p)
  have hpair {p q : ℕ} (hp : p ∈ indices 8) (hq : q ∈ indices 8)
      (hne : p ≠ q) (he : pos p = pos q) :
      low 9 1000000 n p + low 9 1000000 n q < 1000000 := by
    have h := collision_low (i:=9) (s:={p,q}) ((ht p).trans_le (by clear hn; omega : 8 ≤ n))
      (by decide : 0 < 1000000)
      (by
        intro r hr
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl|rfl
        · exact (mem_filter.mp hp).2
        · exact (mem_filter.mp hq).2)
      (by
        intro r hr
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl|rfl
        · exact hdiv _ hp
        · rw [he]
          exact hdiv _ hq)
    simpa only [sum_insert (show p ∉ ({q} : Finset ℕ) by simpa using hne), sum_singleton] using h
  by_cases he : pos 2 = pos 5
  · have h : Coincident.Together n :=
      ⟨pos 2, (ht 2).trans (by decide), hdiv 2 (by decide), by rw [he]; exact hdiv 5 (by decide)⟩
    exact Coincident.sound hn hn14 (Coincident.edges_hold hn hn14) h
      (hpair (by decide) (by decide) (by decide) he)
      (Fourteen.level_max hn14 1000000) Coincident.verified
  obtain ⟨h1,h2,h3,h4,h5⟩ := Coincident.others hn hn14
  unfold Set.InjOn at hc
  push Not at hc
  obtain ⟨p,hp,q,hq,heq,hne⟩ := hc
  have hu := hpair hp hq hne heq
  clear hn hn14 hpair hdiv ht hd hij hj hbad
  simp only [Quad.sum, levels, Quad.pack] at h1 h2 h3 h4 h5 ⊢
  rcases four_cases hp with rfl|rfl|rfl|rfl <;>
    rcases four_cases hq with rfl|rfl|rfl|rfl <;> omega

end Erdos699.Peaks.Eight
