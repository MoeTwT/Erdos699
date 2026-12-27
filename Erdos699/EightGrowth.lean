module

public import Erdos699.EightSpacing
import Erdos699.EightAPBridge

/-!
# Growth between exceptional rows with matching positions

The difference is divisible by the four common prime powers. Their
exponents are measured against the two different row sizes. Assuming
a small gap allows us to measure both rows against that gap.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000000000

theorem growth_sum {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    2470584 ≤ (levels n).sum := by
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 8) n p
  obtain ⟨F,hF,hb,hv⟩ := P80.witness hij hj
  have hl := numerical (M:=444) (E:=168) (C:=4800) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have hm (p : ℕ) : P80.m (pos p) ≤ 68 :=
    (by decide +kernel : ∀ s : Fin 8, P80.m s.val ≤ 68) ⟨pos p,ht p⟩
  let w := (Quad.pack pos).map P80.m
  have hw : w.LE ⟨68,68,68,68⟩ := ⟨hm 2, hm 3, hm 5, hm 7⟩
  have hs : w.sum ≤ 272 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hw.1 hw.2.1) hw.2.2.1) hw.2.2.2
  have hu : w.dot (levels n) ≤ 68 * (levels n).sum := by
    have ha := Quad.dot_mono (levels n) hw
    simpa only [Quad.dot, Quad.sum, Nat.mul_add, Nat.mul_comm] using ha
  change 168*1000000 ≤ w.dot (levels n) + w.sum + 4800/100 at hl
  omega

private theorem growth_edge {n p q u v : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Fourteen.holds n (p,q,u,v)) :
    low 9 1000000 n p ≤ u ∨ low 9 1000000 n q ≤ v :=
  h.imp ((Envelope.compare hp).trans ·) ((Envelope.compare hq).trans ·)

private def GrowthData (x : Quad) : Prop :=
  2470584 ≤ x.sum ∧ x.LE ⟨999999,999999,999999,999999⟩ ∧
  x.a+x.b+x.c ≤ 2425000 ∧ x.a+x.b+x.d ≤ 2425000 ∧
  x.a+x.c+x.d ≤ 2425000 ∧ x.b+x.c+x.d ≤ 2425000 ∧
  x.a+x.b ≤ 1760000 ∧ x.a+x.c ≤ 1760000 ∧ x.a+x.d ≤ 1760000 ∧
  x.b+x.c ≤ 1760000 ∧ x.b+x.d ≤ 1910080 ∧ x.c+x.d ≤ 1760000

private theorem growth_data {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    GrowthData (levels n) := by
  have hn14 : 14 ≤ n := by omega
  have hn := large hij hj hbad
  have he := Envelope.verified hn hn14
  have hm := levels_max (n:=n) (le_trans (by decide) hn14)
  have htr := triples_sharp hn hn14
  have heq {p : ℕ} (hp : p ∈ indices 8) : low 8 1000000 n p = low 9 1000000 n p := by
    obtain ⟨t,ht,hd⟩ := locate (by decide : 1 ≤ 8) n p
    unfold low levelAt top
    rw [ninth_eq hij hj hbad hp ht hd]
  dsimp only at htr
  rw [heq (p:=2) (by decide), heq (p:=3) (by decide),
    heq (p:=5) (by decide), heq (p:=7) (by decide)] at htr
  refine ⟨growth_sum hij hj hbad, hm, htr.1.trans (by decide), htr.2.1,
    htr.2.2.1.trans (by decide), htr.2.2.2.trans (by decide), ?_,?_,?_,?_,?_,?_⟩
  all_goals
    clear hn
    simp only [levels, Quad.pack, Quad.LE] at hm ⊢
  · have h : low 9 1000000 n 2 ≤ 710080 ∨ low 9 1000000 n 3 ≤ 716066 :=
      growth_edge (by decide) (by decide) (he _ (by decide +kernel))
    omega
  · have h : low 9 1000000 n 2 ≤ 670080 ∨ low 9 1000000 n 5 ≤ 900076 :=
      growth_edge (by decide) (by decide) (he _ (by decide +kernel))
    have k : low 9 1000000 n 2 ≤ 830080 ∨ low 9 1000000 n 5 ≤ 707265 :=
      growth_edge (by decide) (by decide) (he _ (by decide +kernel))
    omega
  · have h : low 9 1000000 n 2 ≤ 734080 ∨ low 9 1000000 n 7 ≤ 696629 :=
      growth_edge (by decide) (by decide) (he _ (by decide +kernel))
    omega
  · have h : low 9 1000000 n 3 ≤ 734080 ∨ low 9 1000000 n 5 ≤ 735858 :=
      growth_edge (by decide) (by decide) (he _ (by decide +kernel))
    omega
  · have h : low 9 1000000 n 3 ≤ 910080 ∨ low 9 1000000 n 7 ≤ 907372 :=
      growth_edge (by decide) (by decide) (he _ (by decide +kernel))
    omega
  · have h : low 9 1000000 n 5 ≤ 718080 ∨ low 9 1000000 n 7 ≤ 742313 :=
      growth_edge (by decide) (by decide) (he _ (by decide +kernel))
    omega

private theorem growth_arith {x y : Quad} (hx : GrowthData x) (hy : GrowthData y) :
    1000000*183823 < min (119302*x.a) (183823*y.a) + min (119302*x.b) (183823*y.b) +
      min (119302*x.c) (183823*y.c) + min (119302*x.d) (183823*y.d) := by
  simp only [GrowthData, Quad.sum, Quad.LE] at hx hy
  omega

private def commonPower (n m p : ℕ) := p ^ min (depth n 9 p) (depth m 9 p)

private theorem growth_mod {n j p : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p ∈ indices 8) : n % top n 9 p = n % p^3 := by
  obtain ⟨t,ht,hd⟩ := locate (by decide : 1 ≤ 8) n p
  have he : top n 9 p = top n 8 p := congrArg (p^·) (ninth_eq hij hj hbad hp ht hd)
  rw [he, position_fixed hij hj hbad hp ht hd]
  have hpr := (Finset.mem_filter.mp hp).2
  have h8 : p ≤ 2^3 := (Finset.mem_range.mp (Finset.mem_filter.mp hp).1).le
  have hh : 3*3 ≤ 100*threshold p := by
    rcases four_cases hp with rfl|rfl|rfl|rfl <;> decide
  exact (stable_residue hij hj hbad hp ht hd
    (Nat.pow_le_pow_left hpr.two_le 3)
    ((Nat.pow_le_pow_left h8 3).trans ((pow_mul 2 3 3).symm.le.trans
      (Nat.pow_le_pow_right (by decide) hh)))).symm

private theorem common_dvd {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (heq : residues n 3 = residues m 3) :
    commonPower n m 2 * commonPower n m 3 * commonPower n m 5 * commonPower n m 7 ∣ m-n := by
  have hd (p : ℕ) (hp : p ∈ indices 8) (h : n % p^3 = m % p^3) :
      commonPower n m p ∣ m-n := by
    apply (Nat.modEq_iff_dvd' hlt.le).mp
    change n % commonPower n m p = m % commonPower n m p
    rw [← Nat.mod_mod_of_dvd n (show commonPower n m p ∣ top n 9 p from
          pow_dvd_pow p (min_le_left _ _)),
        ← Nat.mod_mod_of_dvd m (show commonPower n m p ∣ top m 9 p from
          pow_dvd_pow p (min_le_right _ _)),
        growth_mod hij hj hbad hp, growth_mod hik hk hbad' hp, h]
  have hc {p q : ℕ} (h : Nat.Coprime p q) :
      Nat.Coprime (commonPower n m p) (commonPower n m q) := h.pow _ _
  have h23 := (hc (by decide : Nat.Coprime 2 3)).mul_dvd_of_dvd_of_dvd
    (hd 2 (by decide) (congrArg Quad.a heq)) (hd 3 (by decide) (congrArg Quad.b heq))
  have h57 := (hc (by decide : Nat.Coprime 5 7)).mul_dvd_of_dvd_of_dvd
    (hd 5 (by decide) (congrArg Quad.c heq)) (hd 7 (by decide) (congrArg Quad.d heq))
  rw [Nat.mul_assoc _ (commonPower n m 5)]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ h23 h57
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  exact ⟨⟨hc (by decide), hc (by decide)⟩, ⟨hc (by decide), hc (by decide)⟩⟩

private theorem common_lower {n m D p U V : ℕ} (hp : 0 < p) (hD : 0 < D)
    (hl : D^U ≤ n^V) (hr : D ≤ m) :
    D^min (U * low 9 1000000 n p) (V * low 9 1000000 m p) ≤
      commonPower n m p ^ (1000000*V) := by
  have aux {t u e : ℕ} (ht : D^u ≤ t^V) (he : e ≤ u * low 9 1000000 t p) :
      D^e ≤ top t 9 p ^ (1000000*V) := calc
    _ ≤ D^(u * low 9 1000000 t p) := Nat.pow_le_pow_right hD he
    _ = (D^u) ^ low 9 1000000 t p := pow_mul _ _ _
    _ ≤ (t^V) ^ low 9 1000000 t p := Nat.pow_le_pow_left ht _
    _ = (t ^ low 9 1000000 t p)^V := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (top t 9 p ^ 1000000)^V := Nat.pow_le_pow_left (low_pow _ _ _ hp) _
    _ = _ := (pow_mul _ _ _).symm
  unfold commonPower
  rcases le_total (depth n 9 p) (depth m 9 p) with h | h
  · rw [min_eq_left h]
    exact aux hl (min_le_left _ _)
  · rw [min_eq_right h]
    exact aux (Nat.pow_le_pow_left hr V) (min_le_right _ _)

private theorem growth_of_sum {n m j k U V : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (heq : residues n 3 = residues m 3)
    (hs : 1000000*V < min (U*(levels n).a) (V*(levels m).a) +
      min (U*(levels n).b) (V*(levels m).b) + min (U*(levels n).c) (V*(levels m).c) +
      min (U*(levels n).d) (V*(levels m).d)) :
    n^V ≤ (m-n)^U := by
  by_contra! h
  have hD : 0 < m-n := by omega
  have hbig : 1 < m-n := lt_of_lt_of_le (by decide : 1 < 210^3) (Nat.le_of_dvd hD
    ((Nat.modEq_iff_dvd' hlt.le).mp (congruent_of_residues heq)))
  have hl (p : ℕ) (hp : 0 < p) := common_lower hp hD h.le (Nat.sub_le m n)
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (hl 2 (by decide)) (hl 3 (by decide))) (hl 5 (by decide))) (hl 7 (by decide))
  rw [← pow_add, ← pow_add, ← pow_add, ← mul_pow, ← mul_pow, ← mul_pow] at hprod
  have hu := Nat.le_of_dvd hD (common_dvd hij hj hbad hik hk hbad' hlt heq)
  exact (Nat.pow_lt_pow_right hbig hs).not_ge (hprod.trans (Nat.pow_le_pow_left hu _))

theorem same_growth_sharp {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (heq : residues n 3 = residues m 3) :
    n^183823 ≤ (m-n)^119302 :=
  growth_of_sum hij hj hbad hik hk hbad' hlt heq
    (growth_arith (growth_data hij hj hbad) (growth_data hik hk hbad'))

theorem same_growth {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (heq : residues n 3 = residues m 3) :
    n^3 ≤ (m-n)^2 := by
  have hs := same_growth_sharp hij hj hbad hik hk hbad' hlt heq
  apply (Nat.pow_le_pow_iff_left (by decide : (119302 : ℕ) ≠ 0)).mp
  rw [← pow_mul, ← pow_mul]
  refine (Nat.pow_le_pow_right (by omega : 0 < n)
    (by decide : 3*119302 ≤ 183823*2)).trans ?_
  rw [pow_mul, Nat.mul_comm 2 119302, pow_mul (m-n)]
  exact Nat.pow_le_pow_left hs _

/-- An interval whose length grows as a power of its left endpoint
has at most one exceptional row for each surviving placement. -/
theorem rows_in_growth {s : Finset ℕ} {a : ℕ}
    (hbox : ∀ n ∈ s, a ≤ n ∧ (n-a)^119302 < a^183823)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ concentrated.length := by
  refine le_trans ?_ concentrated.toFinset_card_le
  refine Finset.card_le_card_of_injOn (fun n => residues n 3) ?_ ?_
  · intro n hn
    obtain ⟨j,hij,hj,h⟩ := hbad n hn
    exact List.mem_toFinset.mpr (residues_mem hij hj h le_rfl (by decide))
  · have unique (n m : ℕ) (hn : n ∈ s) (hm : m ∈ s)
        (h : residues n 3 = residues m 3) : m ≤ n := by
      by_contra! hlt
      obtain ⟨j,hij,hj,hb⟩ := hbad n hn
      obtain ⟨k,hik,hk,hb'⟩ := hbad m hm
      have hu := same_growth_sharp hij hj hb hik hk hb' hlt h
      have ha := (hbox n hn).1
      exact (hbox m hm).2.not_ge ((Nat.pow_le_pow_left ha _).trans (hu.trans
        (Nat.pow_le_pow_left (Nat.sub_le_sub_left ha m) _)))
    intro n hn m hm h
    exact le_antisymm (unique m n hm hn h.symm) (unique n m hn hm h)

end Erdos699.Peaks.Eight
