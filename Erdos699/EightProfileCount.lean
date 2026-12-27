module

public import Erdos699.EightAbsolute
import all Erdos699.EightAbsolute
import all Erdos699.EightAbsProfile
import Erdos699.EightEarlyGridBounds
import Erdos699.EightTriple

/-!
# A smaller uniform cover of the normalized profiles

At each staggered center, reconstruct the four coordinates using the
least allowed sum. Add the full error to each reconstructed coordinate.
This gives four integers bounded below by the complementary triple
estimates and above by four times the corresponding level plus 482336.
Thus the level caps and the disjunctive pair estimates apply directly.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset Nine Slots Stagger

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option synthInstance.maxSize 8192
set_option exponentiation.threshold 1000000000

namespace ProfileCover

def reconstructed (t : ℕ × ℕ × ℕ) : Quad :=
  let u := side t.2.1
  let v := center t.1 t.2.1 t.2.2
  let w := side t.2.2
  ⟨1598394 + u + v - w, 2269766 + u + w - v, 1254202 + v + w - u,
    5724646 - (u + v + w)⟩

def bottom : Quad := ⟨394336,610336,182336,594336⟩

def cap (x : ℕ) := 4*x+482336

private theorem reconstruct_bounds {x : Quad} (hp : pairedBounds x)
    (htr : x.a + x.b + x.c ≤ 2322000 ∧ x.a + x.b + x.d ≤ 2425000 ∧
      x.a + x.c + x.d ≤ 2318000 ∧ x.b + x.c + x.d ≤ 2372000) :
    bottom.LE (reconstructed (pairedProfile x)) ∧
    (reconstructed (pairedProfile x)).LE (x.map cap) := by
  obtain ⟨_,_,_,ha,hb,hc,hd⟩ := frame hp (profile_good hp)
  have hs := hp.1
  clear hp
  simp only [Quad.sum, Quad.LE, Quad.map, cap, bottom, reconstructed] at *
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> omega

def possible (x : Quad) : Prop :=
  bottom.LE x ∧ x.LE ⟨4482332,4482332,4482332,4482332⟩ ∧
  (x.b ≤ cap 822612 ∨ x.c ≤ cap 565526) ∧
  (x.a ≤ cap 734080 ∨ x.d ≤ cap 696629) ∧
  (x.b ≤ cap 926080 ∨ x.c ≤ cap 454504) ∧
  (x.c ≤ cap 625112 ∨ x.d ≤ cap 755098) ∧
  (x.b ≤ cap 702612 ∨ x.c ≤ cap 729019) ∧
  (x.a ≤ cap 676110 ∨ x.b ≤ cap 747321) ∧
  (x.c ≤ cap 490112 ∨ x.d ≤ cap 908023) ∧
  (x.c ≤ cap 562605 ∨ x.d ≤ cap 849792) ∧
  (x.b ≤ cap 958554 ∨ x.d ≤ cap 727204) ∧
  (x.a ≤ cap 710080 ∨ x.b ≤ cap 716066) ∧
  (x.b ≤ cap 862612 ∨ x.c ≤ cap 520884) ∧
  (x.a ≤ cap 630105 ∨ x.d ≤ cap 883253) ∧
  (x.b ≤ cap 758110 ∨ x.c ≤ cap 704635) ∧
  (x.c ≤ cap 395110 ∨ x.d ≤ cap 957203) ∧
  (x.b ≤ cap 660112 ∨ x.c ≤ cap 809610) ∧
  (x.b ≤ cap 965110 ∨ x.c ≤ cap 403595) ∧
  (x.c ≤ cap 590080 ∨ x.d ≤ cap 817543) ∧
  (x.b ≤ cap 838080 ∨ x.c ≤ cap 546312) ∧
  (x.b ≤ cap 652612 ∨ x.c ≤ cap 827467) ∧
  (x.a ≤ cap 939110 ∨ x.b ≤ cap 547591) ∧
  (x.b ≤ cap 598080 ∨ x.c ≤ cap 884654) ∧
  (x.c ≤ cap 542080 ∨ x.d ≤ cap 876320) ∧
  (x.b ≤ cap 782080 ∨ x.c ≤ cap 664328)

instance (x : Quad) : Decidable (possible x) := by
  unfold possible
  infer_instance

end ProfileCover
open ProfileCover

def allowedProfiles : Finset (ℕ × ℕ × ℕ) :=
  (range 9 ×ˢ range 9 ×ˢ range 10).filter fun t => possible (reconstructed t)

set_option maxHeartbeats 16000000 in
theorem allowedProfiles_card : allowedProfiles.card = 551 := by decide +kernel

private theorem transfer_cut {n p q a b u v : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n)
    (hp : 0 < p) (hq : 0 < q) (he : (p,q,u,v) ∈ Grid.edges)
    (ha : a ≤ cap (low 9 1000000 n p)) (hb : b ≤ cap (low 9 1000000 n q)) :
    a ≤ cap u ∨ b ≤ cap v := by
  have h := Grid.edge hn hn14 hp hq he
  clear hn he
  unfold cap at *
  omega

theorem paired_profile_allowed {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    pairedProfile (levels n) ∈ allowedProfiles := by
  have hp := paired_bounds hij hj hbad
  refine mem_filter.mpr ⟨paired_profile_mem hp,?_⟩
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
  obtain ⟨hl,hA,hB,hC,hD⟩ := reconstruct_bounds hp htr
  have hm := levels_max ((by decide : 9 ≤ 14).trans hn14)
  have upper {x y : ℕ} (hx : x ≤ cap y) (hy : y ≤ 999999) : x ≤ 4482332 := by
    clear * - hx hy
    unfold cap at hx
    omega
  refine ⟨hl,⟨upper hA hm.1,upper hB hm.2.1,upper hC hm.2.2.1,upper hD hm.2.2.2⟩,
    transfer_cut (p:=3) (q:=5) hn hn14 (by decide) (by decide) (by decide +kernel) hB hC,
    transfer_cut (p:=2) (q:=7) hn hn14 (by decide) (by decide) (by decide +kernel) hA hD,
    transfer_cut (p:=3) (q:=5) hn hn14 (by decide) (by decide) (by decide +kernel) hB hC,
    transfer_cut (p:=5) (q:=7) hn hn14 (by decide) (by decide) (by decide +kernel) hC hD,
    transfer_cut (p:=3) (q:=5) hn hn14 (by decide) (by decide) (by decide +kernel) hB hC,
    transfer_cut (p:=2) (q:=3) hn hn14 (by decide) (by decide) (by decide +kernel) hA hB,
    transfer_cut (p:=5) (q:=7) hn hn14 (by decide) (by decide) (by decide +kernel) hC hD,
    transfer_cut (p:=5) (q:=7) hn hn14 (by decide) (by decide) (by decide +kernel) hC hD,
    transfer_cut (p:=3) (q:=7) hn hn14 (by decide) (by decide) (by decide +kernel) hB hD,
    transfer_cut (p:=2) (q:=3) hn hn14 (by decide) (by decide) (by decide +kernel) hA hB,
    transfer_cut (p:=3) (q:=5) hn hn14 (by decide) (by decide) (by decide +kernel) hB hC,
    transfer_cut (p:=2) (q:=7) hn hn14 (by decide) (by decide) (by decide +kernel) hA hD,
    transfer_cut (p:=3) (q:=5) hn hn14 (by decide) (by decide) (by decide +kernel) hB hC,
    transfer_cut (p:=5) (q:=7) hn hn14 (by decide) (by decide) (by decide +kernel) hC hD,
    transfer_cut (p:=3) (q:=5) hn hn14 (by decide) (by decide) (by decide +kernel) hB hC,
    transfer_cut (p:=3) (q:=5) hn hn14 (by decide) (by decide) (by decide +kernel) hB hC,
    transfer_cut (p:=5) (q:=7) hn hn14 (by decide) (by decide) (by decide +kernel) hC hD,
    transfer_cut (p:=3) (q:=5) hn hn14 (by decide) (by decide) (by decide +kernel) hB hC,
    transfer_cut (p:=3) (q:=5) hn hn14 (by decide) (by decide) (by decide +kernel) hB hC,
    transfer_cut (p:=2) (q:=3) hn hn14 (by decide) (by decide) (by decide +kernel) hA hB,
    transfer_cut (p:=3) (q:=5) hn hn14 (by decide) (by decide) (by decide +kernel) hB hC,
    transfer_cut (p:=5) (q:=7) hn hn14 (by decide) (by decide) (by decide +kernel) hC hD,
    transfer_cut (p:=3) (q:=5) hn hn14 (by decide) (by decide) (by decide +kernel) hB hC⟩

theorem count_with_profiles {s : Finset ℕ} (placements : List Quad)
    (hc : ∀ n ∈ s, residues n 3 ∈ placements)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 7 * (placements.length * 551) := by
  refine by_class (u:=placements.toFinset) (v:=allowedProfiles)
    (fun n => residues n 3) (fun n => pairedProfile (levels n)) placements.length 551
    placements.toFinset_card_le allowedProfiles_card.le ?_ ?_ ?_
  · intro n hn
    exact List.mem_toFinset.mpr (hc n hn)
  · intro n hn
    obtain ⟨j,hij,hj,h⟩ := hbad n hn
    exact paired_profile_allowed hij hj h
  intro t hsub heq
  refine paired_chains_small ?_ ?_ ?_
  · intro n hn
    obtain ⟨j,hij,hj,_⟩ := hbad n (hsub hn)
    omega
  · intro n hn m hm hlt
    obtain ⟨j,hij,hj,h⟩ := hbad n (hsub hn)
    obtain ⟨k,hik,hk,h'⟩ := hbad m (hsub hm)
    exact growth_paired hij hj h hik hk h' hlt (heq n hn m hm).1 (heq n hn m hm).2
  · intro n hn m hm r hr hl hu
    obtain ⟨j,hij,hj,h⟩ := hbad n (hsub hn)
    obtain ⟨k,hik,hk,h'⟩ := hbad m (hsub hm)
    exact abs_gap hij hj h hik hk h' (heq n hn m hm).1
      (paired_overlap (paired_bounds hij hj h) (paired_bounds hik hk h') (heq n hn m hm).2) hr hl hu

end Erdos699.Peaks.Eight
