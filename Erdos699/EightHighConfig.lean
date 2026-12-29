module

public import Erdos699.EightHighCharge
public import Erdos699.EightMultiGrid
public import Erdos699.EightContactRows
public import Erdos699.EightMoreFast
import all Erdos699.EightWideLineTrim

/-! # Restricting the four occupied sections

The occupied rows may be trimmed independently to their lower bounds.
The free sections, including all their moment identities, are kept intact.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open MvPolynomial Finset Nine Wide
set_option Elab.async false
set_option maxHeartbeats 2500000

def targets (d : ℕ) : List Quad :=
  match d with
  | 14 => [⟨3,4,4,5⟩, ⟨4,4,4,4⟩, ⟨5,3,6,2⟩]
  | 15 => [⟨3,5,4,5⟩, ⟨4,5,4,4⟩, ⟨5,3,6,3⟩]
  | 16 => [⟨4,5,4,5⟩, ⟨4,5,5,4⟩, ⟨5,3,7,3⟩, ⟨5,4,5,4⟩, ⟨5,6,3,5⟩]
  | 17 => [⟨3,5,5,6⟩, ⟨4,5,4,6⟩, ⟨5,5,4,5⟩, ⟨5,6,3,6⟩, ⟨6,3,7,3⟩]
  | 18 => [⟨4,5,5,6⟩, ⟨5,5,5,5⟩, ⟨5,6,4,6⟩, ⟨5,7,3,6⟩, ⟨7,3,8,3⟩]
  | 19 => [⟨4,6,5,6⟩, ⟨5,6,5,5⟩, ⟨5,7,4,6⟩, ⟨6,4,8,3⟩, ⟨6,5,6,5⟩, ⟨6,7,3,7⟩]
  | 20 => [⟨5,6,5,6⟩, ⟨5,6,6,5⟩, ⟨5,7,4,6⟩, ⟨6,5,6,5⟩, ⟨7,4,8,4⟩]
  | _ => []

def mass (d : ℕ) (v : Quad) := 4*d+v.a+v.b+v.c+v.d

def small (d : ℕ) (v : Quad) := limit d (threshold d) - (threshold d-1)*mass d v

def totalAt (d : ℕ) (v : Quad) : ℕ → ℕ
  | 0 => v.c
  | 1 => v.b
  | 2 => v.d
  | 5 => v.a
  | _ => d

theorem get_target {d : ℕ} {u : Quad} (hd : 14 ≤ d) (h : HighOrders d u) :
    d ∈ ([14,15,16,17,18,19,20] : List ℕ) ∧ ∃ v ∈ targets d, v.LE u := by
  unfold HighOrders at h
  split at h <;> try contradiction
  all_goals try omega
  all_goals
    refine ⟨by decide,?_⟩
    simp only [targets,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,
      exists_eq_left]
    exact h

theorem good_target {d : ℕ} {v : Quad} (hd : d ∈ ([14,15,16,17,18,19,20] : List ℕ))
    (hv : v ∈ targets d) :
    5*d+2 ≤ mass d v ∧ 2 ≤ v.c ∧ 1 ≤ v.a ∧ 1 ≤ v.b ∧ 1 ≤ v.d :=
  (by decide +kernel : ∀ d ∈ ([14,15,16,17,18,19,20] : List ℕ),
    ∀ v ∈ targets d, 5*d+2 ≤ mass d v ∧ 2 ≤ v.c ∧ 1 ≤ v.a ∧ 1 ≤ v.b ∧ 1 ≤ v.d)
      d hd v hv

def extra (q m : ℕ) := 2*m-(2*q+1)

def foldRow (f : ℕ → ℕ) (r : Row) :=
  f r.a + f r.b + f r.c + f r.d + f r.e + f r.f + f r.g + f r.h

def load (q : ℕ) := foldRow (extra q)

def foldGrid (f : Row → ℕ) (w : Grid) :=
  f w.r0 + f w.r1 + f w.r2 + f w.r3 + f w.r4 + f w.r5 + f w.r6 + f w.r7

structure Config (d : ℕ) (v : Quad) (w : Grid) : Prop where
  rows : ∀ t < 8, (w.get t).total = totalAt d v t
  shape : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0
  count : foldGrid Row.count w ≤ 24
  energy : foldGrid (load (threshold d)) w ≤ small d v
  moments : w.r6.first + 2*w.r3.first = 3*w.r4.first ∧
    w.r7.first + 3*w.r3.first = 4*w.r4.first ∧
    w.r7.second + 2*w.r4.second = w.r3.second + 2*w.r6.second
  pass : Wide.passes d w = true

theorem fold_grid {g : ℕ → ℕ → ℕ} {P : Finset GridPt}
    (hs : ∀ p ∈ P, p.1 < 8 ∧ p.2 ≤ p.1)
    (hz : ∀ p : GridPt, p ∉ P → g p.1 p.2 = 0)
    (f : ℕ → ℕ) (hf : f 0 = 0) :
    (∑ p ∈ P, f (g p.1 p.2)) = foldGrid (foldRow f) (Multi.toGrid g) := by
  have hsub : P ⊆ range 8 ×ˢ range 8 := by
    intro p hp
    obtain ⟨ha,hb⟩ := hs p hp
    exact mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr (by omega)⟩
  rw [sum_subset hsub (by intro p _ hn;rw [hz p hn,hf]),sum_product]
  simp only [sum_range_succ,range_zero,sum_empty,zero_add]
  rfl

theorem configure {F : Biv} {μ : GridPt → ℕ} {P : Finset GridPt} {d : ℕ} {v : Quad}
    (hf : Prime F) (hd : F.totalDegree = d)
    (hds : d ∈ ([14,15,16,17,18,19,20] : List ℕ)) (hv : v ∈ targets d)
    (hp : P.card = 24) (hs : ∀ p ∈ P, p.1 < 8 ∧ p.2 ≤ p.1)
    (hz : ∀ p, p ∉ P → μ p = 0)
    (hm : ∀ p, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hfree : FullRows (sectionOrder μ) d)
    (hocc : v.LE ⟨sectionOrder μ 5,sectionOrder μ 1,sectionOrder μ 0,sectionOrder μ 2⟩) :
    ∃ w, Config d v w := by
  have hlo : 2 ≤ d := by simp at hds; omega
  have hdeg : d ∈ degrees := by simp [degrees] at hds ⊢;omega
  have htar (t) (ht : t < 8) : totalAt d v t ≤ ∑ s ∈ range 8, μ (t,s) := by
    have hc : totalAt d v t ≤ sectionOrder μ t := by
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 5 ∨ t ∈ ({3,4,6,7} : Finset ℕ)
        by simp;omega) with rfl|rfl|rfl|rfl|h
      · exact hocc.2.2.1
      · exact hocc.2.1
      · exact hocc.2.2.2
      · exact hocc.1
      rw [hfree t h]
      simp at h
      rcases h with rfl|rfl|rfl|rfl <;> exact le_rfl
    exact hc.trans (sum_le_sum_of_subset (range_mono (by omega : t+1 ≤ 8)))
  have hchoose (t : ℕ) : ∃ g : ℕ → ℕ, (∀ s, g s ≤ μ (t,s)) ∧
      (t < 8 → ∑ s ∈ range 8, g s = totalAt d v t) := by
    by_cases ht : t < 8
    · obtain ⟨g,hg,he⟩ := trim_row (fun s => μ (t,s)) _ _ (htar t ht)
      exact ⟨g,hg,fun _ => he⟩
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,fun h => (ht h).elim⟩
  choose g hg ht using hchoose
  let w := Multi.toGrid g
  let u := fun p : GridPt => g p.1 p.2
  have hu (p : GridPt) (hn : p ∉ P) : g p.1 p.2 = 0 :=
    Nat.eq_zero_of_le_zero ((hg p.1 p.2).trans_eq (hz p hn))
  have hw (t) (ht' : t < 8) : (w.get t).total = totalAt d v t :=
    (Multi.toGrid_total _ ht').trans (ht t ht')
  have hfull : w.Full d := by
    intro t h
    rw [hw t (by simp at h;omega)]
    simp at h
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  have hjets : w.Jets F := by
    intro t ht' s hs' e he
    rw [Multi.toGrid_entry _ ht' hs'] at he
    exact hm (t,s) e (he.trans_le (hg t s))
  have hsum : (∑ p ∈ P, u p) = mass d v := by
    have he := fold_grid hs hu id rfl
    change (∑ p ∈ P, u p) = foldGrid Row.total w at he
    rw [he,foldGrid]
    have h0 : w.r0.total = v.c := hw 0 (by decide)
    have h1 : w.r1.total = v.b := hw 1 (by decide)
    have h2 : w.r2.total = v.d := hw 2 (by decide)
    have h5 : w.r5.total = v.a := hw 5 (by decide)
    have h3 : w.r3.total = d := hw 3 (by decide)
    have h4 : w.r4.total = d := hw 4 (by decide)
    have h6 : w.r6.total = d := hw 6 (by decide)
    have h7 : w.r7.total = d := hw 7 (by decide)
    unfold mass
    clear * - h0 h1 h2 h3 h4 h5 h6 h7
    omega
  refine ⟨w,hw,?_,?_,?_,Grid.free_moments hf hd hlo hjets hfull,
    Grid.passes_true hf hd hlo hjets hfull⟩
  · intro t ht' i hi hi'
    rw [Multi.toGrid_entry _ ht' hi']
    exact hu (t,i) (fun h => hi.not_ge (hs _ h).2)
  · have he := fold_grid hs hu (fun x => if x = 0 then 0 else 1) rfl
    refine he.ge.trans ?_
    exact (sum_le_sum (g:=fun _ => 1) (fun _ _ => by split <;> decide)).trans_eq
      (by rw [sum_const,smul_eq_mul,mul_one,hp])
  have hb := charge_bound (P:=P) (μ:=u) hf hd hdeg hp
    (fun p _ e he => hm p e (he.trans_le (hg p.1 p.2)))
    ((good_target hds hv).1.trans_eq hsum.symm)
  unfold charge at hb
  rw [sum_add_distrib,← mul_sum,hsum] at hb
  have he := fold_grid hs hu (extra (threshold d)) (by simp [extra])
  change (∑ p ∈ P, (2*u p - (2*threshold d + 1))) = foldGrid (load (threshold d)) w at he
  rw [he] at hb
  unfold small
  clear * - hb
  omega

end Erdos699.Peaks.Eight.Quint.Geo.High
