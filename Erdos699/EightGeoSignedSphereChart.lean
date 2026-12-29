module

public import Erdos699.EightSphereGuards
public import Erdos699.EightGeoSignedDouble
public import Erdos699.EightGeoSignedSphereTree
public import Erdos699.EightGeoSignedSections
public import Erdos699.EightGenusRules

/-! # Combining the lattice certificate with the intersection constraints -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Cut.Sphere
set_option Elab.async false
set_option maxHeartbeats 2000000

structure Chart where
  q : List Row
  v : List Row
  u : List Row
  t : ℕ
  B : ℤ
  l : List Layer
  gs : List Claim
  prices : List (ℕ × ℕ)

def Chart.check (a : Chart) (bound : ℕ) (e c : List Row) :=
  decide (a.q.length = a.l.length) &&
  scaled 36 e a.q a.v a.u &&
  energyCheck bound a.t a.B a.v a.l a.prices c &&
  guards a.v a.l c a.gs

def finish (v : List Row) (pts : List (List ℕ)) (z : Row) (i : ℕ) :=
  decide (i < pts.length ∧ v.map (dotZ z) = (pts.getD i []).map Int.ofNat)

def Chart.traverse (a : Chart) (pts : List (List ℕ)) (tree : Tree) :=
  visit (finish a.v pts) a.l [1] a.B (gates a.gs) tree

theorem Chart.exhaust {x : List ℕ} {e c : List Row} {g : ℕ}
    {a : Chart} {pts : List (List ℕ)} {t : Tree}
    (hx : x.length = 36) (he : Zeros x e) (hc : Holds x c)
    (hg : Price.energy x ≤ g) (ha : a.check g e c = true)
    (ht : a.traverse pts t = true) : x ∈ pts := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨hl,hr⟩,hb⟩,hn⟩ := ha
  have hz : (a.q.map (dot (1::x))).length = a.l.length := by rw [List.length_map,hl]
  have hw := scaled_sound hx he hr
  obtain ⟨i,hi⟩ := visit_sound hz (energy_sound hz hw hc hg hb)
    (guards_sound hz hw hc hn) ht
  simp only [finish,decide_eq_true_eq,hw] at hi
  obtain ⟨h1,h2⟩ := hi
  rw [List.getD_eq_getElem pts [] h1] at h2
  have heq : x = pts[i] := List.map_injective_iff.mpr (show Function.Injective Int.ofNat from
    fun _ _ h => Int.ofNat.inj h) h2
  exact heq.symm ▸ List.getElem_mem h1

end Erdos699.Peaks.Eight.Quint.Geo.Cut.Sphere

namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full18
open Cut CutGrid CrossLines MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 1800000

def Possible (d : ℕ) (μ : GridPt → ℕ) :=
  ∃ s : Bool, ∀ c : Certificate,
    c.valid d (decode (CutGrid.entries μ) s) = true → False

def Classified (d : ℕ) (u : List ℕ) :=
  ∀ s : Bool, ∃ c : Certificate, c.valid d (decode u s) = true

theorem possible_flip {F : Biv} {d : ℕ} {μ : GridPt → ℕ}
    (hf : Prime F) (hd : F.totalDegree = d) (hd3 : 3 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : sectionOrder μ 3 = d) (s : Bool) :
    Possible d (CutGrid.flip μ s) :=
  ⟨s,fun _ hc => reject_entry hf hd hd3 hm hs s hc⟩

theorem exclude {p : Pattern} {u v : Loss} {μ : GridPt → ℕ}
    (h : Conditions 36 μ p u v) (hp : Possible p.d μ)
    {extra : List Extra} {a : Sphere.Chart} {t : Sphere.Tree} {xs : List (List ℕ)}
    (ha : a.check ((p.d-1)*(p.d-2)) (eqs p u v) (rules p u v extra) = true)
    (ht : a.traverse xs t = true)
    (hs : ∀ x ∈ xs, Classified p.d x) : False := by
  have hc : Holds (CutGrid.entries μ) (rules p u v extra) := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact cap_ok h
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
      exact extra_ok h w
  have hx : CutGrid.entries μ ∈ xs :=
    Sphere.Chart.exhaust (by simp [CutGrid.entries,pts]) (eqs_ok h) hc h.energy ha ht
  obtain ⟨s,hh⟩ := hp
  obtain ⟨c,hc⟩ := hs _ hx s
  exact hh c hc

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full18
