module

public import Erdos699.EightGeoSignedSphere
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-! # Exhaustion of integer points in triangular ellipsoids -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Cut.Sphere
set_option Elab.async false
set_option maxHeartbeats 2000000

inductive Tree where
  | stop (i : ℕ)
  | leaf (i : ℕ)
  | scan (lo : ℤ) (cs : List Tree)

abbrev Gates := ℕ → Barrier

def Layer.covers (f : Layer) (z : Row) (b lo hi : ℤ) :=
  decide (f.atZ z (lo-1) ≤ 0 ∧ b < f.cost z (lo-1) ∧
    0 ≤ f.atZ z hi ∧ b < f.cost z hi)

theorem Layer.bounds {f : Layer} {z : Row} {b lo hi k : ℤ} (hh : f.covers z b lo hi = true)
    (hk : f.cost z k ≤ b) : lo ≤ k ∧ k < hi := by
  obtain ⟨h1,h2,h3,h4⟩ := of_decide_eq_true hh
  have ha (u v : ℤ) (hu : u ≤ v) : f.atZ z u ≤ f.atZ z v :=
    add_le_add_left (mul_le_mul_of_nonneg_left hu (by omega)) _
  have hw (u v : ℤ) (h : f.atZ z u * f.atZ z u ≤ f.atZ z v * f.atZ z v) :
      f.cost z u ≤ f.cost z v := by
    simp only [Layer.cost,mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by omega)
  constructor
  · by_contra! h
    apply (not_le.mpr h2)
    apply le_trans _ hk
    apply hw
    have he := ha k (lo-1) (by omega)
    nlinarith
  · by_contra! h
    apply (not_le.mpr h4)
    apply le_trans _ hk
    apply hw
    have he := ha hi k h
    nlinarith

def visit (finish : Row → ℕ → Bool) : List Layer → Row → ℤ → Gates → Tree → Bool
  | l, _, b, g, .stop i => (g i).closed l b
  | [], z, _, _, .leaf i => finish z i
  | f::l, z, b, g, .scan lo cs =>
      f.covers z b lo (lo + cs.length) &&
      (List.range cs.length).all fun i =>
        let k := lo+i
        visit finish l (k::z) (b-f.cost z k)
          (fun j => (g j).next f.w (f.atZ z k)) (cs.getD i (.stop 0))
  | _, _, _, _, _ => false

theorem visit_sound {finish : Row → ℕ → Bool} {l : List Layer} {z q : Row} {b : ℤ}
    {g : Gates} {t : Tree} (hl : q.length = l.length)
    (hb : energy l (q++z) ≤ b) (hg : ∀ i, (g i).holds l (q++z))
    (h : visit finish l z b g t = true) : ∃ i, finish (q++z) i = true := by
  induction l generalizing z q b g t with
  | nil =>
    have hq : q = [] := by simpa using hl
    subst q
    cases t with
    | stop i => exact (Barrier.absurd (hg i) h hb).elim
    | leaf i => exact ⟨i,h⟩
    | scan _ _ => simp [visit] at h
  | cons f l ih =>
    cases t with
    | stop i => exact (Barrier.absurd (hg i) h hb).elim
    | leaf _ => simp [visit] at h
    | scan lo cs =>
      obtain ⟨p,k,rfl⟩ : ∃ (p : Row) (k : ℤ), q = p ++ [k] := by
        cases hr : q.reverse with
        | nil => simp [show q = [] from List.reverse_eq_nil_iff.mp hr] at hl
        | cons k p => exact ⟨p.reverse,k,by rw [← List.reverse_reverse q,hr,List.reverse_cons]⟩
      have hn : p.length = l.length := by simpa using hl
      have he : dotZ (p++k::z) (f.line l.length) = f.atZ z k := by
        rw [← hn,line_eval]
      simp only [List.append_assoc,List.cons_append,List.nil_append] at hb hg ⊢
      rw [energy_cons,he] at hb
      rw [visit,Bool.and_eq_true,List.all_eq_true] at h
      have hk : f.cost z k ≤ b :=
        le_trans (le_add_of_nonneg_right (energy_nonneg l (p++k::z))) hb
      obtain ⟨hlo,hhi⟩ := Layer.bounds h.1 hk
      let i := (k-lo).toNat
      have h1 : i < cs.length := by dsimp [i]; omega
      have h2 : lo + i = k := by dsimp [i]; omega
      have ht := h.2 i (List.mem_range.mpr h1)
      dsimp only at ht
      rw [h2] at ht
      apply ih hn _ _ ht
      · unfold Layer.cost; omega
      · intro j
        have v := Barrier.step (hg j)
        rw [he] at v
        exact v

end Erdos699.Peaks.Eight.Quint.Geo.Cut.Sphere
