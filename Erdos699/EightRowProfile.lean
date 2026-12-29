module

public import Erdos699.EightActiveTwentyFive
public import Erdos699.EightClippedPlans

/-! # Row-by-row support bounds in the genus inequality -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.RowProfile
open MvPolynomial Finset Twelve SignedMoment CutGrid Cut Cut.Active Solo ShortSpan
open Nine (Quad)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2000000000

def bounded (n j : ℕ) (q : List ℕ) :=
  ∀ t < 8, (strongMarks n j t).card ≤ q.getD t 0

def marks (q : List ℕ) := (List.range 8).map fun t =>
  Cut.add [(q.getD t 0 : ℤ)] (Cut.mul (-1) (hor t 0))

def verify (q : List ℕ) (d : ℕ) (m : Quad) :=
  check 36 ((d-1)*(d-2)) (ActiveGrid.eqs d) (Third.cuts d m []) (marks q)

structure Frame (q : List ℕ) (d : ℕ) (μ : GridPt → ℕ) : Prop where
  rows : FullRows (sectionOrder μ) d
  vert : Vertical μ
  axis : ∀ b, ∀ i ≤ 3, mass μ b i ≤ d
  genus : Price.energy (CutGrid.entries μ) ≤ (d-1)*(d-2)
  flags : ∀ t < 8, sectionOrder (fun p => bit (μ p)) t ≤ q.getD t 0

variable {q : List ℕ} {d : ℕ} {μ : GridPt → ℕ} {m : Quad} (h : Frame q d μ)

include h in
theorem reject (hm : m.LE (Third.orders μ)) {p : Tree}
    (hp : verify q d m p = true) : False := by
  refine Active.reject (by simp [CutGrid.entries,pts]) h.genus ?_ ?_ ?_ hp
  · intro r hr
    change val μ r = 0
    rcases List.mem_append.mp hr with hr|hr
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
      have ht' : t ∈ ({3,4,6,7} : Finset ℕ) := by simpa using ht
      rw [val_add,val_const,val_hor0 t (by simp at ht';omega),h.rows t ht']
      omega
    exact verticalEq_ok h.vert r hr
  · intro r hr
    change 0 ≤ val μ r
    simp only [Third.cuts,List.map_nil,List.append_nil,List.mem_append] at hr
    rcases hr with hr|hr
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
      have ht : ∀ z ∈ Third.allLines, z.2 ≤ 3 := by decide
      have hle := h.axis z.1 z.2 (ht z hz)
      rw [Third.upper,val_add,val_const,val_mul,val_col0]
      omega
    simp only [Third.lowers,List.mem_cons,List.not_mem_nil,or_false] at hr
    simp only [Quad.LE,Third.orders] at hm
    rcases hr with rfl|rfl|rfl|rfl <;>
      rw [val_add,val_const,val_hor0 _ (by decide)] <;> omega
  · have he : flags (CutGrid.entries μ) = CutGrid.entries (fun p => bit (μ p)) := by
      simp [flags,CutGrid.entries,Function.comp_def]
    rw [he]
    intro r hr
    change 0 ≤ val (fun p => bit (μ p)) r
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    have hu := List.mem_range.mp ht
    rw [val_add,val_const,val_mul,val_hor0 t hu]
    have := h.flags t hu
    omega

def Excluded (q : List ℕ) := ∀ {μ : GridPt → ℕ} {d : ℕ}, 21 ≤ d → d ≤ 27 →
  Frame q d μ → High.Extended.Orders d (Third.orders μ) → False

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem cap29 (hq : bounded n j q) (hx : Excluded q) (w : GridPt → ℕ)
    (ht : (∑ p ∈ points n j, w p * (w p + 1) / 2) ≤ 460) :
    (∑ p ∈ points n j, w p * TwentyThree.score n j p) ≤ 29000136 := by
  by_contra! hw
  obtain ⟨F,hf,lo,hi,hb,hz⟩ :=
    Raised.twentyseven_of_score hij hj hbad hr (point_bounds hij hj hbad) ht hw
  obtain ⟨hl,μ,hm,hs,ho,hp,h₁,h₂⟩ := High.Extended.sections hij hj hbad hr hf lo hi hb hz
  have he := High.Extended.orders hij hj hbad hr hl hi hp h₁ h₂
  refine hx hl hi ⟨hs,vertical hf rfl (by omega) hm hs,?_,?_,?_⟩ he
  · intro b i hi'
    exact (Nat.le_add_right _ _).trans (Priced.loss_eq hf rfl (by omega) hm b i hi').le
  · exact Priced.energy_flip hij hf rfl (by omega) hz hm false
  intro t ht
  refine le_trans ?_ (hq t ht)
  unfold sectionOrder bit
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  apply card_le_card
  intro s hs
  obtain ⟨hs,hp⟩ := mem_filter.mp hs
  by_contra hn
  exact hp.ne' (ho t ht s hs hn)

end Erdos699.Peaks.Eight.Quint.Geo.RowProfile
