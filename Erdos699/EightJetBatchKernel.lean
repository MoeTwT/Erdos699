module

public import Erdos699.EightJetBatchCache

/-! # Vanishing and prescribed coefficients at every grid site -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Batch
open Finset MvPolynomial Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 2400000

def verify (p n r : ℕ) (W : Lookup) (S : Sites) (m : Table)
    (goal : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Bool :=
  admissible p n m &&
  let M := m.map block
  S.all fun z =>
    let a := z.1
    let b := z.2.1
    let k := z.2.2
    decide (a < 8 ∧ b < 8 ∧ k ≤ r) &&
    (List.range k).all fun v =>
      let t := stage p n M (W b v)
      (List.range (k-v)).all fun u =>
        dot p n t (W a u) == goal a b k u v

variable {p n r : ℕ} [Fact p.Prime] {S : Sites} {W : Lookup} {m : Table}

theorem verify_sound (hv : validate p n r W = true) (F : Plane (ZMod p))
    (goal : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (hg : ∀ (a b k : ℕ) (e : Exponent), e.degree < k →
      (goal a b k (e 0) (e 1) : ZMod p) =
        (translate ![(a:ZMod p),(b:ZMod p)] F).coeff e)
    (h : verify p n r W S m goal = true) (j : Fin S.length) :
    F - polyTable p m ∈ pointIdeal (fun i => (coords S j i : ZMod p)) ^ orders S j := by
  have hw (x u : ℕ) (hx : x < 8) (hu : u < r) : W x u = backward n (power p x u) :=
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hv x (List.mem_range.mpr hx))
      u (List.mem_range.mpr hu))
  unfold verify at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  obtain ⟨ha,hc⟩ := h
  let w := fun i => (coords S j i : ZMod p)
  let G := F - polyTable p m
  have ht (e : Exponent) (he : e.degree < orders S j) :
      (translate w G).coeff e = 0 := by
    have hd := he
    rw [degree_two] at hd
    change e 0 + e 1 < S[j].2.2 at hd
    obtain ⟨⟨hx,hy,hr⟩,hh⟩ := hc S[j] (List.getElem_mem _)
    have heq := hh (e 1) (by omega) (e 0) (by omega)
    rw [hw _ _ hx (by omega),hw _ _ hy (by omega)] at heq
    change evalPacked p n (m.map block) S[j].1 S[j].2.1 (e 0) (e 1) =
      goal S[j].1 S[j].2.1 (orders S j) (e 0) (e 1) at heq
    have hcast := congrArg (Nat.cast : ℕ → ZMod p) heq
    rw [evalPacked_sound ha,hg _ _ _ _ he] at hcast
    have hw' : w = ![(S[j].1:ZMod p),(S[j].2.1:ZMod p)] := by
      funext i
      fin_cases i <;> rfl
    rw [hw',show G = F - polyTable p m from rfl,map_sub,AddMonoidAlgebra.coeff_sub,sub_apply,hcast,sub_self]
  have ht' := (mem_pow_idealOfVars_iff' (orders S j) (translate w G)).mpr ht
  rw [← map_pointIdeal,← Ideal.map_pow] at ht'
  obtain ⟨H,hH,he⟩ := (Ideal.mem_map_iff_of_surjective _ (translate w).surjective).mp ht'
  change G ∈ pointIdeal w ^ orders S j
  exact (translate w).injective (show translate w H = translate w G from he) ▸ hH

theorem fast_table (hv : validate p n r W = true) (m : Table)
    (h : verify p n r W S m (fun _ _ _ _ _ => 0) = true) (j : Fin S.length) :
    polyTable p m ∈ pointIdeal (fun i => (coords S j i : ZMod p)) ^ orders S j := by
  have ht := verify_sound hv 0 _ (by intros; simp) h j
  simpa using ht

end Erdos699.JetCover.LineReduction.Batch
