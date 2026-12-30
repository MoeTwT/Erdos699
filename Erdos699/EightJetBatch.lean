module

public import Erdos699.EightJetBatchWeights
public import Erdos699.EightJetWitness

/-! # Exact packed tests of all local Taylor coefficients at a set of sites -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Batch
open Finset MvPolynomial Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 2800000

def admissible (p n : ℕ) (m : Table) : Bool :=
  decide (n*n*(p*p) < 2^32 ∧ m.length ≤ n) &&
  m.all fun row => decide (row.length ≤ n) && row.all fun x => decide (x < p)

def along (p n b v : ℕ) (M : List ℕ) : List ℕ :=
  let w := backward n (power p b v)
  M.map fun row => dot p n row w

def evalPacked (p n : ℕ) (M : List ℕ) (a b u v : ℕ) : ℕ :=
  dot p n (block (along p n b v M)) (backward n (power p a u))

def checks (p n : ℕ) (S : Sites) (m : Table) (goal : ℕ → ℕ → ℕ → ℕ → ℕ) : Bool :=
  admissible p n m &&
  let M := m.map block
  S.all fun z =>
    let r := z.2.2
    (List.range r).all fun v =>
      (List.range (r-v)).all fun u =>
        evalPacked p n M z.1 z.2.1 u v == goal z.1 z.2.1 u v

variable {p n : ℕ} [Fact p.Prime] {m : Table}

private theorem along_get (p n b v i : ℕ) (m : Table) (hi : i < m.length) :
    (along p n b v (m.map block)).getD i 0 =
    dot p n (block (m.getD i [])) (backward n (power p b v)) := by
  simp only [along,List.map_map]
  rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,List.getD_eq_getElem _ _ hi]
  rfl

theorem evalPacked_sound (h : admissible p n m = true) (a b : ℕ) (e : Exponent) :
    (evalPacked p n (m.map block) a b (e 0) (e 1) : ZMod p) =
    (translate ![(a:ZMod p),(b:ZMod p)] (polyTable p m)).coeff e := by
  have hp := (Fact.out : p.Prime).pos
  simp only [admissible, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have hn : (along p n b (e 1) (m.map block)).length = m.length := by simp [along]
  have hu : ∀ i < (along p n b (e 1) (m.map block)).length,
      (along p n b (e 1) (m.map block)).getD i 0 < p := by
    rw [hn]
    intro i hi
    rw [along_get _ _ _ _ _ _ hi]
    exact Nat.mod_lt _ hp
  unfold evalPacked
  rw [dot_spec _ _ _ _ (hn.trans_le h.1.2) hu (fun j _ => power_lt _ _ _ _ hp) h.1.1,
    hn,ZMod.natCast_mod,Nat.cast_sum,translated_table]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hm : m.getD i [] ∈ m := by rw [List.getD_eq_getElem _ _ hi'];exact List.getElem_mem _
  obtain ⟨hl,hc⟩ := h.2 _ hm
  have hd (j) (hj : j < (m.getD i []).length) : (m.getD i []).getD j 0 < p := by
    rw [List.getD_eq_getElem _ _ hj]
    exact hc _ (List.getElem_mem _)
  rw [along_get _ _ _ _ _ _ hi',dot_spec _ _ _ _ hl hd (fun j _ => power_lt _ _ _ _ hp) h.1.1,
    Nat.cast_mul,ZMod.natCast_mod,Nat.cast_sum]
  simp only [Nat.cast_mul]

theorem checks_sound (S : Sites) (goal : ℕ → ℕ → ℕ → ℕ → ℕ) (F : Plane (ZMod p))
    (hg : ∀ (a b : ℕ) (e : Exponent),
      (goal a b (e 0) (e 1) : ZMod p) =
        (translate ![(a:ZMod p),(b:ZMod p)] F).coeff e)
    (h : checks p n S m goal = true) (j : Fin S.length) :
    F - polyTable p m ∈ pointIdeal (fun i => (coords S j i : ZMod p)) ^ orders S j := by
  let w := fun i => (coords S j i : ZMod p)
  let G := F - polyTable p m
  obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp h
  have ht (e : Exponent) (he : e.degree < orders S j) :
      (translate w G).coeff e = 0 := by
    rw [degree_two] at he
    change e 0 + e 1 < S[j].2.2 at he
    have hz := List.all_eq_true.mp hc S[j] (List.getElem_mem _)
    have hv := List.all_eq_true.mp hz (e 1) (List.mem_range.mpr (by omega))
    have hu := eq_of_beq (List.all_eq_true.mp hv (e 0) (List.mem_range.mpr (by omega)))
    have heq := congrArg (Nat.cast : ℕ → ZMod p) hu
    rw [evalPacked_sound ha,hg] at heq
    have hw : w = ![(S[j].1:ZMod p),(S[j].2.1:ZMod p)] := by
      funext i
      fin_cases i <;> rfl
    rw [hw,show G = F - polyTable p m from rfl,map_sub,AddMonoidAlgebra.coeff_sub,sub_apply,heq,sub_self]
  have ht' := (mem_pow_idealOfVars_iff' (orders S j) (translate w G)).mpr ht
  rw [← map_pointIdeal,← Ideal.map_pow] at ht'
  obtain ⟨H,hH,he⟩ := (Ideal.mem_map_iff_of_surjective _ (translate w).surjective).mp ht'
  change G ∈ pointIdeal w ^ orders S j
  exact (translate w).injective (show translate w H = translate w G from he) ▸ hH

def target (p d i a b u v : ℕ) := power p a u (d+1-i) * power p b v i % p

theorem monomial_witness {d : ℕ} {S : Sites} {i : ℕ} (m : Table)
    (h : (fits d m && checks p (d+1) S m (target p d i)) = true) :
    X 0 ^ (d+1-i) * X 1 ^ i ∈
      represented (fun j z => (coords S j z : ZMod p)) (orders S) d := by
  obtain ⟨hd,ht⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨polyTable p m, fits_sound hd, checks_sound S _ _ ?_ ht⟩
  intro a b e
  rw [target,ZMod.natCast_mod,Nat.cast_mul,translated_power]

theorem table_sound {d : ℕ} {S : Sites} (m : Table)
    (h : checks p (d+1) S m (fun _ _ _ _ => 0) = true) (j : Fin S.length) :
    polyTable p m ∈ pointIdeal (fun i => (coords S j i : ZMod p)) ^ orders S j := by
  have ht := checks_sound S _ 0 (by intros; simp) h j
  simpa using ht

end Erdos699.JetCover.LineReduction.Batch
