module

public import Erdos699.EightEarlyHomogeneous
public import Erdos699.EightSigned

/-!
# A nonvanishing criterion for a pair of interpolation polynomials

Multiply their leading forms by two homogeneous forms to obtain a
polynomial with nonnegative coefficients, including both pure powers.
At a large point its value dominates the two lower-degree remainders.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Homogeneous
open Erdos699.Seven.Jet Erdos699.Seven.Jet.Pack

set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

def high (L : Terms) (D : ℕ) : Terms := L.filter fun t => t.i + t.j == D
def rest (L : Terms) (D : ℕ) : Terms := L.filter fun t => !(t.i + t.j == D)

private theorem high_degree (L : Terms) (D : ℕ) : pureDegree (high L D) D := by
  intro w hw
  exact beq_iff_eq.mp (List.mem_filter.mp hw).2

private theorem rest_degree {L : Terms} {D : ℕ} (h : degree L D) : degree (rest L D) (D-1) := by
  intro w hw
  obtain ⟨hm,he⟩ := List.mem_filter.mp hw
  have := h w hm
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne] at he
  omega

private theorem decompose (L : Terms) (D x y : ℕ) :
    value L x y = value (high L D) x y + value (rest L D) x y := by
  induction L with
  | nil => simp [value,eval,high,rest]
  | cons t L ih =>
    by_cases h : t.i+t.j = D <;>
      simp [high,rest,h,value,eval] at ih ⊢ <;> omega

namespace Form

def lead (F : Form) (D : ℕ) := Form.mk (high F.l D) (high F.r D)
def tail (F : Form) (D : ℕ) := Form.mk (rest F.l D) (rest F.r D)

theorem lead_hom (F : Form) (D : ℕ) : (F.lead D).hom D :=
  ⟨high_degree _ _,high_degree _ _⟩

theorem tail_deg {F : Form} {D : ℕ} (h : F.deg D) : (F.tail D).deg (D-1) :=
  ⟨rest_degree h.1,rest_degree h.2⟩

theorem split_size (F : Form) (D : ℕ) : F.size = (F.lead D).size + (F.tail D).size := by
  simp only [size,lead,tail,weight_value]
  rw [decompose F.l D,decompose F.r D]
  omega

theorem split_val (F : Form) (D x y : ℕ) :
    F.val x y = (F.lead D).val x y + (F.tail D).val x y := by
  simp only [val,lead,tail]
  rw [decompose F.l D,decompose F.r D]
  omega

theorem bound {F : Form} {D x y n : ℕ} (hd : F.deg D) (hx : x ≤ n) (hy : y ≤ n)
    (hn : 0 < n) : (F.val x y).natAbs ≤ F.size * n^D := by
  apply (Int.natAbs_sub_le _ _).trans
  rw [size,add_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  exact Nat.add_le_add (value_bound hd.1 hx hy hn) (value_bound hd.2 hx hy hn)

theorem leading_bound {F : Form} {D x y n : ℕ} (hd : F.deg D) (hx : x ≤ n) (hy : y ≤ n)
    (hn : 0 < n) (h : F.val x y = 0) :
    ((F.lead D).val x y).natAbs ≤ F.size * n^(D-1) := by
  have he := F.split_val D x y
  rw [show (F.lead D).val x y = - (F.tail D).val x y by omega,Int.natAbs_neg]
  exact (bound (tail_deg hd) hx hy hn).trans
    (Nat.mul_le_mul_right _ (by rw [F.split_size D]; omega))

end Form

def target (W : Terms) (D : ℕ) : Form := ⟨⟨D,0,1⟩::⟨0,D,1⟩::W,[]⟩

private theorem target_hom {W : Terms} {D : ℕ} (hw : pureDegree W D) :
    (target W D).hom D := by
  constructor
  · intro w h
    simp only [target,List.mem_cons] at h
    rcases h with rfl|rfl|h
    · exact Nat.add_zero _
    · exact Nat.zero_add _
    exact hw _ h
  intro w h
  exact (List.not_mem_nil h).elim

private theorem target_bound (W : Terms) (D x y : ℕ) :
    (max x y)^D ≤ ((target W D).val x y).natAbs := by
  simp only [target,Form.val,value,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_sub_cancel,pow_zero,mul_one,one_mul,Nat.cast_zero,sub_zero,Int.natAbs_natCast]
  rcases le_total x y with h|h
  · rw [max_eq_right h]
    omega
  rw [max_eq_left h]
  omega

theorem nonzero {F G U V : Form} {W : Terms} {D E B x y : ℕ}
    (hf : F.deg D) (hg : G.deg D) (hd : 0 < D)
    (hu : U.hom E) (hv : V.hom E) (hw : pureDegree W (D+E))
    (hh : F.size * U.size + G.size * V.size + (target W (D+E)).size < B)
    (he : (F.lead D).val B 1 * U.val B 1 + (G.lead D).val B 1 * V.val B 1 =
      (target W (D+E)).val B 1)
    (hn : B ≤ max x y) : F.val x y ≠ 0 ∨ G.val x y ≠ 0 := by
  let R := ((F.lead D).mul U).plus ((G.lead D).mul V)
  have hr : R.hom (D+E) := ((F.lead_hom D).mul hu).plus ((G.lead_hom D).mul hv)
  have hs : R.size + (target W (D+E)).size < B := by
    dsimp only [R]
    rw [Form.size_plus,Form.size_mul,Form.size_mul]
    apply Nat.lt_of_le_of_lt _ hh
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_right _ (by rw [F.split_size D]; omega))
      (Nat.mul_le_mul_right _ (by rw [G.split_size D]; omega))) _
  have ht : R.val B 1 = (target W (D+E)).val B 1 := by
    simpa only [R,Form.val_plus,Form.val_mul] using he
  have hid := Form.same hr (target_hom hw) hs ht x y
  dsimp only [R] at hid
  rw [Form.val_plus,Form.val_mul,Form.val_mul] at hid
  let n := max x y
  have hx : x ≤ n := le_max_left _ _
  have hy : y ≤ n := le_max_right _ _
  have hp : 0 < n := (Nat.zero_le _).trans_lt (hh.trans_le hn)
  by_contra! h
  have hf' := Form.leading_bound hf hx hy hp h.1
  have hg' := Form.leading_bound hg hx hy hp h.2
  have hu' := Form.bound (F:=U) (D:=E) ⟨hu.1.degree,hu.2.degree⟩ hx hy hp
  have hv' := Form.bound (F:=V) (D:=E) ⟨hv.1.degree,hv.2.degree⟩ hx hy hp
  have hb := target_bound W (D+E) x y
  rw [←hid] at hb
  apply (lt_irrefl (n^(D+E)))
  calc
    n^(D+E) ≤ _ := hb.trans (Int.natAbs_add_le _ _)
    _ ≤ F.size * n^(D-1) * (U.size * n^E) + G.size * n^(D-1) * (V.size * n^E) := by
      rw [Int.natAbs_mul,Int.natAbs_mul]
      exact Nat.add_le_add (Nat.mul_le_mul hf' hu') (Nat.mul_le_mul hg' hv')
    _ = (F.size * U.size + G.size * V.size) * n^(D-1+E) := by
      rw [pow_add]; ring
    _ < n * n^(D-1+E) := Nat.mul_lt_mul_of_pos_right
      ((Nat.le_add_right _ _).trans_lt (hh.trans_le hn)) (pow_pos hp _)
    _ = n^(D+E) := by rw [← pow_succ',show D-1+E+1 = D+E by omega]

def tables (L R : Signed.Table) : Form := ⟨terms L,terms R⟩

theorem check {L R P Q : Signed.Table} {U V : Form} {W : Terms}
    {n j D E B A h N : ℕ} {m axis : ℕ → ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hn : 2^N ≤ n) (ha : ∑ s ∈ Finset.range 8, axis s = A)
    (hf : Signed.Good L R D B m axis) (hg : Signed.Good P Q D B m axis)
    (hd : 0 < D) (hh : h+4 ≤ N)
    (hu : U.hom E) (hv : V.hom E) (hw : pureDegree W (D+E))
    (hb : 2^B * U.size + 2^B * V.size + (target W (D+E)).size < 2^h)
    (he : ((tables L R).lead D).val (2^h) 1 * U.val (2^h) 1 +
          ((tables P Q).lead D).val (2^h) 1 * V.val (2^h) 1 =
      (target W (D+E)).val (2^h) 1) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^B * n^(A+A+D) ∧ Covers j (n-j) F m := by
  have ht : (tables L R).size * U.size + (tables P Q).size * V.size +
      (target W (D+E)).size < 2^h := by
    apply Nat.lt_of_le_of_lt _ hb
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_right _ hf.2.2.1) (Nat.mul_le_mul_right _ hg.2.2.1)) _
  have hx : 2^h ≤ max (j-8) (n-j-j) := by
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    rw [pow_add] at h'
    have hy : 0 < 2^h := pow_pos (by decide) _
    have hz : (2:ℕ)^4 = 16 := by decide
    rw [hz] at h'
    have h0 := h'.trans hn
    clear h' hn
    omega
  have hne := nonzero (F:=tables L R) (G:=tables P Q) ⟨hf.1,hf.2.1⟩ ⟨hg.1,hg.2.1⟩
    hd hu hv hw ht he hx
  rcases hne with h|h
  · apply Signed.witness hij hj ha hf
    rw [horner_eval,horner_eval]
    intro e
    exact h (sub_eq_zero.mpr (congrArg Nat.cast e))
  apply Signed.witness hij hj ha hg
  rw [horner_eval,horner_eval]
  intro e
  exact h (sub_eq_zero.mpr (congrArg Nat.cast e))

end Erdos699.Peaks.Eight.Homogeneous
