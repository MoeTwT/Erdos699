module

public import Erdos699.SevenJetGrid

/-!
# Checking homogeneous polynomial identities at one integer point

At a sufficiently large base the values at (base,1) determine the
coefficients. The bound used here is the sum of the absolute heights
of the two sides, allowing differences of nonnegative polynomials.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Homogeneous
open Erdos699.Seven.Jet Finset

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

abbrev Terms := List Term

def value (L : Terms) (x y : ℕ) := eval L (x+8) (y+8)

def pureDegree (L : Terms) (D : ℕ) : Prop := ∀ w ∈ L, w.i+w.j = D

theorem pureDegree.degree {L : Terms} {D : ℕ} (h : pureDegree L D) :
    Erdos699.Seven.Jet.degree L D := fun w hw => (h w hw).le

theorem value_bound {L : Terms} {D x y n : ℕ} (hd : degree L D)
    (hx : x ≤ n) (hy : y ≤ n) (hn : 0 < n) : value L x y ≤ weight L * n^D := by
  induction L with
  | nil => simp [value, eval, weight]
  | cons w L ih =>
    have hs := hd w (by simp)
    have h := ih (fun v hv => hd v (List.mem_cons_of_mem _ hv))
    simp only [value,eval,weight,List.map_cons,List.sum_cons,add_mul,
      Nat.add_sub_cancel] at h ⊢
    refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) h
    apply le_trans _ (Nat.pow_le_pow_right hn hs)
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left hy _)

private def coeff (L : Terms) (i : ℕ) :=
  (L.map fun t => if i = t.i then t.c else 0).sum

private theorem coeff_le (L : Terms) (i : ℕ) : coeff L i ≤ weight L := by
  induction L with
  | nil => simp [coeff, weight]
  | cons w L ih =>
    simp only [coeff,weight,List.map_cons,List.sum_cons] at ih ⊢
    exact Nat.add_le_add (by split <;> omega) ih

private theorem expand {L : Terms} {D : ℕ} (hd : pureDegree L D) (x y : ℕ) :
    value L x y = ∑ i ∈ range (D+1), coeff L i * (x^i * y^(D-i)) := by
  induction L with
  | nil => simp [coeff,value,eval]
  | cons w L ih =>
    have hs := hd w (by simp)
    have hm : w.i ∈ range (D+1) := mem_range.mpr (by omega)
    have h := ih (fun v hv => hd v (List.mem_cons_of_mem _ hv))
    simp only [value,eval,List.map_cons,List.sum_cons,Nat.add_sub_cancel] at h ⊢
    rw [h]
    simp only [coeff,List.map_cons,List.sum_cons,add_mul,sum_add_distrib,
      ite_mul,zero_mul,sum_ite_eq', hm, ↓reduceIte, show D-w.i = w.j by omega]

private theorem unpack {D B : ℕ} {f : ℕ → ℤ} (hb : 0 < B)
    (hc : ∀ i, (f i).natAbs < B)
    (hp : ∑ i ∈ range (D+1), f i * (B:ℤ)^i = 0) (k : ℕ) (hk : k ≤ D) : f k = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hmem : k ∈ range (D+1) := mem_range.mpr (by omega)
    have hd : (B:ℤ)^(k+1) ∣ ∑ i ∈ range (D+1), f i * (B:ℤ)^i := by
      rw [hp]
      exact dvd_zero _
    rw [← add_sum_erase _ _ hmem] at hd
    have hrest : (B:ℤ)^(k+1) ∣ ∑ i ∈ (range (D+1)).erase k, f i * (B:ℤ)^i := by
      apply dvd_sum
      intro i hi
      have hne := (mem_erase.mp hi).1
      rcases lt_or_ge i k with h|h
      · rw [ih _ h (by omega), zero_mul]
        exact dvd_zero _
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : k+1 ≤ i)) _
    have hv := dvd_sub hd hrest
    have hb' : (B:ℤ) ≠ 0 := by omega
    rw [add_sub_cancel_right, pow_succ', mul_dvd_mul_iff_right (pow_ne_zero k hb')] at hv
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (by simpa using hc k)

private theorem recover {L R : Terms} {D B : ℕ} (hl : pureDegree L D)
    (hr : pureDegree R D) (hw : weight L + weight R < B)
    (hp : value L B 1 = value R B 1) (x y : ℕ) : value L x y = value R x y := by
  let f := fun i => (coeff L i : ℤ) - coeff R i
  have hc : ∀ i, (f i).natAbs < B := by
    intro i
    apply (Int.natAbs_sub_le _ _).trans_lt
    simpa only [Int.natAbs_natCast] using
      (Nat.add_le_add (coeff_le L i) (coeff_le R i)).trans_lt hw
  have he : ∑ i ∈ range (D+1), f i * (B:ℤ)^i = 0 := by
    rw [expand hl,expand hr] at hp
    simp only [one_pow,mul_one] at hp
    simp only [f,sub_mul,sum_sub_distrib,←Nat.cast_pow,←Nat.cast_mul,←Nat.cast_sum,hp,sub_self]
  rw [expand hl,expand hr]
  apply sum_congr rfl
  intro i hi
  have h := unpack (by omega) hc he i (by simp at hi; omega)
  unfold f at h
  rw [show coeff L i = coeff R i by omega]

def product (L R : Terms) : Terms :=
  L.flatMap fun a => R.map fun b => ⟨a.i+b.i,a.j+b.j,a.c*b.c⟩

theorem pure_append {L R : Terms} {D : ℕ} (hl : pureDegree L D)
    (hr : pureDegree R D) : pureDegree (L ++ R) D := by
  intro w hw
  exact (List.mem_append.mp hw).elim (hl w) (hr w)

theorem pure_product {L R : Terms} {D E : ℕ} (hl : pureDegree L D)
    (hr : pureDegree R E) : pureDegree (product L R) (D+E) := by
  intro w hw
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hw
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  have := hl a ha
  have := hr b hb
  dsimp
  omega

theorem value_append (L R : Terms) (x y : ℕ) :
    value (L ++ R) x y = value L x y + value R x y := by
  simp only [value,eval,List.map_append,List.sum_append]

theorem value_product (L R : Terms) (x y : ℕ) :
    value (product L R) x y = value L x y * value R x y := by
  induction L with
  | nil => simp [product,value,eval]
  | cons a L ih =>
    rw [show product (a::L) R = _ ++ product L R from List.flatMap_cons,
      value_append, ih]
    simp only [value,eval,List.map_cons,List.sum_cons,Nat.add_sub_cancel,add_mul]
    congr 1
    clear ih
    induction R with
    | nil => simp
    | cons b R ihr =>
      simp only [List.map_cons,List.sum_cons,pow_add]
      rw [ihr]
      ring

theorem weight_value (L : Terms) : weight L = value L 1 1 := by
  simp [value, eval, weight]

structure Form where
  l : Terms
  r : Terms

namespace Form

def val (F : Form) (x y : ℕ) : ℤ := (value F.l x y : ℤ) - value F.r x y
def size (F : Form) := weight F.l + weight F.r
def hom (F : Form) (D : ℕ) : Prop := pureDegree F.l D ∧ pureDegree F.r D
def deg (F : Form) (D : ℕ) : Prop := degree F.l D ∧ degree F.r D

def plus (F G : Form) : Form := ⟨F.l ++ G.l, F.r ++ G.r⟩
def neg (F : Form) : Form := ⟨F.r,F.l⟩
def mul (F G : Form) : Form :=
  ⟨product F.l G.l ++ product F.r G.r, product F.l G.r ++ product F.r G.l⟩

theorem hom.plus {F G : Form} {D : ℕ} (hf : F.hom D) (hg : G.hom D) :
    (F.plus G).hom D := ⟨pure_append hf.1 hg.1,pure_append hf.2 hg.2⟩

theorem hom.neg {F : Form} {D : ℕ} (hf : F.hom D) :
    F.neg.hom D := ⟨hf.2,hf.1⟩

theorem hom.mul {F G : Form} {D E : ℕ} (hf : F.hom D) (hg : G.hom E) :
    (F.mul G).hom (D+E) :=
  ⟨pure_append (pure_product hf.1 hg.1) (pure_product hf.2 hg.2),
   pure_append (pure_product hf.1 hg.2) (pure_product hf.2 hg.1)⟩

theorem val_plus (F G : Form) (x y : ℕ) :
    (F.plus G).val x y = F.val x y + G.val x y := by
  simp only [plus,val,value_append,Nat.cast_add]
  ring

theorem val_neg (F : Form) (x y : ℕ) : F.neg.val x y = -F.val x y := by
  simp only [neg,val]
  ring

theorem val_mul (F G : Form) (x y : ℕ) :
    (F.mul G).val x y = F.val x y * G.val x y := by
  simp only [mul,val,value_append,value_product,Nat.cast_add,Nat.cast_mul]
  ring

theorem size_plus (F G : Form) : (F.plus G).size = F.size + G.size := by
  simp only [plus,size,weight_value,value_append]
  ring

theorem size_neg (F : Form) : F.neg.size = F.size := Nat.add_comm _ _

theorem size_mul (F G : Form) : (F.mul G).size = F.size * G.size := by
  simp only [mul,size,weight_value,value_append,value_product]
  ring

theorem same {F G : Form} {D B : ℕ} (hf : F.hom D) (hg : G.hom D)
    (hh : F.size + G.size < B) (he : F.val B 1 = G.val B 1) (x y : ℕ) :
    F.val x y = G.val x y := by
  let H := F.plus G.neg
  have ht : H.hom D := hf.plus hg.neg
  have hw : H.size < B := by rwa [show H = F.plus G.neg from rfl,
    size_plus,size_neg]
  have hz : H.val B 1 = 0 := by rw [show H = F.plus G.neg from rfl,val_plus,val_neg,he]; ring
  unfold val at hz
  have hm := recover ht.1 ht.2 hw (show value H.l B 1 = value H.r B 1 by omega) x y
  have hp : H.val x y = 0 := by rw [val,hm,sub_self]
  rw [show H = F.plus G.neg from rfl,val_plus,val_neg] at hp
  omega

end Form
end Erdos699.Peaks.Eight.Homogeneous
