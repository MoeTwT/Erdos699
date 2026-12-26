module

public import Erdos699.SevenJetPack
public import Erdos699.FourteenRamp
import all Erdos699.SevenJetPack
import all Erdos699.SevenTaylor
import all Erdos699.SevenJetModel

/-!
# Positive interpolation polynomials in the fourteenth column

Use the variables x−8, y−x. On the triangular grid the second variable
can be negative. Its absolute value is at most 13, so base 14 suffices
in the coefficient bound. Each test checks all jets at a single point.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Interpolation
open Erdos699.Seven.Jet Erdos699.Seven.Jet.Pack Finset Slots

def packed (L : List (List ℕ)) (h r s t : ℕ) : ℕ :=
  let m := 2^(h*r*r)
  L.foldr (fun row u => step m (h*r) (s-8) (8-s) (row.foldr (step m (h*(r+1)) (t-s) (s-t)) 0) u) 0

private theorem packed_mod (L : List (List ℕ)) (h r s t : ℕ) :
    packed L h r s t ≡ horner L (2^(h*r)+(s-8)-(8-s)) (2^(h*(r+1))+(t-s)-(s-t)) [MOD 2^(h*r*r)] := by
  induction L with
  | nil => exact Nat.ModEq.refl _
  | cons row L ih =>
    simp only [packed, horner, List.foldr_cons] at ih ⊢
    apply (step_mod _ _ _ _ _ _).trans
    apply (ih.mul_left _).add
    induction row with
    | nil => exact Nat.ModEq.refl _
    | cons c row ihr =>
      simp only [List.foldr_cons]
      exact (step_mod _ _ _ _ _ _).trans ((ihr.mul_left _).add (Nat.ModEq.refl _))

private theorem mono_le {a : ℤ} (ha : a.natAbs ≤ 13) (n i : ℕ) :
    (mono a n i).natAbs ≤ 14^n := by
  rw [mono, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  by_cases hi : i ≤ n
  · apply le_trans _ (Nat.pow_le_pow_left (by omega : 1+a.natAbs ≤ 14) n)
    rw [add_pow]
    have hs := single_le_sum
      (f := fun j => (1:ℕ)^j * a.natAbs^(n-j) * n.choose j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : i < n+1))
    simpa only [one_pow,one_mul,Nat.cast_id] using hs
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.mul_zero]
    exact Nat.zero_le _

private theorem jet_le {L : List Term} {D : ℕ} (hd : degree L D)
    {a b : ℤ} (ha : a.natAbs ≤ 13) (hb : b.natAbs ≤ 13) (i j : ℕ) :
    (jet L a b i j).natAbs ≤ weight L * 14^D := by
  induction L with
  | nil => simp [jet, weight]
  | cons w L ih =>
    have hw := hd w (by simp)
    have hl := ih (fun v hv => hd v (List.mem_cons_of_mem _ hv))
    simp only [jet, weight, List.map_cons, List.sum_cons, Nat.add_mul] at hl ⊢
    apply (Int.natAbs_add_le _ _).trans
    apply Nat.add_le_add _ hl
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul (mono_le ha _ _) (mono_le hb _ _)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hw

private theorem recover {L : List Term} {a b : ℤ} {D r : ℕ} {B : ℤ}
    (hd : degree L D) (hb : B ≠ 0) (hw : weight L * 14^D < B.natAbs)
    (ha : a.natAbs ≤ 13) (hc : b.natAbs ≤ 13)
    (hp : B^(r*r) ∣ evaluate L (B^r+a) (B^(r+1)+b)) (i j : ℕ) (hi : i+j < r) :
    jet L a b i j = 0 := by
  have hd' : degree L (D+r) := fun w hw => (hd w hw).trans (Nat.le_add_right _ _)
  let S := range (D+r+1) ×ˢ range (D+r+1)
  let f := fun z : ℕ × ℕ => jet L a b z.1 z.2
  have hs : B^(r*r) ∣ ∑ z ∈ S, f z * B^(slot r z) := by
    rw [expansion hd'] at hp
    unfold S
    rw [sum_product]
    have hid (u v : ℕ) : B^(r*(u+v)+v) = (B^r)^u * (B^(r+1))^v := by
      rw [←pow_mul, ←pow_mul, ←pow_add]
      congr 1
      ring
    simp only [f, slot, hid]
    exact hp
  exact unpack hb (fun z => (jet_le hd ha hc z.1 z.2).trans_lt hw) hs (i,j)
    (mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩)
    (small_slot.mpr hi)

def Valid (L : List Term) (s t r : ℕ) : Prop :=
  ∀ i j : ℕ, i+j < r → jet L ((s:ℤ)-8) ((t:ℤ)-s) i j = 0

theorem valid_zero (L : List Term) (s t : ℕ) : Valid L s t 0 := by
  intro i j hij
  omega

theorem valid_of_packed {L : List (List ℕ)} {D h r s t : ℕ}
    (hd : degree (terms L) D) (hb : weight (terms L) * 14^D < 2^h)
    (hst : s+t < 14) (hh : 4 ≤ h) (hp : packed L h r s t = 0) :
    Valid (terms L) s t r := by
  intro i j hij
  have hr : 0 < r := by omega
  have ha : 16 ≤ 2^(h*r) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (hh.trans (Nat.le_mul_of_pos_right _ hr))
  have hd' : 16 ≤ 2^(h*(r+1)) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (hh.trans (Nat.le_mul_of_pos_right _ (by omega)))
  have he := (packed_mod L h r s t).symm
  rw [hp, Nat.modEq_zero_iff_dvd, horner_eval, ← Int.natCast_dvd_natCast,
    cast_eval (by omega) (by omega)] at he
  let B : ℤ := ↑((2:ℕ)^h)
  have hx : ((↑(2^(h*r)+(s-8)-(8-s)+8 : ℕ) : ℤ)-8) = B^r+((s:ℤ)-8) := by
    dsimp only [B]
    rw [← Nat.cast_pow, ← pow_mul]
    omega
  have hy : ((↑(2^(h*(r+1))+(t-s)-(s-t)+8 : ℕ) : ℤ)-8) =
      B^(r+1)+((t:ℤ)-s) := by
    dsimp only [B]
    rw [← Nat.cast_pow, ← pow_mul]
    omega
  have hm : (↑((2:ℕ)^(h*r*r)) : ℤ) = B^(r*r) := by
    dsimp only [B]
    rw [← Nat.cast_pow, ← pow_mul, Nat.mul_assoc]
  rw [hx,hy,hm] at he
  apply recover hd (by dsimp [B]; positivity) _ (by omega) (by omega) he i j (by omega)
  simpa only [B, Int.natAbs_natCast] using hb

theorem divides {L : List Term} {D x y s t q r : ℕ} (hd : degree L D)
    (hx : 8 ≤ x) (hxy : x ≤ y) (hs : s ≡ x [MOD q]) (ht : t ≡ y [MOD q])
    (hv : Valid L s t r) : q^r ∣ eval L x (y-x+8) := by
  have hxq := Nat.modEq_iff_dvd.mp hs
  have hyq := Nat.modEq_iff_dvd.mp ht
  have hdq : (q:ℤ) ∣ ((y:ℤ)-x)-(t-s) := by
    rw [show ((y:ℤ)-x)-(t-s) = ((y:ℤ)-t)-(x-s) by ring]
    exact dvd_sub hyq hxq
  rw [← Int.natCast_dvd_natCast, Nat.cast_pow, cast_eval hx (by omega),
    show (x:ℤ)-8 = (x-s : ℤ)+(s-8) by ring,
    show (↑(y-x+8 : ℕ):ℤ)-8 = ((y:ℤ)-x-(t-s))+(t-s) by omega, expansion hd]
  apply dvd_sum
  intro i _
  apply dvd_sum
  intro j _
  by_cases h : i+j < r
  · rw [hv i j h,zero_mul]
    exact dvd_zero _
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow (q:ℤ) (by omega : r ≤ i+j)).trans
  rw [pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hxq _) (pow_dvd_pow_of_dvd hdq _)

/-- The coordinate factors meet the missing part of each jet order. -/
theorem interpolated {n j D B A M E : ℕ} {axis m pos : ℕ → ℕ} {L : List (List ℕ)}
    (hij : 14 < j) (hj : j ≤ n/2) (ht : ∀ p, pos p < 14)
    (hd : ∀ p, top n 14 p ∣ n-pos p)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 14 ≤ p ∧ p ∣ Nat.gcd (n.choose 14) (n.choose j))
    (hm : ∑ s ∈ range 14, m s = M) (ha : ∑ s ∈ range 14, axis s = A)
    (he : E+(A+A+D) = M)
    (hdegree : degree (terms L) D) (hweight : weight (terms L) ≤ 2^B)
    (hpos : 0 < horner L 0 0)
    (hcheck : ∀ s t : ℕ, s+t < 14 → Valid (terms L) s t (m (s+t) - (axis s + axis t))) :
    n^E ≤ 720720^M * 2^B * ∏ p ∈ indices 14, top n 14 p ^ m (pos p) := by
  let x := j
  let y := n-j
  have hx : 14 < x := hij
  have hxy : x ≤ y := by unfold x y; omega
  have hy : y ≤ n := Nat.sub_le n j
  let F := block x axis * block y axis * eval (terms L) x (y-x+8)
  have hF : 0 < F := by
    rw [horner_eval] at hpos
    exact Nat.mul_pos (Nat.mul_pos (block_pos (by omega) _) (block_pos (by omega) _))
      (hpos.trans_le (Model.lower_eval _))
  have hb : F ≤ 2^B * n^(A+A+D) := by
    have hl := upper hdegree (by omega : x ≤ n) (by omega : y-x+8 ≤ n) (by omega)
    have hu := hl.trans (Nat.mul_le_mul_right _ hweight)
    apply (Nat.mul_le_mul (Nat.mul_le_mul (block_upper (by omega : x ≤ n) ha)
      (block_upper hy ha)) hu).trans_eq
    rw [pow_add, pow_add]
    exact (show ∀ a b c : ℕ, a*a*(b*c) = b*(a*a*c) by intros; ring) _ _ _
  apply weighted hij hj ht hd hbad hm he hF hb
  intro s t q hst hs ht'
  have hu := divides hdegree (by omega : 8 ≤ x) hxy hs ht' (hcheck s t hst)
  apply (pow_dvd_pow q (by omega : m (s+t) ≤ axis s + axis t +
    (m (s+t) - (axis s + axis t)))).trans
  rw [pow_add, pow_add]
  exact mul_dvd_mul (mul_dvd_mul (block_dvd (by omega) hs axis)
    (block_dvd (by omega) ht' axis)) hu

end Erdos699.Peaks.Fourteen.Interpolation
