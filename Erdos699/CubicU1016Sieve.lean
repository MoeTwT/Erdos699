module

public import Erdos699.CubicU1016Ring

/-!
# A simultaneous modular obstruction for the cubic order of discriminant 1016

The exponents of the distinguished element π and the two units are unbounded.
Once the first exponent is at least eight, every modulus in the sieve admits an
exact period in each of the three coordinates. Each stage refines only the
residue classes surviving the earlier necessary conditions.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U1016.Sieve

def modulus : ℕ := 8*3*29*13*73*211

def e : ℤ := 1016
def F (x y : ℤ) : ℤ := x^3+x^2*y-6*x*y^2-2*y^3
def Z (x y : ℤ) : ℤ := 19*x^2+12*x*y+42*y^2

abbrev Box := ℕ × ℕ × ℕ

def point (t : Box) : T :=
  mul (mul (pow pi (8+t.1)) (pow u t.2.1)) (pow v t.2.2)

def lift (a : Box) : T := (a.1,a.2.1,a.2.2)
def reduce (m : ℕ) (a : T) : Box :=
  ((a.1%(m:ℤ)).toNat,(a.2.1%(m:ℤ)).toNat,(a.2.2%(m:ℤ)).toNat)

def act (m : ℕ) (a b : Box) : Box :=
  let z₀ : ℕ := 2
  let z₁ : ℕ := 6
  let z₂ : ℕ := m-1
  let t := a.2.2*b.2.2
  let w := a.2.1*b.2.2+a.2.2*b.2.1+z₂*t
  ((a.1*b.1+z₀*w)%m,(a.1*b.2.1+a.2.1*b.1+z₁*w+z₀*t)%m,
    (a.1*b.2.2+a.2.1*b.2.1+a.2.2*b.1+z₂*w+z₁*t)%m)

def exp (m : ℕ) (a : Box) : ℕ → Box
  | 0 => (1,0,0)
  | n+1 => act m (exp m a n) a

def eval (m : ℕ) (t : Box) : Box :=
  act m (act m (exp m (reduce m pi) (8+t.1))
    (exp m (reduce m u) t.2.1)) (exp m (reduce m v) t.2.2)

def residue (m : ℕ) (w : ℤ) : Bool :=
  (List.range m).any fun t => decide (t*t%m = (w%(m:ℤ)).toNat)

def check (m : ℕ) (t : Box) : Bool :=
  let q := lift (eval m t)
  let x := -q.1
  let y := q.2.1
  let z := Z x y
  decide ((eval m t).2.2%m=0) &&
    if m%2=0 then
      (decide (m<8) || decide (z%8=1)) && residue m (z*(z^2+3*e))
    else residue m (4*z^3-27*e*(F x y)^2+12*e*z)

def expand (r k : Box) (t : Box) : List Box :=
  (List.range k.1).flatMap fun a =>
  (List.range k.2.1).flatMap fun b =>
  (List.range k.2.2).map fun c =>
    (t.1+r.1*a,t.2.1+r.2.1*b,t.2.2+r.2.2*c)

def remainder (t r : Box) : Box := (t.1%r.1,t.2.1%r.2.1,t.2.2%r.2.2)

def periods (m : ℕ) : Box :=
  if m=2 then (2,2,1) else
  if m=4 then (4,4,1) else
  if m=8 then (8,8,2) else
  if m=3 then (8,8,8) else
  if m=29 then (28,14,28) else
  if m=13 then (168,56,168) else
  if m=73 then (72,72,72) else
  if m=211 then (210,210,70) else
  (1,1,1)

def stage (m : ℕ) (r k : Box) (l : List Box) :=
  (l.flatMap (expand r k)).filter (fun t => check m (remainder t (periods m)))

variable {m : ℕ}

private theorem reduce_sound (hm : 0 < m) (a : T) : Cong m (lift (reduce m a)) a := by
  have h (x : ℤ) : ((x%(m:ℤ)).toNat:ℤ) ≡ x [ZMOD (m:ℤ)] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (m:ℤ) ≠ 0))]
    exact Int.mod_modEq _ _
  exact ⟨h _,h _,h _⟩

private theorem act_sound (hm : 0 < m) (a b : Box) :
    Cong m (lift (act m a b)) (mul (lift a) (lift b)) := by
  have h (x : ℕ) : ((x%m:ℕ):ℤ) ≡ (x:ℤ) [ZMOD (m:ℤ)] := by
    rw [Int.natCast_emod]
    exact Int.mod_modEq _ _
  have hc : ((m-1:ℕ):ℤ) ≡ -1 [ZMOD (m:ℤ)] := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    exact Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩
  simp only [Cong,lift,act,mul]
  refine ⟨(h _).trans ?_,(h _).trans ?_,(h _).trans ?_⟩ <;>
    push_cast <;> gcongr

private theorem exp_sound (hm : 0 < m) (a : T) (i : ℕ) :
    Cong m (lift (exp m (reduce m a) i)) (pow a i) := by
  induction i with
  | zero => exact Cong.refl _ _
  | succ i ih => exact (act_sound hm _ _).trans (ih.mul (reduce_sound hm a))

private theorem eval_sound (hm : 0 < m) (t : Box) :
    Cong m (lift (eval m t)) (point t) :=
  (act_sound hm _ _).trans (((act_sound hm _ _).trans
    ((exp_sound hm _ _).mul (exp_sound hm _ _))).mul (exp_sound hm _ _))

private theorem residue_sound {p w : ℤ} (hm : 0 < m) (h : p^2 ≡ w [ZMOD (m:ℤ)]) :
    residue m w = true := by
  let t := (p%(m:ℤ)).toNat
  have ht : (t:ℤ) = p%(m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hl := Int.emod_lt_of_pos p (show 0 < (m:ℤ) by omega)
  have hh : (t:ℤ) ≡ p [ZMOD (m:ℤ)] := by rw [ht]; exact Int.mod_modEq _ _
  have he := ((hh.pow 2).trans h).eq
  rw [sq,← Int.natCast_mul,← Int.natCast_emod] at he
  exact List.any_eq_true.mpr ⟨t,List.mem_range.mpr (by omega),decide_eq_true (by omega)⟩

def Witness (t : Box) : Prop :=
  ∃ x y z p q : ℤ, Cong modulus (-x,y,0) (point t) ∧
    Z x y = z ∧ z%8=1 ∧
    4*z^3-27*e*(F x y)^2+12*e*z=p^2 ∧ 64 ∣ z*(z^2+3*e)-q^2

private theorem Z_cong {x y X Y : ℤ} (hx : x ≡ X [ZMOD (m:ℤ)])
    (hy : y ≡ Y [ZMOD (m:ℤ)]) : Z x y ≡ Z X Y [ZMOD (m:ℤ)] := by
  unfold Z; gcongr

private theorem F_cong {x y X Y : ℤ} (hx : x ≡ X [ZMOD (m:ℤ)])
    (hy : y ≡ Y [ZMOD (m:ℤ)]) : F x y ≡ F X Y [ZMOD (m:ℤ)] := by
  unfold F; gcongr

private theorem check_sound {t r : Box} (hw : Witness t)
    (hm : 0 < m) (hd : m ∣ modulus) (he : m%2=0 → m ∣ 64 ∧ (m<8 ∨ 8 ∣ m))
    (hc : Cong m (point t) (point r)) : check m r = true := by
  obtain ⟨x,y,z,p,q,hc',hz,h8,hp,hq⟩ := hw
  let a := lift (eval m r)
  have h : Cong m (-x,y,0) a := ((hc'.of_dvd hd).trans hc).trans (eval_sound hm r).symm
  have hx : x ≡ -a.1 [ZMOD (m:ℤ)] := by simpa using h.1.neg
  have hy : y ≡ a.2.1 [ZMOD (m:ℤ)] := h.2.1
  have hz' : z ≡ Z (-a.1) a.2.1 [ZMOD (m:ℤ)] := hz ▸ Z_cong hx hy
  have hf := F_cong hx hy
  unfold check
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,?_⟩
  · have hu : ((eval m r).2.2:ℤ) ≡ 0 [ZMOD (m:ℤ)] := h.2.2.symm
    have hm' : (m:ℤ) ∣ ((eval m r).2.2:ℤ) := Int.modEq_zero_iff_dvd.mp hu
    exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast hm')
  split
  · rename_i hm2
    obtain ⟨h64,h8m⟩ := he hm2
    refine Bool.and_eq_true_iff.mpr ⟨?_,residue_sound (p:=q) hm ?_⟩
    · rcases h8m with h8m|h8m
      · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true h8m))
      have hmod := hz'.of_dvd (show (8:ℤ) ∣ m by exact_mod_cast h8m)
      exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (hmod.eq.symm.trans h8)))
    · apply (Int.modEq_iff_dvd.mpr
        (show (m:ℤ) ∣ z*(z^2+3*e)-q^2 from (show (m:ℤ) ∣ 64 by exact_mod_cast h64).trans hq)).trans
      exact hz'.mul ((hz'.pow 2).add_right _)
  · apply residue_sound (p:=p) hm
    rw [← hp]
    exact (((hz'.pow 3).mul_left 4).sub ((hf.pow 2).mul_left _)).add (hz'.mul_left _)

/-- A checked equality at the head of a sequence gives periodicity forever. -/
private theorem periodic {P : T} {i d : ℕ} (hm : 0 < m)
    (h : exp m (reduce m P) (i+d) = exp m (reduce m P) i) (n : ℕ) :
    Cong m (pow P (i+n)) (pow P (i+n%d)) := by
  have hbase : Cong m (pow P (i+d)) (pow P i) := by
    have hx := exp_sound hm P (i+d)
    rw [h] at hx
    exact hx.symm.trans (exp_sound hm P i)
  have hc (q : ℕ) : Cong m (pow P (i+d*q)) (pow P i) := by
    induction q with
    | zero => simp only [Nat.mul_zero,Nat.add_zero]; exact .refl _ _
    | succ q ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,pow_add]
      refine (ih.mul (Cong.refl m (pow P d))).trans ?_
      rw [← pow_add]
      exact hbase
  have hr := (hc (n/d)).mul (Cong.refl m (pow P (n%d)))
  rw [← pow_add,← pow_add,Nat.add_assoc, Nat.add_comm (d*(n/d)),Nat.mod_add_div] at hr
  exact hr

def refineBox (r k : Box) : Box := (r.1*k.1,r.2.1*k.2.1,r.2.2*k.2.2)

def cycle (m : ℕ) (d : Box) : Bool :=
  decide (exp m (reduce m pi) (8+d.1) = exp m (reduce m pi) 8 ∧
    exp m (reduce m u) (0+d.2.1) = exp m (reduce m u) 0 ∧
    exp m (reduce m v) (0+d.2.2) = exp m (reduce m v) 0)

private theorem point_cycle {d : Box} (hm : 0 < m) (h : cycle m d = true) (t : Box) :
    Cong m (point t) (point (remainder t d)) := by
  obtain ⟨hp,hu,hv⟩ := of_decide_eq_true h
  have hb := periodic hm hu t.2.1
  have hc := periodic hm hv t.2.2
  simp only [Nat.zero_add] at hb hc
  exact ((periodic hm hp t.1).mul hb).mul hc

private theorem expand_one {r k : ℕ} (hr : 0 < r) (hk : 0 < k) (n : ℕ) :
    ∃ i ∈ List.range k, n%(r*k) = n%r + r*i := by
  let z := n%(r*k)
  refine ⟨z/r,List.mem_range.mpr ((Nat.div_lt_iff_lt_mul hr).mpr ?_),?_⟩
  · rw [Nat.mul_comm k r]
    exact Nat.mod_lt _ (Nat.mul_pos hr hk)
  · have h := Nat.mod_add_div z r
    unfold z at h ⊢
    rw [Nat.mod_mod_of_dvd n (dvd_mul_right _ _)] at h
    exact h.symm

def positive (r : Box) : Prop := 0 < r.1 ∧ 0 < r.2.1 ∧ 0 < r.2.2

private theorem expand_mem {r k : Box} (hr : positive r) (hk : positive k) (t : Box) :
    remainder t (refineBox r k) ∈ expand r k (remainder t r) := by
  obtain ⟨a,ha,ha'⟩ := expand_one hr.1 hk.1 t.1
  obtain ⟨b,hb,hb'⟩ := expand_one hr.2.1 hk.2.1 t.2.1
  obtain ⟨c,hc,hc'⟩ := expand_one hr.2.2 hk.2.2 t.2.2
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,
    List.mem_map.mpr ⟨c,hc,?_⟩⟩⟩
  exact Prod.ext ha'.symm (Prod.ext hb'.symm hc'.symm)

abbrev Plan := List (ℕ × Box)

def valid (r : Box) : Plan → Bool
  | [] => true
  | (m,k)::l =>
    decide (0 < m ∧ m ∣ modulus ∧ (m%2=0 → m ∣ 64 ∧ (m<8 ∨ 8 ∣ m)) ∧
      (periods m).1 ∣ r.1*k.1 ∧ (periods m).2.1 ∣ r.2.1*k.2.1 ∧
      (periods m).2.2 ∣ r.2.2*k.2.2 ∧ 0 < k.1 ∧ 0 < k.2.1 ∧ 0 < k.2.2) &&
    cycle m (periods m) && valid (refineBox r k) l

def run (r : Box) (l : List Box) : Plan → List Box
  | [] => l
  | (m,k)::p => run (refineBox r k) (stage m r k l) p

private theorem run_sound {t : Box} (h : Witness t) (p : Plan) {r : Box} {l : List Box}
    (hr : positive r) (hl : remainder t r ∈ l) (hv : valid r p = true) :
    run r l p ≠ [] := by
  induction p generalizing r l with
  | nil =>
    intro he
    change l = [] at he
    rw [he] at hl
    exact List.not_mem_nil hl
  | cons u p ih =>
    obtain ⟨m,k⟩ := u
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hm,hd,he,ha,hb,hc,hk⟩,hcy⟩,hv'⟩ := hv
    have hh : positive (refineBox r k) := ⟨Nat.mul_pos hr.1 hk.1,
      Nat.mul_pos hr.2.1 hk.2.1,Nat.mul_pos hr.2.2 hk.2.2⟩
    refine ih (l:=stage m r k l) hh ?_ hv'
    have heq : remainder (remainder t (refineBox r k)) (periods m) = remainder t (periods m) :=
      Prod.ext (Nat.mod_mod_of_dvd _ ha)
        (Prod.ext (Nat.mod_mod_of_dvd _ hb) (Nat.mod_mod_of_dvd _ hc))
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,hl,expand_mem hr hk t⟩,?_⟩
    rw [heq]
    exact check_sound h hm hd he (point_cycle hm hcy t)

private def finish (r : Box) : Plan → Box
  | [] => r
  | (_,k)::p => finish (refineBox r k) p

private theorem split_run (r : Box) (l : List Box) (p q : Plan) :
    run r l (p ++ q) = run (finish r p) (run r l p) q := by
  induction p generalizing r l with
  | nil => rfl
  | cons u p ih =>
    obtain ⟨m,k⟩ := u
    simp only [List.cons_append,run,finish]
    exact ih _ _

set_option maxHeartbeats 32000000
set_option maxRecDepth 40000

private def part1 : Plan := [
    (2,2,2,1),(4,2,2,1),(8,2,2,2),(3,1,1,4)]

private def survivors1 : List Box := [
    (0,7,2),(0,7,3),(0,7,5),(4,3,2),(4,3,3),
    (4,3,5),(2,5,2),(2,5,3),(2,5,5),(6,1,2),
    (6,1,3),(6,1,5),(1,2,2),(1,2,3),(1,2,5),
    (5,6,2),(5,6,3),(5,6,5),(3,0,2),(3,0,3),
    (3,0,5),(7,4,2),(7,4,3),(7,4,5)]

private theorem check1 : run (1,1,1) [(0,0,0)] part1 = survivors1 := by
  decide +kernel

private def part2 : Plan := [
    (29,7,7,7)]

private def survivors2 : List Box := [
    (0,7,42),(0,55,2),(0,55,10),(8,47,18),(8,47,26),
    (8,55,2),(16,47,18),(24,39,34),(32,23,10),(32,23,18),
    (32,31,50),(40,15,26),(40,15,34),(40,23,10),(48,7,42),
    (48,7,50),(48,15,26),(0,7,43),(16,47,19),(40,23,11),
    (48,15,27),(8,15,29),(8,23,21),(16,7,45),(16,15,37),
    (24,7,53),(24,55,5),(40,39,37),(40,47,29),(4,3,50),
    (4,51,10),(4,51,18),(12,43,26),(12,43,34),(12,51,10),
    (20,35,42),(20,35,50),(20,43,26),(28,27,2),(28,27,10),
    (28,35,42),(36,19,18),(36,19,26),(36,27,2),(44,19,18),
    (52,11,34),(12,51,11),(20,43,27),(28,35,43),(44,19,19),
    (12,11,37),(12,19,29),(36,43,29),(36,51,21),(44,35,45),
    (44,43,37),(52,27,5),(52,35,53),(2,5,18),(10,53,34),
    (18,37,10),(18,37,18),(18,45,50),(26,29,26),(26,29,34),
    (26,37,10),(34,21,42),(34,21,50),(34,29,26),(42,13,2),
    (42,13,10),(42,21,42),(50,5,18),(50,5,26),(50,13,2),
    (2,5,19),(26,37,11),(34,29,27),(42,21,43),(2,21,45),
    (2,29,37),(10,13,5),(10,21,53),(26,5,29),(26,53,37),
    (50,29,29),(50,37,21),(6,1,26),(6,49,42),(6,49,50),
    (14,41,2),(14,41,10),(14,49,42),(22,33,18),(22,33,26),
    (22,41,2),(30,33,18),(38,25,34),(46,9,10),(46,9,18),
    (46,17,50),(54,1,26),(54,1,34),(54,9,10),(6,1,27),
    (14,49,43),(30,33,19),(54,9,11),(22,1,29),(22,9,21),
    (30,1,37),(30,49,45),(38,41,5),(38,49,53),(54,25,37),
    (54,33,29),(9,34,2),(33,10,50),(41,2,10),(49,50,26),
    (1,2,35),(1,50,43),(9,42,3),(9,50,51),(17,34,19),
    (17,42,11),(33,18,51),(33,26,43),(9,26,5),(33,2,53),
    (41,50,13),(49,42,29),(5,38,50),(13,30,10),(21,22,26),
    (37,6,2),(5,46,51),(5,54,43),(29,22,43),(29,30,35),
    (37,14,3),(37,22,51),(45,6,19),(45,14,11),(5,30,53),
    (13,22,13),(21,14,29),(37,54,5),(19,24,50),(27,16,10),
    (35,8,26),(51,48,2),(3,0,11),(3,48,19),(19,32,51),
    (19,40,43),(43,8,43),(43,16,35),(51,0,3),(51,8,51),
    (19,16,53),(27,8,13),(35,0,29),(51,40,5),(7,36,26),
    (23,20,2),(47,52,50),(55,44,10),(15,36,43),(15,44,35),
    (23,28,3),(23,36,51),(31,20,19),(31,28,11),(47,4,51),
    (47,12,43),(7,28,29),(23,12,5),(47,44,53),(55,36,13)]

private theorem check2 : run (8,8,8) survivors1 part2 = survivors2 := by
  decide +kernel

private def part3 : Plan := [
    (13,3,1,3)]

private def survivors3 : List Box := [
    (32,23,66),(32,23,122),(144,23,74),(32,31,50),(32,31,162),
    (96,15,26),(96,23,122),(120,15,85),(24,7,109),(116,3,50),
    (116,3,162),(116,51,66),(116,51,122),(60,51,74),(12,43,26),
    (12,51,122),(36,43,85),(108,35,109),(74,37,66),(74,37,122),
    (18,37,74),(74,45,50),(74,45,162),(138,29,26),(138,37,122),
    (66,21,109),(162,29,85),(158,9,66),(158,9,122),(102,9,74),
    (158,17,50),(158,17,162),(54,1,26),(54,9,122),(78,1,85),
    (150,49,109),(153,2,122),(161,50,26),(161,50,138),(1,2,91),
    (121,42,115),(121,50,163),(73,34,19),(89,18,107),(69,30,122),
    (77,22,26),(77,22,138),(5,46,107),(85,30,91),(37,14,115),
    (37,22,163),(157,6,19),(27,16,122),(35,8,26),(35,8,138),
    (115,48,19),(131,32,107),(43,16,91),(163,0,115),(163,8,163),
    (119,36,26),(119,36,138),(111,44,122),(127,44,91),(79,28,115),
    (79,36,163),(31,20,19),(47,4,107)]

private theorem check3 : run (56,56,56) survivors2 part3 = survivors3 := by
  decide +kernel

private def part4 : Plan := [
    (73,3,9,3)]

private def survivors4 : List Box := [
    (200,415,66),(32,471,290),(32,255,218),(200,199,498),(284,3,218),
    (452,451,498),(452,163,66),(284,219,290),(153,282,122),(489,58,290),
    (237,310,290),(405,30,122),(35,232,26),(35,400,194),(203,344,474),
    (451,160,355),(451,328,19),(451,496,187),(299,144,275),(299,312,443),
    (379,16,427),(379,184,91),(379,352,259),(163,112,451),(163,280,115),
    (163,448,283),(163,64,331),(163,232,499),(163,400,163),(287,148,194),
    (287,484,26),(455,92,474),(127,100,259),(127,268,427),(127,436,91),
    (415,28,115),(415,196,283),(415,364,451),(415,148,163),(415,316,331),
    (415,484,499),(199,76,19),(199,244,187),(199,412,355),(47,60,443),
    (47,396,275)]

private theorem check4 : run (168,56,168) survivors3 part4 = survivors4 := by
  decide +kernel

private def part5 : Plan := [
    (211,5,5,5)]

private theorem check5 : run (504,504,504) survivors4 part5 = [] := by
  decide +kernel

private def plan : Plan := part1 ++ (part2 ++ (part3 ++ (part4 ++ part5)))

private theorem valid_plan : valid (1,1,1) plan = true := by
  decide +kernel

-- This verifies the full residue lists, of sizes 24, 180, 68, 46 and 0.
private theorem closed : run (1,1,1) [(0,0,0)] plan = [] := by
  unfold plan
  rw [split_run,check1]
  change run (8,8,8) survivors1 (part2 ++ (part3 ++ (part4 ++ part5))) = []
  rw [split_run,check2]
  change run (56,56,56) survivors2 (part3 ++ (part4 ++ part5)) = []
  rw [split_run,check3]
  change run (168,56,168) survivors3 (part4 ++ part5) = []
  rw [split_run,check4]
  exact check5

theorem no_witness (t : Box) : ¬ Witness t := by
  intro h
  have hl : remainder t (1,1,1) ∈ [(0,0,0)] := by simp [remainder,Nat.mod_one]
  exact run_sound h plan (by unfold positive; decide : positive (1,1,1)) hl valid_plan closed

/-- The hypotheses come from a single pair of coordinates, with no upper
bound on any exponent. In fact the sieve only uses a ≥ 8. -/
theorem exclude {a b c : ℕ} {x y z p q : ℤ} (ha : 36 ≤ a)
    (hc : Cong modulus (-x,y,0)
      (mul (mul (pow pi a) (pow u b)) (pow v c)))
    (hz : Z x y = z) (h8 : z%8=1)
    (hp : 4*z^3-27*e*(F x y)^2+12*e*z=p^2)
    (hq : (64:ℤ) ∣ z*(z^2+3*e)-q^2) : False := by
  apply no_witness (a-8,b,c)
  refine ⟨x,y,z,p,q,?_,hz,h8,hp,hq⟩
  simp only [point, Nat.add_sub_of_le (show 8 ≤ a by omega)]
  exact hc

end Erdos699I3.Hessian.U1016.Sieve
