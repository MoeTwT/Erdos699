module

public import Erdos699.CubicU1384Ring

/-!
# A simultaneous modular obstruction for the cubic order of discriminant 1384

The exponents of the distinguished element π and the two units are unbounded.
Once the first exponent is at least eight, every modulus in the sieve admits an
exact period in each of the three coordinates. Each stage refines only the
residue classes surviving the earlier necessary conditions.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U1384.Sieve

def modulus : ℕ := 8*7*13*337*29*11*17*71

def e : ℤ := 1384
def F (x y : ℤ) : ℤ := x^3-5*x^2*y-2*x*y^2+2*y^3
def Z (x y : ℤ) : ℤ := 31*x^2-8*x*y+34*y^2

abbrev Box := ℕ × ℕ × ℕ

-- Change the generators to reduce the lifts at 7 and 13.
def piShift : T := mul pi (pow v 60)
def uShift : T := mul u (pow v 25)

def point (t : Box) : T :=
  mul (mul (pow piShift (8+t.1)) (pow uShift t.2.1)) (pow v t.2.2)

def lift (a : Box) : T := (a.1,a.2.1,a.2.2)
def reduce (m : ℕ) (a : T) : Box :=
  ((a.1%(m:ℤ)).toNat,(a.2.1%(m:ℤ)).toNat,(a.2.2%(m:ℤ)).toNat)

def act (m : ℕ) (a b : Box) : Box :=
  let z₀ : ℕ := 2*(m-1)
  let z₁ : ℕ := 2
  let z₂ : ℕ := 5
  let t := a.2.2*b.2.2
  let w := a.2.1*b.2.2+a.2.2*b.2.1+z₂*t
  ((a.1*b.1+z₀*w)%m,(a.1*b.2.1+a.2.1*b.1+z₁*w+z₀*t)%m,
    (a.1*b.2.2+a.2.1*b.2.1+a.2.2*b.1+z₂*w+z₁*t)%m)

def exp (m : ℕ) (a : Box) : ℕ → Box
  | 0 => (1,0,0)
  | n+1 => act m (exp m a n) a

def eval (m : ℕ) (t : Box) : Box :=
  act m (act m (exp m (reduce m piShift) (8+t.1))
    (exp m (reduce m uShift) t.2.1)) (exp m (reduce m v) t.2.2)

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
  if m=2 then (2,2,2) else
  if m=4 then (4,4,4) else
  if m=8 then (8,8,8) else
  if m=7 then (48,16,6) else
  if m=13 then (12,6,168) else
  if m=337 then (336,336,336) else
  if m=29 then (168,168,280) else
  if m=11 then (10,10,10) else
  if m=17 then (48,36,288) else
  if m=71 then (2520,1260,56) else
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
  have hc2 : ((2*(m-1):ℕ):ℤ) ≡ -2 [ZMOD (m:ℤ)] := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,show (2:ℤ)* -1= -2 by decide] using hc.mul_left (2:ℤ)
  push_cast at hc2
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
  decide (exp m (reduce m piShift) (8+d.1) = exp m (reduce m piShift) 8 ∧
    exp m (reduce m uShift) (0+d.2.1) = exp m (reduce m uShift) 0 ∧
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
  | cons uShift p ih =>
    obtain ⟨m,k⟩ := uShift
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
  | cons uShift p ih =>
    obtain ⟨m,k⟩ := uShift
    simp only [List.cons_append,run,finish]
    exact ih _ _

set_option maxHeartbeats 32000000
set_option maxRecDepth 40000

private def part1 : Plan := [
    (2,2,2,2),(4,2,2,2),(8,2,2,2),(7,6,2,3)]

private def part2 : Plan := [
    (13,1,3,7)]

private def part3 : Plan := [
    (337,7,7,2),(29,1,1,5),(11,5,5,1),(17,1,3,6),(71,3,1,1)]

private def plan : Plan := part1 ++ (part2 ++ part3)

private theorem valid_plan : valid (1,1,1) plan = true := by
  decide +kernel

private def survivors1 : List Box := [
    (16,0,1),(16,0,17),(40,8,1),(40,8,17),(16,12,5),
    (16,12,13),(40,4,5),(40,4,13),(4,0,5),(4,0,13),
    (28,8,5),(28,8,13),(4,4,1),(4,4,17),(28,12,1),
    (28,12,17),(0,6,7),(0,6,15),(0,6,23),(24,14,7),
    (24,14,15),(24,14,23),(12,2,7),(12,2,15),(12,2,23),
    (36,10,7),(36,10,15),(36,10,23),(18,8,3),(18,8,11),
    (18,8,19),(42,0,3),(42,0,11),(42,0,19),(6,12,3),
    (6,12,11),(6,12,19),(30,4,3),(30,4,11),(30,4,19),
    (10,10,5),(10,10,13),(34,2,5),(34,2,13),(10,6,1),
    (10,6,17),(34,14,1),(34,14,17),(22,2,1),(22,2,17),
    (46,10,1),(46,10,17),(22,6,5),(22,6,13),(46,14,5),
    (46,14,13),(16,1,2),(40,9,2),(8,13,6),(8,13,22),
    (32,5,6),(32,5,22),(20,9,6),(20,9,22),(44,1,6),
    (44,1,22),(4,5,2),(28,13,2),(16,3,20),(40,11,20),
    (8,7,0),(8,7,16),(32,15,0),(32,15,16),(20,3,0),
    (20,3,16),(44,11,0),(44,11,16),(4,7,20),(28,15,20),
    (2,1,4),(2,1,12),(26,9,4),(26,9,12),(10,13,8),
    (34,5,8),(22,9,8),(46,1,8),(14,13,4),(14,13,12),
    (38,5,4),(38,5,12),(10,11,14),(34,3,14),(2,7,10),
    (2,7,18),(26,15,10),(26,15,18),(14,3,10),(14,3,18),
    (38,11,10),(38,11,18),(22,7,14),(46,15,14),(17,8,10),
    (17,8,18),(41,0,10),(41,0,18),(1,12,14),(25,4,14),
    (13,8,14),(37,0,14),(5,12,10),(5,12,18),(29,4,10),
    (29,4,18),(1,10,20),(25,2,20),(17,14,0),(17,14,16),
    (41,6,0),(41,6,16),(5,2,0),(5,2,16),(29,10,0),
    (29,10,16),(13,6,20),(37,14,20),(11,8,4),(11,8,12),
    (35,0,4),(35,0,12),(19,12,8),(43,4,8),(7,0,8),
    (31,8,8),(23,4,4),(23,4,12),(47,12,4),(47,12,12),
    (11,2,6),(11,2,22),(35,10,6),(35,10,22),(19,14,2),
    (43,6,2),(7,2,2),(31,10,2),(23,14,6),(23,14,22),
    (47,6,6),(47,6,22),(1,9,11),(1,9,19),(25,1,11),
    (25,1,19),(1,5,7),(1,5,23),(25,13,7),(25,13,23),
    (13,1,7),(13,1,23),(37,9,7),(37,9,23),(13,5,11),
    (13,5,19),(37,13,11),(37,13,19),(9,7,1),(9,7,9),
    (9,7,17),(33,15,1),(33,15,9),(33,15,17),(21,3,1),
    (21,3,9),(21,3,17),(45,11,1),(45,11,9),(45,11,17),
    (3,1,5),(3,1,13),(3,1,21),(27,9,5),(27,9,13),
    (27,9,21),(15,13,5),(15,13,13),(15,13,21),(39,5,5),
    (39,5,13),(39,5,21),(19,11,7),(19,11,23),(43,3,7),
    (43,3,23),(19,7,11),(19,7,19),(43,15,11),(43,15,19),
    (7,11,11),(7,11,19),(31,3,11),(31,3,19),(7,15,7),
    (7,15,23),(31,7,7),(31,7,23)]

private theorem check1 : run (1,1,1) [(0,0,0)] part1 = survivors1 := by
  decide +kernel

private def block1 : List Box := [
    (0,22,103),(0,38,103),(0,6,159),(0,22,159),(0,6,47),
    (0,38,47),(24,14,103),(24,46,103),(24,30,159),(24,46,159),
    (24,14,47),(24,30,47),(12,2,103),(12,34,103),(12,18,159),
    (12,34,159),(12,2,47),(12,18,47),(36,10,103),(36,26,103),
    (36,10,159),(36,42,159),(36,26,47),(36,42,47),(18,24,51)]

private def block2 : List Box := [
    (18,40,51),(18,8,107),(18,24,107),(18,8,163),(18,40,163),
    (42,0,51),(42,16,51),(42,0,107),(42,32,107),(42,16,163),
    (42,32,163),(6,12,51),(6,28,51),(6,12,107),(6,44,107),
    (6,28,163),(6,44,163),(30,4,51),(30,36,51),(30,20,107),
    (30,36,107),(30,4,163),(30,20,163),(16,3,140),(16,19,140)]

private def block3 : List Box := [
    (16,35,140),(40,11,140),(40,27,140),(40,43,140),(8,39,24),
    (8,39,144),(8,7,88),(8,7,136),(32,15,24),(32,15,144),
    (32,31,88),(32,31,136),(20,3,24),(20,3,144),(20,19,88),
    (20,19,136),(44,27,24),(44,27,144),(44,43,88),(44,43,136),
    (4,7,140),(4,23,140),(4,39,140),(28,15,140),(28,31,140)]

private def block4 : List Box := [
    (28,47,140),(10,27,86),(10,27,110),(34,3,86),(34,3,110),
    (22,39,86),(22,39,110),(46,15,86),(46,15,110),(11,40,4),
    (11,40,52),(11,24,60),(11,24,108),(35,16,4),(35,16,52),
    (35,0,60),(35,0,108),(19,12,56),(19,28,56),(19,44,56),
    (43,4,56),(43,20,56),(43,36,56),(7,0,56),(7,16,56)]

private def block5 : List Box := [
    (7,32,56),(31,8,56),(31,24,56),(31,40,56),(23,4,4),
    (23,4,52),(23,36,60),(23,36,108),(47,28,4),(47,28,52),
    (47,12,60),(47,12,108),(19,30,2),(19,30,26),(43,6,2),
    (43,6,26),(7,18,2),(7,18,26),(31,42,2),(31,42,26),
    (1,41,11),(1,25,67),(25,17,11),(25,1,67),(1,37,31)]

private def block6 : List Box := [
    (1,5,143),(25,13,31),(25,29,143),(13,1,31),(13,17,143),
    (37,25,31),(37,41,143),(13,5,11),(13,37,67),(37,29,11),
    (37,13,67),(9,23,1),(9,39,1),(9,7,57),(9,23,57),
    (9,7,113),(9,39,113),(33,15,1),(33,47,1),(33,31,57),
    (33,47,57),(33,15,113),(33,31,113),(21,3,1),(21,35,1)]

private def block7 : List Box := [
    (21,19,57),(21,35,57),(21,3,113),(21,19,113),(45,11,1),
    (45,27,1),(45,11,57),(45,43,57),(45,27,113),(45,43,113),
    (3,1,125),(3,33,125),(3,17,13),(3,33,13),(3,1,69),
    (3,17,69),(27,9,125),(27,25,125),(27,9,13),(27,41,13),
    (27,25,69),(27,41,69),(15,13,125),(15,45,125),(15,29,13)]

private def block8 : List Box := [
    (15,45,13),(15,13,69),(15,29,69),(39,21,125),(39,37,125),
    (39,5,13),(39,21,13),(39,5,69),(39,37,69),(19,43,31),
    (19,11,143),(43,19,31),(43,35,143),(19,23,11),(19,7,67),
    (43,47,11),(43,31,67),(7,11,11),(7,43,67),(31,35,11),
    (31,19,67),(7,31,31),(7,47,143),(31,7,31),(31,23,143)]

private def survivors2 : List Box :=
  block1 ++ (block2 ++ (block3 ++ (block4 ++ (block5 ++ (block6 ++ (block7 ++ (block8)))))))

private theorem check2 : run (48,16,24) survivors1 part2 = survivors2 := by
  decide +kernel

private theorem distributed (r : Box) (l t : List Box) (p : Plan) :
    run r (l ++ t) p = run r l p ++ run r t p := by
  induction p generalizing r l t with
  | nil => rfl
  | cons u p ih =>
    obtain ⟨m,k⟩ := u
    simp only [run,stage,List.flatMap_append,List.filter_append]
    exact ih _ _ _

private theorem merged {l r : List Box}
    (hl : run (48,48,168) l part3 = []) (hr : run (48,48,168) r part3 = []) :
    run (48,48,168) (l ++ r) part3 = [] := by
  rw [distributed,hl,hr]
  rfl

private theorem done_block1 : run (48,48,168) block1 part3 = [] := by
  decide +kernel

private theorem done_block2 : run (48,48,168) block2 part3 = [] := by
  decide +kernel

private theorem done_block3 : run (48,48,168) block3 part3 = [] := by
  decide +kernel

private theorem done_block4 : run (48,48,168) block4 part3 = [] := by
  decide +kernel

private theorem done_block5 : run (48,48,168) block5 part3 = [] := by
  decide +kernel

private theorem done_block6 : run (48,48,168) block6 part3 = [] := by
  decide +kernel

private theorem done_block7 : run (48,48,168) block7 part3 = [] := by
  decide +kernel

private theorem done_block8 : run (48,48,168) block8 part3 = [] := by
  decide +kernel

private theorem check3 : run (48,48,168) survivors2 part3 = [] :=
  merged done_block1
    (merged done_block2
    (merged done_block3
    (merged done_block4
    (merged done_block5
    (merged done_block6
    (merged done_block7 (done_block8)))))))

private theorem closed : run (1,1,1) [(0,0,0)] plan = [] := by
  unfold plan
  rw [split_run,check1]
  change run (48,16,24) survivors1 (part2 ++ part3) = []
  rw [split_run,check2]
  exact check3

theorem no_witness (t : Box) : ¬ Witness t := by
  intro h
  have hl : remainder t (1,1,1) ∈ [(0,0,0)] := by simp [remainder,Nat.mod_one]
  exact run_sound h plan (by unfold positive; decide : positive (1,1,1)) hl valid_plan closed

/-- The hypotheses come from a single pair of coordinates, with no upper
bound on any exponent. In fact the sieve only uses a ≥ 8. -/
theorem exclude {a b c : ℕ} {x y z p q : ℤ} (ha : 36 ≤ a)
    (hc : Cong modulus (-x,y,0)
      (mul (mul (pow piShift a) (pow uShift b)) (pow v c)))
    (hz : Z x y = z) (h8 : z%8=1)
    (hp : 4*z^3-27*e*(F x y)^2+12*e*z=p^2)
    (hq : (64:ℤ) ∣ z*(z^2+3*e)-q^2) : False := by
  apply no_witness (a-8,b,c)
  refine ⟨x,y,z,p,q,?_,hz,h8,hp,hq⟩
  simp only [point, Nat.add_sub_of_le (show 8 ≤ a by omega)]
  exact hc

end Erdos699I3.Hessian.U1384.Sieve
