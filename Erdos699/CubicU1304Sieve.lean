module

public import Erdos699.CubicU1304Ring

/-!
# A simultaneous modular obstruction for the cubic order of discriminant 1304

The exponents of the distinguished element π and the two units are unbounded.
Once the first exponent is at least eight, every modulus in the sieve admits an
exact period in each of the three coordinates. Each stage refines only the
residue classes surviving the earlier necessary conditions.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U1304.Sieve

def modulus : ℕ := 8*3*9*27*37*19*11*101*157*131*79*70201

def e : ℤ := 1304
def F (x y : ℤ) : ℤ := x^3-8*x^2*y-9*x*y^2-2*y^3
def Z (x y : ℤ) : ℤ := 91*x^2+90*x*y+33*y^2

abbrev Box := ℕ × ℕ × ℕ

def point (t : Box) : T :=
  mul (mul (pow pi (8+t.1)) (pow u t.2.1)) (pow v t.2.2)

def lift (a : Box) : T := (a.1,a.2.1,a.2.2)
def reduce (m : ℕ) (a : T) : Box :=
  ((a.1%(m:ℤ)).toNat,(a.2.1%(m:ℤ)).toNat,(a.2.2%(m:ℤ)).toNat)

def act (m : ℕ) (a b : Box) : Box :=
  let z₀ : ℕ := 2
  let z₁ : ℕ := 9
  let z₂ : ℕ := 8
  let t := a.2.2*b.2.2
  let w := a.2.1*b.2.2+a.2.2*b.2.1+z₂*t
  ((a.1*b.1+z₀*w)%m,(a.1*b.2.1+a.2.1*b.1+z₁*w+z₀*t)%m,
    (a.1*b.2.2+a.2.1*b.2.1+a.2.2*b.1+z₂*w+z₁*t)%m)

def slow (m : ℕ) (a : Box) : ℕ → Box
  | 0 => (1,0,0)
  | n+1 => act m (slow m a n) a

section
variable (m : ℕ)

def fast (x : Box) : ℕ → ℕ → Box
  | 0, _ => (1,0,0)
  | t+1, n =>
    let z := fast x t (n/2)
    let w := act m z z
    if n%2 = 0 then w else act m w x

end

def exp (m : ℕ) (a : Box) (n : ℕ) : Box :=
  if n < 512 then slow m a n else
  if n < 131072 then fast m a 17 n else slow m a n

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
  if m=2 then (1,2,1) else
  if m=4 then (2,4,2) else
  if m=8 then (4,8,2) else
  if m=3 then (8,4,8) else
  if m=9 then (24,12,24) else
  if m=27 then (72,36,72) else
  if m=37 then (36,9,36) else
  if m=19 then (90,72,90) else
  if m=11 then (30,60,20) else
  if m=101 then (100,100,100) else
  if m=157 then (156,156,156) else
  if m=131 then (130,130,130) else
  if m=79 then (78,39,78) else
  if m=70201 then (70200,70200,70200) else
  (1,1,1)

def stage (m : ℕ) (r k : Box) (l : List Box) :=
  (l.flatMap (expand r k)).filter (fun t => check m (remainder t (periods m)))

variable {m : ℕ}

private theorem reduce_sound (hm : 0 < m) (a : T) : Cong m (lift (reduce m a)) a := by
  have h (x : ℤ) : ((x%(m:ℤ)).toNat:ℤ) ≡ x [ZMOD (m:ℤ)] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (m:ℤ) ≠ 0))]
    exact Int.mod_modEq _ _
  exact ⟨h _,h _,h _⟩

private theorem act_sound (_hm : 0 < m) (a b : Box) :
    Cong m (lift (act m a b)) (mul (lift a) (lift b)) := by
  have h (x : ℕ) : ((x%m:ℕ):ℤ) ≡ (x:ℤ) [ZMOD (m:ℤ)] := by
    rw [Int.natCast_emod]
    exact Int.mod_modEq _ _
  simp only [Cong,lift,act,mul]
  refine ⟨(h _).trans ?_,(h _).trans ?_,(h _).trans ?_⟩ <;>
    push_cast <;> gcongr

private theorem slow_sound (hm : 0 < m) (a : T) (i : ℕ) :
    Cong m (lift (slow m (reduce m a) i)) (pow a i) := by
  induction i with
  | zero => exact Cong.refl _ _
  | succ i ih => exact (act_sound hm _ _).trans (ih.mul (reduce_sound hm a))

private theorem fast_sound {m : ℕ} (hm : 0 < m) (x : T) (t n : ℕ) (h : n < 2^t) :
    Cong m (lift (fast m (reduce m x) t n)) (pow x n) := by
  induction t generalizing n with
  | zero =>
    have : n = 0 := by norm_num at h; omega
    subst n
    exact .refl _ _
  | succ t ih =>
    rw [_root_.pow_succ] at h
    have hq := ih (n/2) (by omega)
    let z := fast m (reduce m x) t (n/2)
    have hw : Cong m (lift (act m z z)) (pow x (n/2+n/2)) := by
      rw [pow_add]
      exact (act_sound hm z z).trans (hq.mul hq)
    simp only [fast]
    split
    · exact (show pow x (n/2+n/2) = pow x n by congr 1; omega) ▸ hw
    · have hh := (act_sound hm (act m z z) (reduce m x)).trans (hw.mul (reduce_sound hm x))
      rw [← pow_succ,show n/2+n/2+1=n by omega] at hh
      exact hh

private theorem exp_sound (hm : 0 < m) (a : T) (i : ℕ) :
    Cong m (lift (exp m (reduce m a) i)) (pow a i) := by
  unfold exp
  split
  · exact slow_sound hm a i
  split
  · exact fast_sound hm a 17 i (by assumption)
  exact slow_sound hm a i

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
    (2,1,2,1),(4,2,2,2),(8,2,2,1),(3,2,1,4),(9,3,3,3),
    (27,3,3,3),(37,1,1,1)]

private def part2 : Plan := [
    (19,5,1,5),(11,1,5,1),(101,5,5,5)]

private def part3 : Plan := [
    (157,13,13,13),(131,1,1,1),(79,1,1,1),(70201,3,3,3)]

private def plan : Plan := part1 ++ (part2 ++ part3)

private theorem valid_plan : valid (1,1,1) plan = true := by
  decide +kernel

private def survivors1 : List Box := [
    (32,1,36),(8,9,68),(40,1,12),(16,33,68),(4,1,48),
    (52,33,32),(68,1,0),(44,9,32),(50,37,18),(26,45,50),
    (58,37,66),(34,69,50),(14,37,54),(62,45,14),(22,37,30),
    (70,69,14),(41,31,52),(65,55,60),(17,39,4),(17,39,28),
    (17,39,52),(29,55,24),(5,31,16),(53,39,16),(53,39,40),
    (53,39,64),(35,3,10),(35,3,34),(35,3,58),(59,67,34),
    (11,19,42),(71,3,22),(71,3,46),(71,3,70),(47,19,6),
    (23,67,70),(33,11,49),(1,19,3),(33,3,35),(69,11,13),
    (37,19,39),(69,3,71),(51,39,17),(19,55,57),(51,47,31),
    (15,47,67),(55,55,21),(15,39,53)]

private theorem check1 : run (1,1,1) [(0,0,0)] part1 = survivors1 := by
  decide +kernel

private def block1 : List Box := [
    (896,1,900),(8,9,1796)]

private def block2 : List Box := [
    (8,1449,356),(368,729,1796)]

private def block3 : List Box := [
    (368,1089,1436),(728,9,1436)]

private def block4 : List Box := [
    (728,369,1076),(1796,1,0)]

private def block5 : List Box := [
    (908,9,896),(908,1449,1256)]

private def block6 : List Box := [
    (1268,729,896),(1268,1089,536)]

private def block7 : List Box := [
    (1628,9,536),(1628,369,176)]

private def block8 : List Box := [
    (1259,1083,1738),(1619,363,1378)]

private def block9 : List Box := [
    (1259,1083,538),(1619,363,178)]

private def block10 : List Box := [
    (359,1083,838),(719,363,478)]

private def block11 : List Box := [
    (359,1083,1438),(719,363,1078)]

private def survivors2 : List Box :=
  block1 ++ (block2 ++ (block3 ++ (block4 ++ (block5 ++ (block6 ++ (block7 ++ (block8 ++ (block9 ++ (block10 ++ (block11))))))))))

private theorem check2 : run (72,72,72) survivors1 part2 = survivors2 := by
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
    (hl : run (1800,1800,1800) l part3 = []) (hr : run (1800,1800,1800) r part3 = []) :
    run (1800,1800,1800) (l ++ r) part3 = [] := by
  rw [distributed,hl,hr]
  rfl

private theorem done_block1 : run (1800,1800,1800) block1 part3 = [] := by
  decide +kernel

private theorem done_block2 : run (1800,1800,1800) block2 part3 = [] := by
  decide +kernel

private theorem done_block3 : run (1800,1800,1800) block3 part3 = [] := by
  decide +kernel

private theorem done_block4 : run (1800,1800,1800) block4 part3 = [] := by
  decide +kernel

private theorem done_block5 : run (1800,1800,1800) block5 part3 = [] := by
  decide +kernel

private theorem done_block6 : run (1800,1800,1800) block6 part3 = [] := by
  decide +kernel

private theorem done_block7 : run (1800,1800,1800) block7 part3 = [] := by
  decide +kernel

private theorem done_block8 : run (1800,1800,1800) block8 part3 = [] := by
  decide +kernel

private theorem done_block9 : run (1800,1800,1800) block9 part3 = [] := by
  decide +kernel

private theorem done_block10 : run (1800,1800,1800) block10 part3 = [] := by
  decide +kernel

private theorem done_block11 : run (1800,1800,1800) block11 part3 = [] := by
  decide +kernel

private theorem check3 : run (1800,1800,1800) survivors2 part3 = [] :=
  merged done_block1
    (merged done_block2
    (merged done_block3
    (merged done_block4
    (merged done_block5
    (merged done_block6
    (merged done_block7
    (merged done_block8
    (merged done_block9
    (merged done_block10 (done_block11))))))))))

private theorem closed : run (1,1,1) [(0,0,0)] plan = [] := by
  unfold plan
  rw [split_run,check1]
  change run (72,72,72) survivors1 (part2 ++ part3) = []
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
      (mul (mul (pow pi a) (pow u b)) (pow v c)))
    (hz : Z x y = z) (h8 : z%8=1)
    (hp : 4*z^3-27*e*(F x y)^2+12*e*z=p^2)
    (hq : (64:ℤ) ∣ z*(z^2+3*e)-q^2) : False := by
  apply no_witness (a-8,b,c)
  refine ⟨x,y,z,p,q,?_,hz,h8,hp,hq⟩
  simp only [point, Nat.add_sub_of_le (show 8 ≤ a by omega)]
  exact hc

end Erdos699I3.Hessian.U1304.Sieve
