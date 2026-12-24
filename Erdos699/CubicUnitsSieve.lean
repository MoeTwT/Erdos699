module

public import Erdos699.CubicUnitsRing

/-!
# A simultaneous modular obstruction in the two small cubic orders

The exponents of the distinguished element π and the two units are unbounded.
Once the first exponent is at least six, every modulus in the sieve admits an
exact period in each of the three coordinates. Each stage refines only the
residue classes surviving the earlier necessary conditions.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Units.Sieve

def modulus (s : Bool) : ℕ := if s then 64*11*61*97 else 64*37*7*193

def e (s : Bool) : ℤ := if s then 469 else 229
def F (s : Bool) (x y : ℤ) : ℤ :=
  if s then x^3+x^2*y-5*x*y^2-4*y^3 else x^3-4*x*y^2-y^3
def Z (s : Bool) (x y : ℤ) : ℤ :=
  if s then 16*x^2+31*x*y+37*y^2 else 12*x^2+9*x*y+16*y^2

abbrev Box := ℕ × ℕ × ℕ

def point (s : Bool) (t : Box) : T :=
  mul s (mul s (pow s (pi s) (6+t.1)) (pow s (u s) t.2.1)) (pow s (v s) t.2.2)

def lift (a : Box) : T := (a.1,a.2.1,a.2.2)
def reduce (m : ℕ) (a : T) : Box :=
  ((a.1%(m:ℤ)).toNat,(a.2.1%(m:ℤ)).toNat,(a.2.2%(m:ℤ)).toNat)

def act (s : Bool) (m : ℕ) (a b : Box) : Box :=
  let z₀ : ℕ := if s then 4 else 1
  let z₁ : ℕ := if s then 5 else 4
  let z₂ : ℕ := if s then m-1 else 0
  let t := a.2.2*b.2.2
  let w := a.2.1*b.2.2+a.2.2*b.2.1+z₂*t
  ((a.1*b.1+z₀*w)%m,(a.1*b.2.1+a.2.1*b.1+z₁*w+z₀*t)%m,
    (a.1*b.2.2+a.2.1*b.2.1+a.2.2*b.1+z₂*w+z₁*t)%m)

def exp (s : Bool) (m : ℕ) (a : Box) : ℕ → Box
  | 0 => (1,0,0)
  | n+1 => act s m (exp s m a n) a

def eval (s : Bool) (m : ℕ) (t : Box) : Box :=
  act s m (act s m (exp s m (reduce m (pi s)) (6+t.1))
    (exp s m (reduce m (u s)) t.2.1)) (exp s m (reduce m (v s)) t.2.2)

def residue (m : ℕ) (w : ℤ) : Bool :=
  (List.range m).any fun t => decide (t*t%m = (w%(m:ℤ)).toNat)

def check (s : Bool) (m : ℕ) (t : Box) : Bool :=
  let q := lift (eval s m t)
  let x := -q.1
  let y := q.2.1
  let z := Z s x y
  decide ((eval s m t).2.2%m=0) &&
    if m%2=0 then
      (decide (m<8) || decide (z%8=1)) && residue m (z*(z^2+3*e s))
    else residue m (4*z^3-27*e s*(F s x y)^2+12*e s*z)

def expand (r k : Box) (t : Box) : List Box :=
  (List.range k.1).flatMap fun a =>
  (List.range k.2.1).flatMap fun b =>
  (List.range k.2.2).map fun c =>
    (t.1+r.1*a,t.2.1+r.2.1*b,t.2.2+r.2.2*c)

def stage (s : Bool) (m : ℕ) (r k : Box) (l : List Box) :=
  (l.flatMap (expand r k)).filter (check s m)

variable {m : ℕ} {s : Bool}

private theorem reduce_sound (hm : 0 < m) (a : T) : Cong m (lift (reduce m a)) a := by
  have h (x : ℤ) : ((x%(m:ℤ)).toNat:ℤ) ≡ x [ZMOD (m:ℤ)] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (m:ℤ) ≠ 0))]
    exact Int.mod_modEq _ _
  exact ⟨h _,h _,h _⟩

private theorem act_sound (hm : 0 < m) (a b : Box) :
    Cong m (lift (act s m a b)) (mul s (lift a) (lift b)) := by
  have h (x : ℕ) : ((x%m:ℕ):ℤ) ≡ (x:ℤ) [ZMOD (m:ℤ)] := by
    rw [Int.natCast_emod]
    exact Int.mod_modEq _ _
  have hc : ((m-1:ℕ):ℤ) ≡ -1 [ZMOD (m:ℤ)] := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    exact Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩
  cases s <;> simp only [Cong,lift,act,mul,ite_true,ite_false,Bool.false_eq_true] <;>
    refine ⟨(h _).trans ?_,(h _).trans ?_,(h _).trans ?_⟩ <;>
    push_cast <;> gcongr

private theorem exp_sound (hm : 0 < m) (a : T) (i : ℕ) :
    Cong m (lift (exp s m (reduce m a) i)) (pow s a i) := by
  induction i with
  | zero => exact Cong.refl _ _
  | succ i ih => exact (act_sound hm _ _).trans (ih.mul (reduce_sound hm a))

private theorem eval_sound (hm : 0 < m) (t : Box) :
    Cong m (lift (eval s m t)) (point s t) :=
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

def Witness (s : Bool) (t : Box) : Prop :=
  ∃ x y z p q : ℤ, Cong (modulus s) (-x,y,0) (point s t) ∧
    Z s x y = z ∧ z%8=1 ∧
    4*z^3-27*e s*(F s x y)^2+12*e s*z=p^2 ∧ 64 ∣ z*(z^2+3*e s)-q^2

private theorem Z_cong {x y X Y : ℤ} (hx : x ≡ X [ZMOD (m:ℤ)])
    (hy : y ≡ Y [ZMOD (m:ℤ)]) : Z s x y ≡ Z s X Y [ZMOD (m:ℤ)] := by
  cases s <;> simp only [Z,ite_true,ite_false,Bool.false_eq_true] <;> gcongr

private theorem F_cong {x y X Y : ℤ} (hx : x ≡ X [ZMOD (m:ℤ)])
    (hy : y ≡ Y [ZMOD (m:ℤ)]) : F s x y ≡ F s X Y [ZMOD (m:ℤ)] := by
  cases s <;> simp only [F,ite_true,ite_false,Bool.false_eq_true] <;> gcongr

private theorem check_sound {t r : Box} (hw : Witness s t)
    (hm : 0 < m) (hd : m ∣ modulus s) (he : m%2=0 → m ∣ 64 ∧ (m<8 ∨ 8 ∣ m))
    (hc : Cong m (point s t) (point s r)) : check s m r = true := by
  obtain ⟨x,y,z,p,q,hc',hz,h8,hp,hq⟩ := hw
  let a := lift (eval s m r)
  have h : Cong m (-x,y,0) a := ((hc'.of_dvd hd).trans hc).trans (eval_sound hm r).symm
  have hx : x ≡ -a.1 [ZMOD (m:ℤ)] := by simpa using h.1.neg
  have hy : y ≡ a.2.1 [ZMOD (m:ℤ)] := h.2.1
  have hz' : z ≡ Z s (-a.1) a.2.1 [ZMOD (m:ℤ)] := hz ▸ Z_cong hx hy
  have hf := F_cong (s:=s) hx hy
  unfold check
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,?_⟩
  · have hu : ((eval s m r).2.2:ℤ) ≡ 0 [ZMOD (m:ℤ)] := h.2.2.symm
    have hm' : (m:ℤ) ∣ ((eval s m r).2.2:ℤ) := Int.modEq_zero_iff_dvd.mp hu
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
        (show (m:ℤ) ∣ z*(z^2+3*e s)-q^2 from (show (m:ℤ) ∣ 64 by exact_mod_cast h64).trans hq)).trans
      exact hz'.mul ((hz'.pow 2).add_right _)
  · apply residue_sound (p:=p) hm
    rw [← hp]
    exact (((hz'.pow 3).mul_left 4).sub ((hf.pow 2).mul_left _)).add (hz'.mul_left _)

/-- A checked equality at the head of a sequence gives periodicity forever. -/
private theorem periodic {P : T} {i d : ℕ} (hm : 0 < m)
    (h : exp s m (reduce m P) (i+d) = exp s m (reduce m P) i) (n : ℕ) :
    Cong m (pow s P (i+n)) (pow s P (i+n%d)) := by
  have hbase : Cong m (pow s P (i+d)) (pow s P i) := by
    have hx := exp_sound (s:=s) hm P (i+d)
    rw [h] at hx
    exact hx.symm.trans (exp_sound hm P i)
  have hc (q : ℕ) : Cong m (pow s P (i+d*q)) (pow s P i) := by
    induction q with
    | zero => simp only [Nat.mul_zero,Nat.add_zero]; exact .refl _ _
    | succ q ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,pow_add]
      refine (ih.mul (Cong.refl m (pow s P d))).trans ?_
      rw [← pow_add]
      exact hbase
  have hr := (hc (n/d)).mul (s:=s) (Cong.refl m (pow s P (n%d)))
  rw [← pow_add,← pow_add,Nat.add_assoc, Nat.add_comm (d*(n/d)),Nat.mod_add_div] at hr
  exact hr

def remainder (t r : Box) : Box := (t.1%r.1,t.2.1%r.2.1,t.2.2%r.2.2)
def refineBox (r k : Box) : Box := (r.1*k.1,r.2.1*k.2.1,r.2.2*k.2.2)

def cycle (s : Bool) (m : ℕ) (d : Box) : Bool :=
  decide (exp s m (reduce m (pi s)) (6+d.1) = exp s m (reduce m (pi s)) 6 ∧
    exp s m (reduce m (u s)) (0+d.2.1) = exp s m (reduce m (u s)) 0 ∧
    exp s m (reduce m (v s)) (0+d.2.2) = exp s m (reduce m (v s)) 0)

private theorem point_cycle {d : Box} (hm : 0 < m) (h : cycle s m d = true) (t : Box) :
    Cong m (point s t) (point s (remainder t d)) := by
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

def valid (s : Bool) (r : Box) : Plan → Bool
  | [] => true
  | (m,k)::l =>
    decide (0 < m ∧ m ∣ modulus s ∧ (m%2=0 → m ∣ 64 ∧ (m<8 ∨ 8 ∣ m)) ∧
      0 < k.1 ∧ 0 < k.2.1 ∧ 0 < k.2.2) &&
    cycle s m (refineBox r k) && valid s (refineBox r k) l

def run (s : Bool) (r : Box) (l : List Box) : Plan → List Box
  | [] => l
  | (m,k)::p => run s (refineBox r k) (stage s m r k l) p

private theorem run_sound {t : Box} (h : Witness s t) (p : Plan) {r : Box} {l : List Box}
    (hr : positive r) (hl : remainder t r ∈ l) (hv : valid s r p = true) :
    run s r l p ≠ [] := by
  induction p generalizing r l with
  | nil =>
    intro he
    change l = [] at he
    rw [he] at hl
    exact List.not_mem_nil hl
  | cons u p ih =>
    obtain ⟨m,k⟩ := u
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hm,hd,he,hk⟩,hcy⟩,hv'⟩ := hv
    have hh : positive (refineBox r k) := ⟨Nat.mul_pos hr.1 hk.1,
      Nat.mul_pos hr.2.1 hk.2.1,Nat.mul_pos hr.2.2 hk.2.2⟩
    refine ih (l:=stage s m r k l) hh ?_ hv'
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,hl,expand_mem hr hk t⟩,
      check_sound h hm hd he (point_cycle hm hcy t)⟩

def plan (s : Bool) : Plan :=
  if s then
    [(4,6,6,6),(8,1,2,2),(11,20,5,1),(61,1,1,5),
      (16,1,2,2),(97,4,4,1),(32,1,1,2),(64,1,1,2)]
  else
    [(4,3,3,6),(8,2,2,2),(37,6,6,1),(16,1,1,2),
      (32,2,2,2),(7,2,2,1),(64,1,1,2),(193,4,2,2)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6400 in
private theorem valid_plan (s : Bool) : valid s (1,1,1) (plan s) = true := by
  cases s <;> decide +kernel

-- The successive list sizes are 9, 36, 20, 20, 80, 40, 20, 0.
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
private theorem empty229 : run false (1,1,1) [(0,0,0)] (plan false) = [] := by
  decide +kernel

-- The successive list sizes are 36, 72, 420, 21, 24, 2, 2, 0.
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
private theorem empty469 : run true (1,1,1) [(0,0,0)] (plan true) = [] := by
  decide +kernel

theorem no_witness (s : Bool) (t : Box) : ¬ Witness s t := by
  intro h
  have hl : remainder t (1,1,1) ∈ [(0,0,0)] := by simp [remainder,Nat.mod_one]
  have hh := run_sound h (plan s) (by unfold positive; decide : positive (1,1,1)) hl (valid_plan s)
  exact hh (by cases s; exact empty229; exact empty469)

/-- The hypotheses come from a single pair of coordinates, with no upper
bound on any exponent. In fact the sieve only uses a ≥ 6. -/
theorem exclude (s : Bool) {a b c : ℕ} {x y z p q : ℤ} (ha : 36 ≤ a)
    (hc : Cong (modulus s) (-x,y,0)
      (mul s (mul s (pow s (pi s) a) (pow s (u s) b)) (pow s (v s) c)))
    (hz : Z s x y = z) (h8 : z%8=1)
    (hp : 4*z^3-27*e s*(F s x y)^2+12*e s*z=p^2)
    (hq : (64:ℤ) ∣ z*(z^2+3*e s)-q^2) : False := by
  apply no_witness s (a-6,b,c)
  refine ⟨x,y,z,p,q,?_,hz,h8,hp,hq⟩
  simp only [point, Nat.add_sub_of_le (show 6 ≤ a by omega)]
  exact hc

end Erdos699I3.Hessian.Units.Sieve
