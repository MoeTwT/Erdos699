module

public import Erdos699.CubicU1944Pi

/-!
# A simultaneous modular obstruction for the cubic order of discriminant 1944

The exponents of the distinguished element π and the two units are unbounded.
Once the first exponent is at least eight, every modulus in the sieve admits an
exact period in each of the three coordinates. Each stage refines only the
residue classes surviving the earlier necessary conditions.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U1944.Sieve

def modulus : ℕ := 256*3*7*193*241*11*31*43*13*211*17*127*23041

abbrev Box := ℕ × ℕ × ℕ

def point (t : Box) : T :=
  mul (mul (pow pi (8+t.1)) (pow u t.2.1)) (pow v t.2.2)

def lift (a : Box) : T := (a.1,a.2.1,a.2.2)
def reduce (m : ℕ) (a : T) : Box :=
  ((a.1%(m:ℤ)).toNat,(a.2.1%(m:ℤ)).toNat,(a.2.2%(m:ℤ)).toNat)

def act (m : ℕ) (a b : Box) : Box :=
  let z₀ : ℕ := 6*(m-1)
  let z₁ : ℕ := 9
  let z₂ : ℕ := 0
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
  if n < 65536 then fast m a 16 n else slow m a n

def eval (m : ℕ) (t : Box) : Box :=
  act m (act m (exp m (reduce m pi) (8+t.1))
    (exp m (reduce m u) t.2.1)) (exp m (reduce m v) t.2.2)

def check (s : Bool) (m : ℕ) (t : Box) : Bool :=
  decide ((act m (reduce m (seed s)) (eval m t)).2.2%m=0)

def expand (r k : Box) (t : Box) : List Box :=
  (List.range k.1).flatMap fun a =>
  (List.range k.2.1).flatMap fun b =>
  (List.range k.2.2).map fun c =>
    (t.1+r.1*a,t.2.1+r.2.1*b,t.2.2+r.2.2*c)

def remainder (t r : Box) : Box := (t.1%r.1,t.2.1%r.2.1,t.2.2%r.2.2)

def periods (m : ℕ) : Box :=
  if m=2 then (1,2,1) else
  if m=4 then (1,4,2) else
  if m=8 then (2,8,2) else
  if m=16 then (4,16,4) else
  if m=3 then (6,3,3) else
  if m=7 then (48,48,16) else
  if m=32 then (8,32,8) else
  if m=193 then (192,96,192) else
  if m=64 then (16,64,16) else
  if m=241 then (240,240,240) else
  if m=11 then (40,120,120) else
  if m=31 then (80,320,480) else
  if m=128 then (32,128,32) else
  if m=256 then (64,256,64) else
  if m=43 then (42,21,42) else
  if m=13 then (168,42,168) else
  if m=211 then (210,70,210) else
  if m=17 then (288,288,288) else
  if m=127 then (252,4032,2016) else
  if m=23041 then (23040,11520,23040) else
  (1,1,1)

def stage (s : Bool) (m : ℕ) (r k : Box) (l : List Box) :=
  (l.flatMap (expand r k)).filter (fun t => check s m (remainder t (periods m)))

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
  have hc6 : ((6*(m-1):ℕ):ℤ) ≡ -6 [ZMOD (m:ℤ)] := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,show (6:ℤ)* -1= -6 by decide] using hc.mul_left (6:ℤ)
  push_cast at hc6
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
  · exact fast_sound hm a 16 i (by assumption)
  exact slow_sound hm a i

private theorem eval_sound (hm : 0 < m) (t : Box) :
    Cong m (lift (eval m t)) (point t) :=
  (act_sound hm _ _).trans (((act_sound hm _ _).trans
    ((exp_sound hm _ _).mul (exp_sound hm _ _))).mul (exp_sound hm _ _))

def Witness (s : Bool) (t : Box) : Prop :=
  ∃ x y : ℤ, Cong modulus (-x,y,0) (mul (seed s) (point t))

private theorem check_sound {s : Bool} {t r : Box} (hw : Witness s t)
    (hm : 0 < m) (hd : m ∣ modulus)
    (hc : Cong m (point t) (point r)) : check s m r = true := by
  obtain ⟨x,y,h⟩ := hw
  have he := (act_sound hm (reduce m (seed s)) (eval m r)).trans
    ((reduce_sound hm (seed s)).mul ((eval_sound hm r).trans hc.symm))
  have hz := (he.trans (h.of_dvd hd).symm).2.2
  simp only [lift] at hz
  exact decide_eq_true (Nat.mod_eq_zero_of_dvd
    (by exact_mod_cast (Int.modEq_zero_iff_dvd.mp hz)))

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
    decide (0 < m ∧ m ∣ modulus ∧
      (periods m).1 ∣ r.1*k.1 ∧ (periods m).2.1 ∣ r.2.1*k.2.1 ∧
      (periods m).2.2 ∣ r.2.2*k.2.2 ∧ 0 < k.1 ∧ 0 < k.2.1 ∧ 0 < k.2.2) &&
    cycle m (periods m) && valid (refineBox r k) l

def run (s : Bool) (r : Box) (l : List Box) : Plan → List Box
  | [] => l
  | (m,k)::p => run s (refineBox r k) (stage s m r k l) p

theorem run_sound {s : Bool} {t : Box} (h : Witness s t) (p : Plan) {r : Box} {l : List Box}
    (hr : positive r) (hl : remainder t r ∈ l) (hv : valid r p = true) :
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
    obtain ⟨⟨⟨hm,hd,ha,hb,hc,hk⟩,hcy⟩,hv'⟩ := hv
    have hh : positive (refineBox r k) := ⟨Nat.mul_pos hr.1 hk.1,
      Nat.mul_pos hr.2.1 hk.2.1,Nat.mul_pos hr.2.2 hk.2.2⟩
    refine ih (l:=stage s m r k l) hh ?_ hv'
    have heq : remainder (remainder t (refineBox r k)) (periods m) = remainder t (periods m) :=
      Prod.ext (Nat.mod_mod_of_dvd _ ha)
        (Prod.ext (Nat.mod_mod_of_dvd _ hb) (Nat.mod_mod_of_dvd _ hc))
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,hl,expand_mem hr hk t⟩,?_⟩
    rw [heq]
    exact check_sound h hm hd (point_cycle hm hcy t)

def short : Plan :=
  [(2,1,2,1),(4,1,2,2),(8,2,2,1),(16,2,2,2),(3,3,3,3),(7,4,1,4),
   (32,1,2,1),(193,4,1,4),(64,1,2,1),(241,5,5,5),(11,1,1,1),(31,1,1,1)]

def full : Plan :=
  short ++ [(128,1,2,1),(256,1,2,1),(43,7,7,7),(13,1,1,1),
    (211,1,1,1),(17,3,3,3),(127,1,1,1),(23041,8,1,8)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem legal : valid (1,1,1) short = true ∧ valid (1,1,1) full = true := by
  decide +kernel

theorem exclude {s : Bool} {a b c : ℕ} {x y : ℤ} (ha : 8 ≤ a)
    (hc : Cong modulus (-x,y,0)
      (mul (seed s) (mul (mul (pow pi a) (pow u b)) (pow v c))))
    {p : Plan} (hp : valid (1,1,1) p = true)
    (he : run s (1,1,1) [(0,0,0)] p = []) : False := by
  have hw : Witness s (a-8,b,c) := by
    exact ⟨x,y,by simpa only [point,Nat.add_sub_of_le ha] using hc⟩
  have hl : remainder (a-8,b,c) (1,1,1) ∈ [(0,0,0)] := by simp [remainder,Nat.mod_one]
  exact run_sound hw p (by unfold positive; decide : positive (1,1,1)) hl hp he

end Erdos699I3.Hessian.U1944.Sieve
