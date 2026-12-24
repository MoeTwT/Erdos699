module

public import Erdos699.CubicUnitsRing
public import Erdos699.CubicU316Ring

/-!
# Cyclic projection for three families of discriminants

The powers corresponding to the common period of the three exponents
all belong to one small cyclic subgroup modulo the square-test modulus.
A single extra exponent therefore suffices to recover both coordinates.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Cyclic

inductive Case where
  | d229 | d469 | d316

open Case
open U316 (T one Cong)
abbrev Triple := ℕ × ℕ × ℕ

def modulus : Case → ℕ
  | d229 => 7*37*241*109
  | d469 => 11*61*19*97*17*181
  | d316 => 11*17*19*29*31*41*43*73*181*211*37

def period : Case → ℕ
  | d469 => 30240
  | _ => 60480

def seeds : Case → List Triple
  | d229 => [(6,20156,60477),(6,40316,60477),(6,60476,60477),
    (9,20156,60477),(9,40316,60477),(9,60476,60477)]
  | d469 => [(13,10077,20154),(13,20157,10074),(13,30237,30234),
    (10093,10077,20154),(10093,20157,10074),(10093,30237,30234),
    (20173,10077,20154),(20173,20157,10074),(20173,30237,30234)]
  | d316 => [(12,0,60477),(30252,30240,30237),(12,40320,40317),
    (30252,10080,10077),(12,20160,20157),(30252,50400,50397),
    (30244,30240,30237),(4,0,60477),(30244,10080,10077),
    (4,40320,40317),(30244,50400,50397),(4,20160,20157),
    (30244,30240,30239),(4,0,60479),(30244,10080,10079),
    (4,40320,40319),(30244,50400,50399),(4,20160,20159),
    (13,40317,40315),(30253,10077,10075),(13,20157,20155),
    (30253,50397,50395),(13,60477,60475),(30253,30237,30235),
    (30247,10079,10077),(7,40319,40317),(30247,50399,50397),
    (7,20159,20157),(30247,30239,30237),(7,60479,60477)]

def roots : Case → List (ℤ × ℤ)
  | d229 => [(5,-7),(-7,-3)]
  | d469 => [(-20,-3)]
  | d316 => [(-55,117),(9,5),(-1,3),(-43,17),(-5,-1)]

def pi : Case → T
  | d229 => Units.pi false
  | d469 => Units.pi true
  | d316 => U316.pi
def u : Case → T
  | d229 => Units.u false
  | d469 => Units.u true
  | d316 => U316.u
def v : Case → T
  | d229 => Units.v false
  | d469 => Units.v true
  | d316 => U316.v
def mul : Case → T → T → T
  | d229 => Units.mul false
  | d469 => Units.mul true
  | d316 => U316.mul
def pow : Case → T → ℕ → T
  | d229 => Units.pow false
  | d469 => Units.pow true
  | d316 => U316.pow

private def order : Case → ℕ
  | d229 => 11
  | d469 => 13
  | d316 => 19
private def iU : Case → ℕ
  | d229 => 1
  | d469 => 8
  | d316 => 13
private def iV : Case → ℕ
  | d229 => 8
  | d469 => 10
  | d316 => 11

variable (s : Case)

private theorem swap (x y z : T) : mul s (mul s x y) z = mul s (mul s x z) y := by
  cases s
  · exact (Units.mul_assoc _ _ _ _).trans
      ((congrArg (Units.mul false x) (Units.mul_comm _ _ _)).trans (Units.mul_assoc _ _ _ _).symm)
  · exact (Units.mul_assoc _ _ _ _).trans
      ((congrArg (Units.mul true x) (Units.mul_comm _ _ _)).trans (Units.mul_assoc _ _ _ _).symm)
  · exact (U316.mul_assoc _ _ _).trans
      ((congrArg (U316.mul x) (U316.mul_comm _ _)).trans (U316.mul_assoc _ _ _).symm)

private theorem assoc (x y z : T) : mul s (mul s x y) z = mul s x (mul s y z) := by
  cases s
  · exact Units.mul_assoc false _ _ _
  · exact Units.mul_assoc true _ _ _
  · exact U316.mul_assoc _ _ _

private theorem pow_add (x : T) (a b : ℕ) :
    pow s x (a+b) = mul s (pow s x a) (pow s x b) := by
  cases s
  · exact Units.pow_add false _ _ _
  · exact Units.pow_add true _ _ _
  · exact U316.pow_add _ _ _

private theorem pow_mul (x : T) (a b : ℕ) : pow s x (a*b) = pow s (pow s x a) b := by
  cases s
  · exact Units.pow_mul false _ _ _
  · exact Units.pow_mul true _ _ _
  · exact U316.pow_mul _ _ _

private theorem mul_cong {a b c d : T} (h : Cong (modulus s) a b)
    (k : Cong (modulus s) c d) : Cong (modulus s) (mul s a c) (mul s b d) := by
  cases s
  · exact Units.Cong.mul (s:=false) h k
  · exact Units.Cong.mul (s:=true) h k
  · exact h.mul k

private theorem pow_cong {a b : T} (h : Cong (modulus s) a b) (n : ℕ) :
    Cong (modulus s) (pow s a n) (pow s b n) := by
  cases s
  · exact Units.Cong.pow (s:=false) h n
  · exact Units.Cong.pow (s:=true) h n
  · exact h.pow n

private def red (x : T) : T :=
  (x.1 % (modulus s:ℤ), x.2.1 % (modulus s:ℤ), x.2.2 % (modulus s:ℤ))

private theorem red_cong (x : T) : Cong (modulus s) (red s x) x :=
  ⟨Int.mod_modEq _ _,Int.mod_modEq _ _,Int.mod_modEq _ _⟩

private def fast (x : T) : ℕ → ℕ → T
  | 0, _ => one
  | t+1, n =>
    let z := fast x t (n/2)
    let w := red s (mul s z z)
    if n%2 = 0 then w else red s (mul s w x)

private theorem fast_sound (x : T) (t n : ℕ) (h : n < 2^t) :
    Cong (modulus s) (fast s x t n) (pow s x n) := by
  induction t generalizing n with
  | zero =>
    have : n = 0 := by norm_num at h; omega
    subst n
    cases s <;> exact .refl _ _
  | succ t ih =>
    rw [_root_.pow_succ] at h
    have hq := ih (n/2) (by omega)
    let z := fast s x t (n/2)
    have hw : Cong (modulus s) (red s (mul s z z)) (pow s x (n/2+n/2)) := by
      rw [pow_add]
      exact (red_cong _ _).trans (mul_cong _ hq hq)
    simp only [fast]
    split
    · exact (show pow s x (n/2+n/2) = pow s x n by congr 1; omega) ▸ hw
    · have hh := (red_cong s _).trans (mul_cong s hw (Cong.refl _ x))
      have hs : mul s (pow s x (n/2+n/2)) x = pow s x (n/2+n/2+1) := by cases s <;> rfl
      rw [hs,show n/2+n/2+1=n by omega] at hh
      exact hh

private def fp (x : T) (n : ℕ) := fast s x 16 n
private def gen := fp s (pi s) (period s)

private theorem gen_rel :
    Cong (modulus s) (fp s (pi s) (period s)) (fp s (gen s) 1) ∧
    Cong (modulus s) (fp s (u s) (period s)) (fp s (gen s) (iU s)) ∧
    Cong (modulus s) (fp s (v s) (period s)) (fp s (gen s) (iV s)) ∧
    Cong (modulus s) (fp s (gen s) (order s)) one := by
  cases s <;> unfold Cong Int.ModEq <;> decide +kernel

private theorem split_power (x : T) (i : ℕ) (hi : i < 2^16)
    (hh : Cong (modulus s) (fp s x (period s)) (fp s (gen s) i)) (n : ℕ) :
    Cong (modulus s) (pow s x n)
      (mul s (fp s x (n%period s)) (pow s (gen s) (i*(n/period s)))) := by
  have hp : 0 < period s ∧ period s < 2^16 := by cases s <;> decide
  have hbase := (fast_sound s x 16 _ hp.2).symm.trans (hh.trans (fast_sound _ _ 16 _ hi))
  have ht := (fast_sound s x 16 _ ((Nat.mod_lt n hp.1).trans hp.2)).symm
  have h := mul_cong s ht (pow_cong s hbase (n/period s))
  rw [← pow_mul,← pow_mul,← pow_add,Nat.mod_add_div] at h
  exact h

private theorem gen_power (n : ℕ) :
    Cong (modulus s) (pow s (gen s) n) (fp s (gen s) (n%order s)) := by
  have ho : 0 < order s ∧ order s < 2^16 := by cases s <;> decide
  have hbase := (fast_sound s (gen s) 16 _ ho.2).symm.trans (gen_rel s).2.2.2
  have hh := mul_cong s (Cong.refl _ (pow s (gen s) (n%order s)))
    (pow_cong s hbase (n/order s))
  have h1 : ∀ j, pow s one j = one := by
    intro j
    induction j with
    | zero => cases s <;> rfl
    | succ j ih =>
      have he : pow s one (j+1) = mul s (pow s one j) one := by cases s <;> rfl
      rw [he,ih]
      cases s <;> rfl
  have h2 : ∀ x, mul s x one = x := by
    intro x
    cases s
    · exact Units.mul_one false _
    · exact Units.mul_one true _
    · exact U316.mul_one _
  rw [← pow_mul,← pow_add,Nat.mod_add_div,h1,h2] at hh
  exact hh.trans (fast_sound s (gen s) 16 _ ((Nat.mod_lt n ho.1).trans ho.2)).symm

private theorem regroup {a b g : T} {i j : ℕ} :
    mul s (mul s a (pow s g i)) (mul s b (pow s g j)) =
      mul s (mul s a b) (pow s g (i+j)) := by
  rw [← assoc,swap s a (pow s g i),assoc,pow_add]

private def pos (t : Triple) (i : ℕ) : T :=
  mul s (mul s (mul s (fp s (pi s) t.1) (fp s (u s) t.2.1)) (fp s (v s) t.2.2))
    (fp s (gen s) i)

private theorem pos_sound (a b c : ℕ) :
    ∃ i < order s, Cong (modulus s) (mul s (mul s (pow s (pi s) a) (pow s (u s) b))
      (pow s (v s) c)) (pos s (a%period s,b%period s,c%period s) i) := by
  obtain ⟨hp,hu,hv,-⟩ := gen_rel s
  have h := mul_cong s (mul_cong s
    (split_power s _ _ (by decide) hp a)
    (split_power s _ _ (by cases s <;> decide) hu b))
    (split_power s _ _ (by cases s <;> decide) hv c)
  rw [regroup,regroup] at h
  exact ⟨_,Nat.mod_lt _ (by cases s <;> decide),h.trans
    (mul_cong s (Cong.refl _ _) (gen_power s _))⟩

private def matchesPair (t : T) (p : ℤ × ℤ) : Bool :=
  decide ((-t.1) % (modulus s:ℤ) = p.1 % (modulus s:ℤ) ∧
    t.2.1 % (modulus s:ℤ) = p.2 % (modulus s:ℤ))

private def check (t : T) : Bool :=
  decide (t.2.2 % (modulus s:ℤ) ≠ 0) || (roots s).any (matchesPair s t)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
private theorem table :
    ((seeds s).all fun t => (List.range (order s)).all fun i => check s (pos s t i)) = true := by
  cases s <;> decide +kernel

/-- The common power of π generates the entire extra cyclic factor.
Consequently it suffices to test 11, 13 or 19 possibilities per triple. -/
theorem project {a b c : ℕ} {x y : ℤ}
    (ha : (a%period s,b%period s,c%period s) ∈ seeds s)
    (hc : Cong (modulus s) (-x,y,0)
      (mul s (mul s (pow s (pi s) a) (pow s (u s) b)) (pow s (v s) c))) :
    ∃ r ∈ roots s, x ≡ r.1 [ZMOD (modulus s:ℤ)] ∧ y ≡ r.2 [ZMOD (modulus s:ℤ)] := by
  obtain ⟨i,hi,h⟩ := pos_sound s a b c
  let q := pos s (a%period s,b%period s,c%period s) i
  have hh : Cong (modulus s) (-x,y,0) q := hc.trans h
  have hz : q.2.2 % (modulus s:ℤ) = 0 := by simpa using hh.2.2.symm.eq
  have ht : check s q = true :=
    List.all_eq_true.mp (List.all_eq_true.mp (table s) _ ha) _ (List.mem_range.mpr hi)
  simp only [check,hz,ne_eq,not_true_eq_false,decide_false,Bool.false_or] at ht
  obtain ⟨r,hr,he⟩ := List.any_eq_true.mp ht
  have hx : x ≡ -q.1 [ZMOD (modulus s:ℤ)] := by simpa using hh.1.neg
  simp only [matchesPair,decide_eq_true_eq] at he
  exact ⟨r,hr,hx.trans he.1,hh.2.1.trans he.2⟩

end Erdos699I3.Hessian.Cyclic
