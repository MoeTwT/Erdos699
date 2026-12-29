module

public import Erdos699.EightSphereRecover
public import Erdos699.EightGeoSignedSphere
import all Erdos699.EightGeoSignedCut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A quadratic certificate for the energy of the recovered coordinates

The last coordinate of the reduced vector is one. This permits a
homogeneous identity incorporating the affine shift, the constant
energy budget, and any nonnegative combination of the inequality rows.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Cut.Sphere
set_option Elab.async false
set_option maxHeartbeats 1700000

def lastUnit (n : ℕ) : Row := List.replicate n 0 ++ [1]

def genusPart (t : ℕ) (p : Row) : List Row → List QuadTerm
  | [] => []
  | a::v => (-(t:ℤ),a,add a (mul (-1) p)) :: genusPart t p v

def energyCheck (g t : ℕ) (B : ℤ) (v : List Row) (l : List Layer)
    (u : List (ℕ × ℕ)) (c : List Row) : Bool :=
  let p := lastUnit l.length
  checkZero (ell l ++ ((t:ℤ)*g-B,p,p) ::
    (-1,p,compose (p::v) (Cut.sub c u)) :: genusPart t p v)

theorem squareSum_append (z : Row) (a b : List QuadTerm) :
    squareSum z (a ++ b) = squareSum z a + squareSum z b := by
  induction a with
  | nil => simp [squareSum]
  | cons q a ih =>
    obtain ⟨k,r,s⟩ := q
    rw [List.cons_append,squareSum,squareSum,ih,add_assoc]

theorem lastUnit_eval {z : Row} {n : ℕ} (hz : z.length = n) :
    dotZ (z ++ [1]) (lastUnit n) = 1 := by
  rw [lastUnit,←hz,dot_pad]
  rfl

theorem recovered_eval {x : List ℕ} {z p : Row} {v : List Row}
    (hp : dotZ z p = 1) (hx : v.map (dotZ z) = x.map Int.ofNat) (r : Row) :
    dotZ z (compose (p::v) r) = dot (1::x) r := by
  rw [compose_sound,List.map_cons,hx,hp]
  exact dotZ_nat (1::x) r

private theorem int_energy (n : ℕ) :
    ((n * (n-1) : ℕ) : ℤ) = (n:ℤ)*(n-1) := by
  cases n <;> simp

private theorem genus_eval {x : List ℕ} {z p : Row} {v : List Row}
    (hp : dotZ z p = 1) (hx : v.map (dotZ z) = x.map Int.ofNat) (t : ℕ) :
    squareSum z (genusPart t p v) = -(t:ℤ) * Price.energy x := by
  induction v generalizing x with
  | nil =>
    cases x with
    | nil => simp [genusPart,squareSum,Price.energy]
    | cons => simp at hx
  | cons a v ih =>
    cases x with
    | nil => simp at hx
    | cons m x =>
      simp only [List.map_cons,List.cons.injEq] at hx
      rw [genusPart,squareSum,dotZ_add,dotZ_mul,hp,hx.1,ih hx.2]
      have hs : Price.energy (m::x) = m*(m-1) + Price.energy x := by
        simp [Price.energy]
      rw [hs,Nat.cast_add,int_energy]
      change -(t:ℤ)*(m:ℤ)*((m:ℤ)+ -1*1) + _ = _
      ring

theorem energy_sound {x : List ℕ} {z : Row} {g t : ℕ} {B : ℤ} {v : List Row}
    {l : List Layer} {u : List (ℕ × ℕ)} {c : List Row}
    (hz : z.length = l.length)
    (hx : v.map (dotZ (z++[1])) = x.map Int.ofNat) (hc : Holds x c)
    (hg : Price.energy x ≤ g) (ho : energyCheck g t B v l u c = true) :
    energy l (z++[1]) ≤ B := by
  have hp := lastUnit_eval hz
  unfold energyCheck at ho
  have he := zero_sound ho (z++[1])
  rw [squareSum_append,squareSum,squareSum,hp,recovered_eval hp hx,genus_eval hp hx] at he
  have hle := mul_le_mul_of_nonneg_left (show (Price.energy x:ℤ) ≤ g by omega)
    (show (0:ℤ) ≤ t by omega)
  unfold energy
  linarith only [he,hle,Cut.dot_sub hc u]

end Erdos699.Peaks.Eight.Quint.Geo.Cut.Sphere
