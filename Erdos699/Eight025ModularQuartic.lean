module

public import Erdos699.Eight025Monomial
public import Erdos699.Eight025ModularInverse

/-!
# Excluding a quartic by modular rank

A family of points gives one matrix row per point, with the fifteen
columns in exactly the order of the interpolation coefficients. A
certificate may use any subfamily of the marked points.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025.Poly
open Modular025

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {ρ : Type*} {p : ℕ} {P : Poly}

/-- The coefficient of Y⁴ has index zero. -/
def vector (P : Poly) : Fin 15 → ℤ :=
  ![P.k,P.p,P.q,P.r,P.s,P.u,P.v,P.w,P.x,P.y,P.a,P.b,P.c,P.d,P.e]

theorem pack_vector (P : Poly) : Box.pack P.vector = P := rfl

theorem val_vector (P : Poly) (X Y : ℤ) :
    P.val X Y = ∑ i, P.vector i * Box.mono X Y i := by
  exact Box.val_pack P.vector X Y

/-- All fifteen coefficients vanish when the point matrix has full
column rank modulo p. The indexing type may include repeated points. -/
theorem zero_of_rank {points : ρ → ℕ × ℕ} (hp : 1 < p)
    (hA : Full p (fun r => Box.mono (points r).1 (points r).2))
    (hz : ∀ r, P.val (points r).1 (points r).2 = 0) (i : Fin 15) : P.vector i = 0 := by
  apply zero_of_full hp hA
  intro r
  rw [← val_vector]
  exact hz r

theorem zero_val_of_rank {points : ρ → ℕ × ℕ} (hp : 1 < p)
    (hA : Full p (fun r => Box.mono (points r).1 (points r).2))
    (hz : ∀ r, P.val (points r).1 (points r).2 = 0) (X Y : ℤ) : P.val X Y = 0 := by
  rw [val_vector]
  exact Finset.sum_eq_zero (fun i _ => by rw [zero_of_rank (points:=points) hp hA hz i,zero_mul])

theorem no_vanishing {S : Finset (ℕ × ℕ)} (hp : 1 < p)
    (hA : Full p (fun r : S => Box.mono r.val.1 r.val.2))
    (hk : P.k ≠ 0) (hz : ∀ r ∈ S, P.val r.1 r.2 = 0) : False :=
  hk (zero_of_rank (points:=fun r : S => r.val) (P:=P) hp hA (fun r => hz r.val r.property) 0)

/-- A left inverse on any indexed subfamily already excludes the whole
configuration. Only the indicated points need to be checked. -/
theorem no_vanishing_of_check [Fintype ρ] {points : ρ → ℕ × ℕ}
    {B : Fin 15 → ρ → ℤ} (hp : 1 < p)
    (hc : check p (fun r => Box.mono (points r).1 (points r).2) B = true)
    (hk : P.k ≠ 0) (hz : ∀ r, P.val (points r).1 (points r).2 = 0) : False :=
  hk (zero_of_rank (points:=points) (P:=P) hp (full_of_check hc) hz 0)

/-- Exact row weights isolating Y⁴ also work when the other fourteen
columns fail to be independent. -/
theorem no_vanishing_of_weights [Fintype ρ] {points : ρ → ℕ × ℕ}
    {w : ρ → ℤ}
    (hc : isolates (fun r => Box.mono (points r).1 (points r).2) w 0 = true)
    (hk : P.k ≠ 0) (hz : ∀ r, P.val (points r).1 (points r).2 = 0) : False := by
  apply hk
  apply zero_of_isolates (x:=P.vector) hc
  intro r
  rw [← val_vector]
  exact hz r

end Erdos699.Peaks.Eight.Quartic025.Poly
