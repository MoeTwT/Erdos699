module

public import OAI.NumberTheory.Beal.Bose.Gauss
public import OAI.NumberTheory.Beal.Cone.Costs
import OAI.NumberTheory.Beal.Bose.Zoom
import OAI.NumberTheory.Beal.Bose.Universality
public import OAI.NumberTheory.Beal.Bose
import OAI.NumberTheory.Beal.Bose.SeedTest
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.Profile.LogHaar


public section
namespace OAI.NumberTheory.Beal

open LocalModel.BoseImpl

@[instance] theorem bose : Bose where
  laws := boseLaws
  tends_μ L I hb _ hf := tends_μ I L hb hf
  tends_seed_loss := tends_seed_loss

theorem LocalModel.bose {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
    (L : LocalModel B p) : L.BoseLaws := Bose.laws L

end OAI.NumberTheory.Beal

-- Adapted for Lean and Mathlib 4.37.1 in the Erdos699 project.
