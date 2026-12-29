module

public import Erdos699.EightJetLineCover
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.List.GetD

/-! # Data for checking a line schedule on triangular grid points -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction
open MvPolynomial

abbrev Sites := List (ℕ × ℕ × ℕ)
def coords (S : Sites) (i : Fin S.length) : Fin 2 → ℕ := ![S[i].1, S[i].2.1]
def orders (S : Sites) (i : Fin S.length) : ℕ := S[i].2.2

/-- The three groups are Y = b, X = Y + b, X = b, with b in [0,7]. -/
def cut (p : ℕ) [Fact p.Prime] (s : ℕ) : Line (ZMod p) :=
  if s < 8 then ⟨1, 0, by decide, 0, (s%8:ℕ)⟩ else
    ⟨0, 1, by decide, if s < 16 then 1 else 0, (s%8:ℕ)⟩

noncomputable def expr (p : ℕ) [Fact p.Prime] (ls : List ℕ) (i q : ℕ) : Plane (ZMod p) :=
  ((ls.take i).map (fun s => (cut p s).eqn)).prod * X (cut p (ls.getD i 0)).k ^ q

end Erdos699.JetCover.LineReduction
