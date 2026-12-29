module

public import Erdos699.EightJointModularData
public import Erdos699.EightJointEscape

/-!
# Prime-power mass outside every modular line

Both bounds apply to all integer moduli at least two. In the affine
case neither the slope nor the intercept needs to be a unit.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm
open Finset Slots PairMass

set_option Elab.async false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1000000000

variable {n j m M : ℕ}

theorem escapes_of_small (h : Fails n j) (hm : 2 ≤ m)
    (hM0 : 0 < M) (hM : M^1000000 ≤ n^71910) : Escapes n m M :=
  fun _ _ _ hx hx' hc hc' => escape h hx hx' hm hc hc' hM0 hM

theorem modular_escape (h : Fails n j) (hm : 2 ≤ m)
    (hM0 : 0 < M) (hM : M^1000000 ≤ n^71910) (a b : ℕ) :
    ∃ p ∈ primes n, ¬ top n 8 p ∣ M ∧ ¬ (j%p ≡ a*(n%p)+b [MOD m]) :=
  affine_of_escapes h hm (escapes_of_small h hm hM0 hM) a b

theorem vertical_escape (h : Fails n j) (hm : 2 ≤ m)
    (hM0 : 0 < M) (hM : M^1000000 ≤ n^71910) (b : ℕ) :
    ∃ p ∈ primes n, ¬ top n 8 p ∣ M ∧ ¬ (n%p ≡ b [MOD m]) :=
  vertical_of_escapes h hm (escapes_of_small h hm hM0 hM) b

/-- To bound a filtered product it suffices to escape every small multiple. -/
theorem outside_mass (R : ℕ → Prop) [DecidablePred R]
    (he : ∀ M : ℕ, 0 < M → M^1000000 ≤ n^71910 →
      ∃ p ∈ primes n, ¬ top n 8 p ∣ M ∧ ¬ R p) :
    n^71910 < (∏ p ∈ (primes n).filter (fun p => ¬ R p), top n 8 p)^1000000 := by
  by_contra! h
  have hp : 0 < ∏ p ∈ (primes n).filter (fun p => ¬ R p), top n 8 p :=
    prod_pos fun _ hq => pow_pos (PairMass.mem (mem_filter.mp hq).1).1.pos _
  obtain ⟨p,hpr,hd,hr⟩ := he _ hp h
  exact hd (dvd_prod_of_mem (top n 8) (mem_filter.mpr ⟨hpr,hr⟩))

theorem modular_mass (h : Fails n j) (hm : 2 ≤ m) (a b : ℕ) :
    n^71910 < (∏ p ∈ (primes n).filter (fun p => ¬ (j%p ≡ a*(n%p)+b [MOD m])),
      top n 8 p)^1000000 :=
  outside_mass (fun p => j%p ≡ a*(n%p)+b [MOD m])
    (fun _ hM0 hM => modular_escape h hm hM0 hM a b)

theorem vertical_mass (h : Fails n j) (hm : 2 ≤ m) (b : ℕ) :
    n^71910 < (∏ p ∈ (primes n).filter (fun p => ¬ (n%p ≡ b [MOD m])),
      top n 8 p)^1000000 :=
  outside_mass (fun p => n%p ≡ b [MOD m])
    (fun _ hM0 hM => vertical_escape h hm hM0 hM b)

end Erdos699.Peaks.Eight.JointForm
