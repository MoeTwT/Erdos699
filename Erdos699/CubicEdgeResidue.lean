module

public import Erdos699.CubicEdge

/-!
# Incompatible residues at the cubic edge

After setting the row variable to zero and removing the common factor
j(j−1), the two polynomials cannot both vanish modulo 2^20. Thirteen
progressions suffice. A divided difference checks each progression at
its initial value and controls all higher terms.
-/

@[expose] public section
namespace Erdos699I3.EdgePower

def residueA (j : ℤ) : ℤ :=
  4271616 - 2340288*j + 3613184*j^2 - 1344304*j^3 - 275632*j^4 -
  564544*j^5 + 1085792*j^6 - 313024*j^7 + 158592*j^8 - 17304*j^9 -
  1392*j^10 - 2857*j^11 + 2039*j^12 - 334*j^13 + 74*j^14 - j^15 - j^16

def residueB (j : ℤ) : ℤ :=
  5680005120*j - 10635503616*j^2 + 17438095616*j^3 - 18315301120*j^4 +
  7914946176*j^5 + 404947328*j^6 - 11586894832*j^7 + 14936931216*j^8 -
  9862447760*j^9 + 5411626432*j^10 - 1803842712*j^11 + 412392456*j^12 +
  79129212*j^13 - 88465536*j^14 + 14992745*j^15 - 1580779*j^16 +
  1645425*j^17 - 752003*j^18 + 90331*j^19 - 13905*j^20 + 103*j^21 + 103*j^22

private def coeffA : List ℤ :=
  [4271616,-2340288,3613184,-1344304,-275632,-564544,1085792,-313024,
   158592,-17304,-1392,-2857,2039,-334,74,-1,-1]

private def coeffB : List ℤ :=
  [0,5680005120,-10635503616,17438095616,-18315301120,7914946176,404947328,
   -11586894832,14936931216,-9862447760,5411626432,-1803842712,412392456,
   79129212,-88465536,14992745,-1580779,1645425,-752003,90331,-13905,103,103]

private def value : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a :: p, x => a + x * value p x

private def divided (r : ℤ) : List ℤ → List ℤ
  | [] => []
  | _ :: p => value p r :: divided r p

private theorem expansion (p : List ℤ) (x r : ℤ) :
    value p x = value p r + (x-r) * value (divided r p) x := by
  induction p with
  | nil => simp [value, divided]
  | cons a p ih =>
    simp only [value, divided]
    linear_combination x * ih

private def stable (r m d : ℤ) : ℕ → ℤ → List ℤ → Bool
  | 0, w, _ => decide (d ∣ w)
  | n+1, w, p => decide (d ∣ w * value p r) && stable r m d n (w*m) (divided r p)

private theorem stable_dvd (r m d x : ℤ) (n : ℕ) (w : ℤ) (p : List ℤ)
    (h : stable r m d n w p = true) : d ∣ w * value p (r+m*x) := by
  induction n generalizing w p with
  | zero =>
    simp only [stable, decide_eq_true_eq] at h
    exact dvd_mul_of_dvd_left h _
  | succ n ih =>
    simp only [stable, Bool.and_eq_true, decide_eq_true_eq] at h
    have hd := ih (w*m) (divided r p) h.2
    rw [expansion p _ r, mul_add]
    refine dvd_add h.1 ?_
    convert dvd_mul_of_dvd_left hd x using 1
    ring

private def excludes (p : List ℤ) (r m d : ℤ) : Bool :=
  decide (d ∣ (2 : ℤ)^20 ∧ ¬ d ∣ value p r) && stable r m d 3 m (divided r p)

private theorem progression {j : ℤ} (p : List ℤ) (r m d : ℤ)
    (h : excludes p r m d = true) (hv : (2 : ℤ)^20 ∣ value p j) (hj : m ∣ j-r) :
    False := by
  simp only [excludes, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨x,hx⟩ := hj
  have he : j = r+m*x := by omega
  have hd := stable_dvd r m d x 3 m (divided r p) h.2
  apply h.1.2
  have ht := h.1.1.trans hv
  rw [expansion p j r, hx, he] at ht
  have he' : d ∣ m*x * value (divided r p) (r+m*x) := by
    convert dvd_mul_of_dvd_left hd x using 1
    ring
  exact (dvd_add_left he').mp ht

theorem no_roots (j : ℤ) (ha : (2 : ℤ)^20 ∣ residueA j)
    (hb : (2 : ℤ)^20 ∣ residueB j) : False := by
  have heA : residueA j = value coeffA j := by
    simp only [residueA, coeffA, value]
    ring
  have heB : residueB j = value coeffB j := by
    simp only [residueB, coeffB, value]
    ring
  rw [heA] at ha
  rw [heB] at hb
  have cases : 16 ∣ j-0 ∨ 64 ∣ j-8 ∨ 64 ∣ j-40 ∨ 32 ∣ j-24 ∨
      8 ∣ j-4 ∨ 8 ∣ j-2 ∨ 16 ∣ j-6 ∨ 16 ∣ j-14 ∨ 16 ∣ j-1 ∨
      16 ∣ j-9 ∨ 8 ∣ j-5 ∨ 8 ∣ j-3 ∨ 8 ∣ j-7 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact progression coeffA 0 16 1024 (by decide +kernel) ha h
  · exact progression coeffB 8 64 1048576 (by decide +kernel) hb h
  · exact progression coeffA 40 64 4096 (by decide +kernel) ha h
  · exact progression coeffA 24 32 2048 (by decide +kernel) ha h
  · exact progression coeffA 4 8 512 (by decide +kernel) ha h
  · exact progression coeffA 2 8 1024 (by decide +kernel) ha h
  · exact progression coeffA 6 16 8192 (by decide +kernel) ha h
  · exact progression coeffA 14 16 4096 (by decide +kernel) ha h
  · exact progression coeffA 1 16 1024 (by decide +kernel) ha h
  · exact progression coeffA 9 16 1024 (by decide +kernel) ha h
  · exact progression coeffA 5 8 256 (by decide +kernel) ha h
  · exact progression coeffA 3 8 256 (by decide +kernel) ha h
  · exact progression coeffB 7 8 1024 (by decide +kernel) hb h

end Erdos699I3.EdgePower
