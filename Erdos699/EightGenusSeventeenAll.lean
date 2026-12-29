module

public import Erdos699.EightGenusMatrix
public import Erdos699.EightGeoSignedExtract
import Mathlib.Tactic.ClearExcept

/-! # Degree seventeen with occupied lower bounds 3, 5, 5, 6

The degree 87 certificate leaves only five units of slack, so all
eight axis sections are full. Splitting at the middle entry in
row two gives one genus inequality on each side. No bound on the
number of marks is used.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset CutGrid
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000

private def cert3556 : Cut.Price.Proof :=
  .split [3,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
    (.done ⟨1,200,0,[-13748,-2303,-8374,-5021,-4109,-2527,-2868,-2532,6074,-6426,8560,-960,6074,-6426,8560,-960,-2919,874,0,-95,0,-1072,973,-95,-35,20,-3],[(0,9440)]⟩)
    (.done ⟨1,4,0,[62,-267,82,-98,-77,-42,-55,-45,-47,377,-328,137,-47,377,-328,137,134,-46,0,4,0,43,-45,4,2,-1,0],[(0,443)]⟩)

private theorem checked3556 :
    Cut.Price.check 240 36 (equations ⟨17,3,5,5,6⟩ ⟨0,0,0⟩ ⟨0,0,0⟩)
      (constraints ⟨17,3,5,5,6⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ []) cert3556 = true := by
  decide +kernel

theorem blocked_all_3556 {μ : GridPt → ℕ} {u v : Gap}
    (h : Data μ ⟨17,3,5,5,6⟩ u v)
    (hG : (∑ p ∈ triangleGrid, μ p * (μ p-1)) ≤ 240) : False := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have huv : u = ⟨0,0,0⟩ ∧ v = ⟨0,0,0⟩ := by
    have ht := h.cap
    clear * - ht
    rcases u with ⟨a,b,c⟩
    rcases v with ⟨e,f,g⟩
    simp only [Gap.cost,Pattern.w,Gap.mk.injEq] at ht ⊢
    omega
  rcases huv with ⟨rfl,rfl⟩
  exact price_impossible (ws:=[]) (cert:=cert3556) h hG hN checked3556

theorem no_seventeen_3556_all {n j : ℕ} {μ : GridPt → ℕ} {F : Biv}
    (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 17) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ q : GridPt, ∀ e : Exp2, e 0 + e 1 < μ q → (shiftAt (center q) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 17)
    (h0 : 5 ≤ sectionOrder μ 0) (h1 : 5 ≤ sectionOrder μ 1)
    (h2 : 6 ≤ sectionOrder μ 2) (h5 : 3 ≤ sectionOrder μ 5) : False := by
  have h := data_of (p:=⟨17,3,5,5,6⟩) hij hj hn hf hd hz hm hs
    h0 h1 h2 h5 (by decide) (by decide) (by decide) false
  have hq : (n,j) ∉ triangleGrid := by
    intro hmem
    obtain ⟨⟨t,i⟩,ht,he⟩ := mem_image.mp hmem
    have ht' : t < 8 := mem_range.mp (mem_sigma.mp ht).1
    have htn : t = n := congrArg Prod.fst he
    clear * - htn ht' hij hj
    omega
  have he := Cut.Price.genus_energy hf (show 2 ≤ F.totalDegree by rw [hd]; decide) hq hz (fun p _ => hm p)
  rw [hd] at he
  exact blocked_all_3556 (μ:=μ) h he

end Erdos699.Peaks.Eight.Quint.Geo
