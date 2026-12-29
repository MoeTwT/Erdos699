module

public import Erdos699.EightSpanWeights
public import Erdos699.CenteredLevels
import all Erdos699.EightAbsProfile
import all Erdos699.WindowFloor

/-!
# Total depth forced by a staggered cell

The error in the sum of two coordinates is smaller than the sum of
their separate errors. Retaining this difference matters when the
degree-125 inequality is applied to a nearly balanced cell.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Span
open Nine ProfileCover ProfileSpeed.Refined

set_option Elab.async false
set_option maxHeartbeats 2400000

private theorem join {a b L C : ℕ} (ha : 4*a+L ≤ C) (hb : 4*b+L ≤ C) :
    4*max a b+L ≤ C := by omega

theorem high_frame {x : Quad} (hx : pairedBounds x) :
    4*high x + 2470584 ≤ x.sum + high (reconstructed (pairedProfile x)) := by
  obtain ⟨ha,hb,hc,hd⟩ := WindowCaps.upper hx
  exact join (join (ha.trans (Nat.add_le_add_left ((le_max_left _ _).trans (le_max_left _ _)) _))
    (hb.trans (Nat.add_le_add_left ((le_max_right _ _).trans (le_max_left _ _)) _)))
    (join (hc.trans (Nat.add_le_add_left ((le_max_left _ _).trans (le_max_right _ _)) _))
      (hd.trans (Nat.add_le_add_left ((le_max_right _ _).trans (le_max_right _ _)) _)))

theorem pair_frame {x : Quad} (hx : pairedBounds x) :
    4*pair x + (2*2470584+241168) ≤ 2*x.sum + pair (reconstructed (pairedProfile x)) := by
  obtain ⟨hu,hv,hw,_⟩ := frame hx (profile_good hx)
  let r := reconstructed (pairedProfile x)
  have hn : max (max (r.a+r.b) (r.a+r.c))
      (max (max (r.a+r.d) (r.b+r.c)) (max (r.b+r.d) (r.c+r.d))) ≤ pair r := le_rfl
  simp only [max_le_iff] at hn
  obtain ⟨⟨hab,hac⟩,⟨had,hbc⟩,hbd,hcd⟩ := hn
  refine join (join ?_ ?_) (join (join ?_ ?_) (join ?_ ?_))
  · clear * - hu hab
    simp only [r, reconstructed, Quad.sum] at *
    omega
  · clear * - hv hac
    simp only [r, reconstructed, Quad.sum] at *
    omega
  · clear * - hw had
    simp only [r, reconstructed, Quad.sum] at *
    omega
  · clear * - hw hbc
    simp only [r, reconstructed, Quad.sum] at *
    omega
  · clear * - hv hbd
    simp only [r, reconstructed, Quad.sum] at *
    omega
  · clear * - hu hcd
    simp only [r, reconstructed, Quad.sum] at *
    omega

def extra (t : Cell) : ℕ :=
  let r := reconstructed t
  (4*343999359 + 13*241168 + 542 - 500*2470584 - 17*high r - 13*pair r) / 2172

theorem extra_le {x : Quad} (hx : pairedBounds x)
    (hw : 343999359 ≤ 125*x.sum + 17*high x + 13*pair x) :
    extra (pairedProfile x) ≤ (x.sum - 2470584)/4 := by
  have ha := high_frame hx
  have hb := pair_frame hx
  dsimp only [extra]
  omega

end Erdos699.Peaks.Eight.Span
