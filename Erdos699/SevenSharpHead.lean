module

public import Erdos699.SevenChebyshev
public import Erdos699.SevenSharpAnalytic

@[expose] public section
namespace Erdos699.Seven.Analytic.Sharp

theorem sharp : Cut (4/5) := by
  intro C hc N
  have he : (4/5:ℚ) = cutRate / 2 := by norm_num [cutRate]
  rw [he]
  exact tail_bound_sharp hc N

end Erdos699.Seven.Analytic.Sharp
