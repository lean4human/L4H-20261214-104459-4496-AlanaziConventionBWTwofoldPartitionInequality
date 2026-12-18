import Target
import BWBridge
import Conjecture10_3b

/-- Transfer Kaan Basmacı's Theorem 1.3, expressed with sorted lists,
    to the two multiset counts in Alanazi et al., Conjecture 10.3 (BW).
    The accompanying Conjecture10_3b files credit the original MIT source. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  rw [BWBridge.count_even, BWBridge.count_odd]
  exact conjecture_10_3_b n hn
