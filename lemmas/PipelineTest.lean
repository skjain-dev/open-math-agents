import Mathlib

-- audit: A105751.pipeline_test

namespace A105751

theorem pipeline_test (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ‖x‖ ≤ 1 := PadicInt.norm_le_one x

end A105751
