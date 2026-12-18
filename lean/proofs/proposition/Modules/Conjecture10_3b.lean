/-
Kaan Basmacı, Complete Resolution of the Remaining Section 10 Conjectures
on Parity Bias in Integer Partitions, lean_10_3b.
https://zenodo.org/records/24783514
Adapted for Lean 4.35.0 and the Lean4Human verifier. Header and comments
updated. The archive licenses the paper and documentation under CC BY 4.0
and the Lean verification code under the MIT License.

MIT License
Copyright (c) 2026 Kaan Basmacı

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Conjecture10_3b.Defs
import Conjecture10_3b.Bounds
import Conjecture10_3b.TailDom
import Conjecture10_3b.Conj
import Conjecture10_3b.Bijections
import Conjecture10_3b.Finite



open Conj10_3b

theorem conjecture_10_3_b (n : Nat) (hn : n = 23 ∨ n ≥ 25) :
    (P_ou_ed_BW_list n).length > 2 * (P_ed_ou_BW_list n).length := by
  have hge6 : n ≥ 6 := by rcases hn with rfl | h <;> omega
  rw [BW_ineq_iff_sum_ineq n hge6]
  by_cases hbig : n ≥ 606
  · exact sum_ineq_ge_606 n hbig
  · apply sum_ineq_finite n
    rcases hn with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ⟨h, by omega⟩
