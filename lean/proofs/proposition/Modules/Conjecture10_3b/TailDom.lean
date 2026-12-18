/-
Kaan Basmacı, Complete Resolution of the Remaining Section 10 Conjectures
on Parity Bias in Integer Partitions, lean_10_3b.
https://zenodo.org/records/24783514
Adapted for Lean 4.35.0 and the Lean4Human verifier. Header and comments
updated. The archive licenses the paper and documentation under CC BY 4.0
and the Lean verification code under the MIT License.
Updated conditional rewrites and removed unused simplifier arguments.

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

import Conjecture10_3b.Bounds

/-!
# Lemma B4 and Main Sum Inequality for `n ≥ 606` (Conjecture 10.3(b))

Uses the pools from Lemma B3 (`Pool_2`, `Pool_3`, `Pool_4`, `Pool_5`) and the
`R_rem M < p_le 8 (M - 18)` closure from Lemma B5 to prove the main sum inequality
for all `n ≥ 606`.
-/

namespace Conj10_3b

/-! ## Helper: sum over `r ≥ 6` loses at most 1 -/

theorem pronic_inj {r₁ r₂ : Nat} (h : r₁ * (r₁ + 1) = r₂ * (r₂ + 1)) : r₁ = r₂ := by
  by_cases hlt : r₁ < r₂
  · have h1 : r₁ * (r₁ + 1) < r₂ * (r₂ + 1) := by
      have := Nat.mul_lt_mul_of_lt_of_le hlt (by omega : r₁ + 1 ≤ r₂ + 1) (by omega : 0 < r₂ + 1)
      exact this
    omega
  · by_cases hgt : r₂ < r₁
    · have h1 : r₂ * (r₂ + 1) < r₁ * (r₁ + 1) := by
        have := Nat.mul_lt_mul_of_lt_of_le hgt (by omega : r₂ + 1 ≤ r₁ + 1) (by omega : 0 < r₁ + 1)
        exact this
      omega
    · omega

theorem A_eq_sum_ge_two_Y_or_pronic (r n : Nat) (hr : r ≥ 1) :
    (n ≠ r * (r + 1) → A_eq_sum r n ≥ 2 * Y_eq_sum r n) ∧
    (n = r * (r + 1) → A_eq_sum r n + 1 = 2 * Y_eq_sum r n) := by
  constructor
  · intro hne
    by_cases hlt : n < r * (r + 1)
    · unfold A_eq_sum Y_eq_sum; simp [hlt]
    · have hgt : n > r * (r + 1) := by omega
      have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hpar with hev | hodd
      · have := A_eq_sum_even_ge r n hr hgt hev; omega
      · have := A_eq_sum_odd_ge r n hr hgt hodd; omega
  · intro heq
    subst heq
    have ⟨hA, hY⟩ := A_eq_sum_pronic r hr
    omega

/-- For any `N`, summing over `6 ≤ r < N` loses at most 1: `∑ A_r + 1 ≥ 2 * ∑ Y_r`. -/
theorem tail_r_ge_6_ge (N n : Nat) :
    sumRange N (fun r => if r ≥ 6 then A_eq_sum r n else 0) + 1 ≥
    2 * sumRange N (fun r => if r ≥ 6 then Y_eq_sum r n else 0) := by
  have hboth : ∀ K,
      ((∀ r, 6 ≤ r → r < K → n ≠ r * (r + 1)) →
        sumRange K (fun r => if r ≥ 6 then A_eq_sum r n else 0) ≥
        2 * sumRange K (fun r => if r ≥ 6 then Y_eq_sum r n else 0)) ∧
      (sumRange K (fun r => if r ≥ 6 then A_eq_sum r n else 0) + 1 ≥
        2 * sumRange K (fun r => if r ≥ 6 then Y_eq_sum r n else 0)) := by
    intro K
    induction K with
    | zero =>
      constructor
      · intro _; simp [sumRange]
      · simp [sumRange]
    | succ K ih =>
      obtain ⟨ih_no, ih_one⟩ := ih
      constructor
      · intro hno
        rw [sumRange_succ, sumRange_succ]
        have hprev := ih_no (fun r h1 h2 => hno r h1 (by omega))
        by_cases hK6 : K ≥ 6
        · simp only [hK6, ↓reduceIte]
          have hge := (A_eq_sum_ge_two_Y_or_pronic K n (by omega)).1 (hno K hK6 (by omega))
          omega
        · simp only [hK6, ↓reduceIte]; omega
      · rw [sumRange_succ, sumRange_succ]
        by_cases hK6 : K ≥ 6
        · simp only [hK6, ↓reduceIte]
          by_cases hhit : n = K * (K + 1)
          · have hno_prev : ∀ r, 6 ≤ r → r < K → n ≠ r * (r + 1) := by
              intro r _ hrK hrn
              have := pronic_inj (hhit.symm.trans hrn)
              omega
            have hprev := ih_no hno_prev
            have hpr := (A_eq_sum_ge_two_Y_or_pronic K n (by omega)).2 hhit
            omega
          · have hge := (A_eq_sum_ge_two_Y_or_pronic K n (by omega)).1 hhit
            omega
        · simp only [hK6, ↓reduceIte]; omega
  exact (hboth N).2

/-! ## Pool 5 single-term lower bound (`s = 6` gives `p_le 8 (M - 18)`) -/

theorem Pool5_odd_ge (M : Nat) (hM : M ≥ 20) :
    Pool_odd 5 (M - 12) ≥ p_le 17 (M - 18) := by
  unfold Pool_odd
  have hmem : 6 ∈ (List.range (M - 12 + 1)).filter (fun s => s % 11 != 5 && s % 11 != 4) := by
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne]; omega
  obtain ⟨s, u, hsu⟩ := List.append_of_mem hmem
  rw [hsu, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have h1 : p_le 17 (M - 18) ≤ p_le (5 + 1 + 2 * 6) (M - 12 - 6) := by
    have heq : M - 12 - 6 = M - 18 := by omega
    rw [heq]; exact p_le_mono_k (by omega)
  omega

theorem Pool5_even_ge (M : Nat) (hM : M ≥ 20) :
    Pool_even 5 (M - 12) ≥ p_le 17 (M - 18) := by
  unfold Pool_even
  have hmem : 6 ∈ (List.range (M - 12 + 1)).filter (fun s => 6 ≤ s && s % 11 != 0 && s % 11 != 10) := by
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]; omega
  obtain ⟨s, u, hsu⟩ := List.append_of_mem hmem
  rw [hsu, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have h1 : p_le 17 (M - 18) ≤ p_le (5 + 2 * 6) (M - 12 - 6) := by
    have heq : M - 12 - 6 = M - 18 := by omega
    rw [heq]; exact p_le_mono_k (by omega)
  omega

/-! ## Helper: split `sumRange` into head `< K` and tail `≥ K` -/

theorem sumRange_split_head (N K : Nat) (hKN : K ≤ N) (f : Nat → Nat) :
    sumRange N f = sumRange K f + (((List.range N).filter (fun j => decide (K ≤ j))).map f).sum := by
  induction N with
  | zero =>
    have : K = 0 := by omega
    subst this; simp [sumRange]
  | succ N ih =>
    by_cases h : K = N + 1
    · subst h
      have hnil : (List.range (N + 1)).filter (fun j => decide (N + 1 ≤ j)) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simp only [List.mem_range] at hx; simp; omega
      rw [hnil]; simp
    · rw [sumRange_succ, List.range_succ, List.filter_append, List.map_append, List.sum_append]
      have hge : K ≤ N := by omega
      have ih' := ih hge
      simp only [List.filter_cons, decide_eq_true_eq, hge, ↓reduceIte, List.filter_nil,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega

/-! ## Explicit tail maps for Lemma B4 -/

def s2_odd (j : Nat) : Nat :=
  5 * (j / 3) + if j % 3 = 0 then 0 else if j % 3 = 1 then 3 else 4

def s3_odd (j : Nat) : Nat :=
  7 * (j / 5) + if j % 5 = 0 then 0 else if j % 5 = 1 then 1 else if j % 5 = 2 then 4 else if j % 5 = 3 then 5 else 6

def s4_odd (j : Nat) : Nat :=
  9 * (j / 7) + if j % 7 = 0 then 0 else if j % 7 = 1 then 1 else if j % 7 = 2 then 2 else if j % 7 = 3 then 5 else if j % 7 = 4 then 6 else if j % 7 = 5 then 7 else 8

def s2_even (j : Nat) : Nat :=
  5 * (j / 3) + if j % 3 = 0 then 1 else if j % 3 = 1 then 2 else 3

def s3_even (j : Nat) : Nat :=
  7 * (j / 5) + if j % 5 = 0 then 1 else if j % 5 = 1 then 2 else if j % 5 = 2 then 3 else if j % 5 = 3 then 4 else 5

def s4_even (j : Nat) : Nat :=
  9 * (j / 7) + if j % 7 = 0 then 1 else if j % 7 = 1 then 2 else if j % 7 = 2 then 3 else if j % 7 = 3 then 4 else if j % 7 = 4 then 5 else if j % 7 = 5 then 6 else 7

theorem linear_block_inj (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (f : Nat → Nat)
    (hf : ∀ r < a, f r < b)
    (hinj : ∀ r₁ < a, ∀ r₂ < a, f r₁ = f r₂ → r₁ = r₂)
    {j₁ j₂ : Nat} (h : b * (j₁ / a) + f (j₁ % a) = b * (j₂ / a) + f (j₂ % a)) : j₁ = j₂ := by
  have hr1 : j₁ % a < a := Nat.mod_lt j₁ ha
  have hr2 : j₂ % a < a := Nat.mod_lt j₂ ha
  have hf1 : f (j₁ % a) < b := hf _ hr1
  have hf2 : f (j₂ % a) < b := hf _ hr2
  have hmod : f (j₁ % a) = f (j₂ % a) := by
    have hm := congrArg (· % b) h
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hf1, Nat.mod_eq_of_lt hf2] at hm
    exact hm
  have hrm : j₁ % a = j₂ % a := hinj _ hr1 _ hr2 hmod
  have hq : j₁ / a = j₂ / a := by
    have : b * (j₁ / a) = b * (j₂ / a) := by omega
    exact Nat.eq_of_mul_eq_mul_left hb this
  have h1 := Nat.div_add_mod j₁ a
  have h2 := Nat.div_add_mod j₂ a
  rw [hq, hrm] at h1
  omega

theorem s2_odd_props (j : Nat) (hj : j ≥ 3) :
    s2_odd j ≥ 5 ∧ s2_odd j % 5 ≠ 1 ∧ s2_odd j % 5 ≠ 2 ∧ j ≤ s2_odd j ∧ s2_odd j ≤ 3 * j - 2 := by
  unfold s2_odd
  by_cases h0 : j % 3 = 0
  · simp [h0]; omega
  · by_cases h1 : j % 3 = 1
    · simp [h1]; omega
    · simp [h0, h1]; omega

theorem s2_odd_inj {j₁ j₂ : Nat} (h : s2_odd j₁ = s2_odd j₂) : j₁ = j₂ :=
  linear_block_inj 3 5 (by omega) (by omega)
    (fun r => if r = 0 then 0 else if r = 1 then 3 else 4)
    (by intro r hr; revert r; decide)
    (by intro r₁ h1 r₂ h2 heq; revert r₁ r₂; decide) h

theorem s3_odd_props (j : Nat) (hj : j ≥ 4) :
    s3_odd j ≥ 6 ∧ s3_odd j % 7 ≠ 2 ∧ s3_odd j % 7 ≠ 3 ∧ j ≤ s3_odd j ∧ s3_odd j ≤ 3 * j - 5 := by
  unfold s3_odd
  by_cases h0 : j % 5 = 0
  · simp [h0]; omega
  · by_cases h1 : j % 5 = 1
    · simp [h1]; omega
    · by_cases h2 : j % 5 = 2
      · simp [h2]; omega
      · by_cases h3 : j % 5 = 3
        · simp [h3]; omega
        · simp [h0, h1, h2, h3]; omega

theorem s3_odd_inj {j₁ j₂ : Nat} (h : s3_odd j₁ = s3_odd j₂) : j₁ = j₂ :=
  linear_block_inj 5 7 (by omega) (by omega)
    (fun r => if r = 0 then 0 else if r = 1 then 1 else if r = 2 then 4 else if r = 3 then 5 else 6)
    (by intro r hr; revert r; decide)
    (by intro r₁ h1 r₂ h2 heq; revert r₁ r₂; decide) h

theorem s4_odd_props (j : Nat) (hj : j ≥ 6) :
    s4_odd j ≥ 8 ∧ s4_odd j % 9 ≠ 3 ∧ s4_odd j % 9 ≠ 4 ∧ j - 1 ≤ s4_odd j ∧ s4_odd j ≤ 3 * j - 9 := by
  unfold s4_odd
  by_cases h0 : j % 7 = 0
  · simp [h0]; omega
  · by_cases h1 : j % 7 = 1
    · simp [h1]; omega
    · by_cases h2 : j % 7 = 2
      · simp [h2]; omega
      · by_cases h3 : j % 7 = 3
        · simp [h3]; omega
        · by_cases h4 : j % 7 = 4
          · simp [h4]; omega
          · by_cases h5 : j % 7 = 5
            · simp [h5]; omega
            · simp [h0, h1, h2, h3, h4, h5]; omega

theorem s4_odd_inj {j₁ j₂ : Nat} (h : s4_odd j₁ = s4_odd j₂) : j₁ = j₂ :=
  linear_block_inj 7 9 (by omega) (by omega)
    (fun r => if r = 0 then 0 else if r = 1 then 1 else if r = 2 then 2 else if r = 3 then 5 else if r = 4 then 6 else if r = 5 then 7 else 8)
    (by intro r hr; revert r; decide)
    (by intro r₁ h1 r₂ h2 heq; revert r₁ r₂; decide) h

theorem s2_even_props (j : Nat) (hj : j ≥ 3) :
    s2_even j ≥ 6 ∧ s2_even j % 5 ≠ 0 ∧ s2_even j % 5 ≠ 4 ∧ j ≤ s2_even j ∧ s2_even j ≤ 3 * j - 2 := by
  unfold s2_even
  by_cases h0 : j % 3 = 0
  · simp [h0]; omega
  · by_cases h1 : j % 3 = 1
    · simp [h1]; omega
    · simp [h0, h1]; omega

theorem s2_even_inj {j₁ j₂ : Nat} (h : s2_even j₁ = s2_even j₂) : j₁ = j₂ :=
  linear_block_inj 3 5 (by omega) (by omega)
    (fun r => if r = 0 then 1 else if r = 1 then 2 else 3)
    (by intro r hr; revert r; decide)
    (by intro r₁ h1 r₂ h2 heq; revert r₁ r₂; decide) h

theorem s3_even_props (j : Nat) (hj : j ≥ 4) :
    s3_even j ≥ 5 ∧ s3_even j % 7 ≠ 0 ∧ s3_even j % 7 ≠ 6 ∧ j ≤ s3_even j ∧ s3_even j ≤ 3 * j - 5 := by
  unfold s3_even
  by_cases h0 : j % 5 = 0
  · simp [h0]; omega
  · by_cases h1 : j % 5 = 1
    · simp [h1]; omega
    · by_cases h2 : j % 5 = 2
      · simp [h2]; omega
      · by_cases h3 : j % 5 = 3
        · simp [h3]; omega
        · simp [h0, h1, h2, h3]; omega

theorem s3_even_inj {j₁ j₂ : Nat} (h : s3_even j₁ = s3_even j₂) : j₁ = j₂ :=
  linear_block_inj 5 7 (by omega) (by omega)
    (fun r => if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 3 else if r = 3 then 4 else 5)
    (by intro r hr; revert r; decide)
    (by intro r₁ h1 r₂ h2 heq; revert r₁ r₂; decide) h

theorem s4_even_props (j : Nat) (hj : j ≥ 5) :
    s4_even j ≥ 6 ∧ s4_even j % 9 ≠ 0 ∧ s4_even j % 9 ≠ 8 ∧ j - 1 ≤ s4_even j ∧ s4_even j ≤ 3 * j - 9 := by
  unfold s4_even
  by_cases h0 : j % 7 = 0
  · simp [h0]; omega
  · by_cases h1 : j % 7 = 1
    · simp [h1]; omega
    · by_cases h2 : j % 7 = 2
      · simp [h2]; omega
      · by_cases h3 : j % 7 = 3
        · simp [h3]; omega
        · by_cases h4 : j % 7 = 4
          · simp [h4]; omega
          · by_cases h5 : j % 7 = 5
            · simp [h5]; omega
            · simp [h0, h1, h2, h3, h4, h5]; omega

theorem s4_even_inj {j₁ j₂ : Nat} (h : s4_even j₁ = s4_even j₂) : j₁ = j₂ :=
  linear_block_inj 7 9 (by omega) (by omega)
    (fun r => if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 3 else if r = 3 then 4 else if r = 4 then 5 else if r = 5 then 6 else 7)
    (by intro r hr; revert r; decide)
    (by intro r₁ h1 r₂ h2 heq; revert r₁ r₂; decide) h

/-! ## Lemma B4: Pool domination for odd and even `n ≥ 606` -/

/-- Helper to peel a single element `x ∈ L` out of `(L.map f).sum` when `L.Nodup`. -/
theorem peel_one_from_sum {L : List Nat} {f : Nat → Nat} (x : Nat)
    (hnd : L.Nodup) (hx : x ∈ L) :
    (L.map f).sum = f x + ((L.filter (fun s => s != x)).map f).sum := by
  obtain ⟨u, v, huv⟩ := List.append_of_mem hx
  subst huv
  have hnd' := List.nodup_append.mp hnd
  have hx_not_u : x ∉ u := fun h => (hnd'.2.2 x h x (by simp)) rfl
  have hx_not_v : x ∉ v := (List.nodup_cons.mp hnd'.2.1).1
  have hfu : u.filter (fun s => s != x) = u :=
    List.filter_eq_self.mpr (fun a ha => by simp; intro h; exact hx_not_u (h ▸ ha))
  have hfv : v.filter (fun s => s != x) = v :=
    List.filter_eq_self.mpr (fun a ha => by simp; intro h; exact hx_not_v (h ▸ ha))
  simp [List.filter_append, hfu, hfv, List.map_append, List.sum_append]
  omega

/-- Odd case of Lemma B4 (`n = 2*M + 7`, `M ≥ 20`). -/
theorem pools_odd_dom (M : Nat) (hM : M ≥ 20) :
    Pool_odd 2 M + Pool_odd 3 (M - 3) + Pool_odd 4 (M - 7) + R_rem M ≥
    po3_sum (2 * M + 7) + 2 * po3_sum (2 * M + 8) + 1 := by
  -- Express po3_sum (2M+7) and po3_sum (2M+8)
  have hpo3_odd : po3_sum (2 * M + 7) =
      sumRange (M + 3) (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j)) := by
    unfold po3_sum
    have h1 : (2 * M + 7) % 2 = 1 := by omega
    have h2 : (2 * M + 7 - 7) / 2 = M := by omega
    simp [h1]
  have hpo3_ev : po3_sum (2 * M + 8) =
      sumRange (M + 4) (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j)) := by
    unfold po3_sum
    have h1 : ¬ ((2 * M + 8) % 2 = 1) := by omega
    have h2 : (2 * M + 8 - 6) / 2 = M + 1 := by omega
    simp
  rw [hpo3_odd, hpo3_ev]
  -- Split po3(2M+7) at j=3, Copy 1 of Y1 at j=4, Copy 2 of Y1 at j=6
  rw [sumRange_split_head (M + 3) 3 (by omega)]
  have hsplit4 := sumRange_split_head (M + 4) 4 (by omega) (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j))
  have hsplit6 := sumRange_split_head (M + 4) 6 (by omega) (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j))
  -- Pool 2: peel s = 4 (covers j=3 of Copy 1), rest covers j ≥ 3 of po3(2M+7)
  have hP2 : Pool_odd 2 M ≥
      p_le_sub 8 (M + 1) 9 +
      (((List.range (M + 3)).filter (fun j => decide (3 ≤ j))).map
        (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum := by
    unfold Pool_odd
    let L2 := (List.range (M + 1)).filter (fun s => s % 5 != 2 && s % 5 != 1)
    have hnd2 : L2.Nodup := List.nodup_range.filter _
    have h4mem : 4 ∈ L2 := by simp [L2]; omega
    rw [peel_one_from_sum 4 hnd2 h4mem]
    have h4ge : p_le_sub 8 (M + 1) 9 ≤ p_le (2 + 1 + 2 * 4) (M - 4) := by
      unfold p_le_sub; rw [ite_eq_left (by omega)]
      exact Nat.le_trans (p_le_mono_k (by omega)) (p_le_mono_m (by omega) (by omega))
    have htail : (((List.range (M + 3)).filter (fun j => decide (3 ≤ j))).map
          (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum ≤
        ((L2.filter (fun s => s != 4)).map (fun s => p_le (2 + 1 + 2 * s) (M - s))).sum := by
      -- Drop j where 3*j > M + 2
      let A := (List.range (M + 3)).filter (fun j => decide (3 ≤ j ∧ 3 * j ≤ M + 2))
      have hA_eq : (((List.range (M + 3)).filter (fun j => decide (3 ≤ j))).map
            (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum =
          (A.map (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum := by
        have : ∀ l : List Nat, ((l.filter (fun j => decide (3 ≤ j))).map
              (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum =
            ((l.filter (fun j => decide (3 ≤ j ∧ 3 * j ≤ M + 2))).map
              (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum := by
          intro l; induction l with
          | nil => simp
          | cons a t ih =>
            by_cases h1 : 3 ≤ a
            · by_cases h2 : 3 * a ≤ M + 2
              · simp [h1, h2, ih]
              · have h0 : p_le_sub (2 * a + 1) (M + 2) (3 * a) = 0 := by simp [p_le_sub, h2]
                simp [h1, h2, h0, ih]
            · simp [h1, ih]
        exact this (List.range (M + 3))
      rw [hA_eq]
      apply sum_le_sum_of_inj s2_odd (List.nodup_range.filter _)
      · intro j hj
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        have ⟨hge5, hm1, hm2, _, hle⟩ := s2_odd_props j hj.2.1
        simp only [L2, List.mem_filter, List.mem_range, bne_iff_ne, Bool.and_eq_true]
        omega
      · intro x _ y _ h; exact s2_odd_inj h
      · intro j hj
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        have ⟨_, _, _, hgej, hle⟩ := s2_odd_props j hj.2.1
        simp only [p_le_sub, hj.2.2, ↓reduceIte]
        exact Nat.le_trans (p_le_mono_k (by omega)) (p_le_mono_m (by omega) (by omega))
    omega
  -- Pool 3: peel s = 4 (j=3 of Copy 2) and s = 5 (j=4 of Copy 2), rest covers j ≥ 4 of Copy 1
  have hP3 : Pool_odd 3 (M - 3) ≥
      p_le_sub 8 (M + 1) 9 + p_le_sub 10 (M + 1) 12 +
      (((List.range (M + 4)).filter (fun j => decide (4 ≤ j))).map
        (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j))).sum := by
    unfold Pool_odd
    let L3 := (List.range (M - 3 + 1)).filter (fun s => s % 7 != 3 && s % 7 != 2)
    have hnd3 : L3.Nodup := List.nodup_range.filter _
    have h4mem : 4 ∈ L3 := by simp [L3]; omega
    rw [peel_one_from_sum 4 hnd3 h4mem]
    have h5mem : 5 ∈ L3.filter (fun s => s != 4) := by simp [L3]; omega
    rw [peel_one_from_sum 5 (hnd3.filter _) h5mem]
    have h4ge : p_le_sub 8 (M + 1) 9 ≤ p_le (3 + 1 + 2 * 4) (M - 3 - 4) := by
      unfold p_le_sub; rw [ite_eq_left (by omega)]
      exact Nat.le_trans (p_le_mono_k (by omega)) (p_le_mono_m (by omega) (by omega))
    have h5ge : p_le_sub 10 (M + 1) 12 ≤ p_le (3 + 1 + 2 * 5) (M - 3 - 5) := by
      unfold p_le_sub; rw [ite_eq_left (by omega)]
      exact Nat.le_trans (p_le_mono_k (by omega)) (p_le_mono_m (by omega) (by omega))
    have htail : (((List.range (M + 4)).filter (fun j => decide (4 ≤ j))).map
          (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j))).sum ≤
        (((L3.filter (fun s => s != 4)).filter (fun s => s != 5)).map
          (fun s => p_le (3 + 1 + 2 * s) (M - 3 - s))).sum := by
      let A := (List.range (M + 4)).filter (fun j => decide (4 ≤ j ∧ 3 * j ≤ M + 1))
      have hA_eq : (((List.range (M + 4)).filter (fun j => decide (4 ≤ j))).map
            (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j))).sum =
          (A.map (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j))).sum := by
        have : ∀ l : List Nat, ((l.filter (fun j => decide (4 ≤ j))).map
              (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j))).sum =
            ((l.filter (fun j => decide (4 ≤ j ∧ 3 * j ≤ M + 1))).map
              (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j))).sum := by
          intro l; induction l with
          | nil => simp
          | cons a t ih =>
            by_cases h1 : 4 ≤ a
            · by_cases h2 : 3 * a ≤ M + 1
              · simp [h1, h2, ih]
              · have h0 : p_le_sub (2 * a + 2) (M + 1) (3 * a) = 0 := by simp [p_le_sub, h2]
                simp [h1, h2, h0, ih]
            · simp [h1, ih]
        exact this (List.range (M + 4))
      rw [hA_eq]
      apply sum_le_sum_of_inj s3_odd (List.nodup_range.filter _)
      · intro j hj
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        have ⟨hge6, hm1, hm2, _, hle⟩ := s3_odd_props j hj.2.1
        simp only [L3, List.mem_filter, List.mem_range, bne_iff_ne, Bool.and_eq_true]
        omega
      · intro x _ y _ h; exact s3_odd_inj h
      · intro j hj
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        have ⟨_, _, _, hgej, hle⟩ := s3_odd_props j hj.2.1
        simp only [p_le_sub, hj.2.2, ↓reduceIte]
        exact Nat.le_trans (p_le_mono_k (by omega)) (p_le_mono_m (by omega) (by omega))
    omega
  -- Pool 4: peel s = 6 (j=5 of Copy 2), rest covers j ≥ 6 of Copy 2
  have hP4 : Pool_odd 4 (M - 7) ≥
      p_le_sub 12 (M + 1) 15 +
      (((List.range (M + 4)).filter (fun j => decide (6 ≤ j))).map
        (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j))).sum := by
    unfold Pool_odd
    let L4 := (List.range (M - 7 + 1)).filter (fun s => s % 9 != 4 && s % 9 != 3)
    have hnd4 : L4.Nodup := List.nodup_range.filter _
    have h6mem : 6 ∈ L4 := by simp [L4]; omega
    rw [peel_one_from_sum 6 hnd4 h6mem]
    have h6ge : p_le_sub 12 (M + 1) 15 ≤ p_le (4 + 1 + 2 * 6) (M - 7 - 6) := by
      unfold p_le_sub; rw [ite_eq_left (by omega)]
      exact Nat.le_trans (p_le_mono_k (by omega)) (p_le_mono_m (by omega) (by omega))
    have htail : (((List.range (M + 4)).filter (fun j => decide (6 ≤ j))).map
          (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j))).sum ≤
        ((L4.filter (fun s => s != 6)).map (fun s => p_le (4 + 1 + 2 * s) (M - 7 - s))).sum := by
      let A := (List.range (M + 4)).filter (fun j => decide (6 ≤ j ∧ 3 * j ≤ M + 1))
      have hA_eq : (((List.range (M + 4)).filter (fun j => decide (6 ≤ j))).map
            (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j))).sum =
          (A.map (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j))).sum := by
        have : ∀ l : List Nat, ((l.filter (fun j => decide (6 ≤ j))).map
              (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j))).sum =
            ((l.filter (fun j => decide (6 ≤ j ∧ 3 * j ≤ M + 1))).map
              (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j))).sum := by
          intro l; induction l with
          | nil => simp
          | cons a t ih =>
            by_cases h1 : 6 ≤ a
            · by_cases h2 : 3 * a ≤ M + 1
              · simp [h1, h2, ih]
              · have h0 : p_le_sub (2 * a + 2) (M + 1) (3 * a) = 0 := by simp [p_le_sub, h2]
                simp [h1, h2, h0, ih]
            · simp [h1, ih]
        exact this (List.range (M + 4))
      rw [hA_eq]
      apply sum_le_sum_of_inj s4_odd (List.nodup_range.filter _)
      · intro j hj
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        have ⟨hge8, hm1, hm2, _, hle⟩ := s4_odd_props j hj.2.1
        simp only [L4, List.mem_filter, List.mem_range, bne_iff_ne, Bool.and_eq_true]
        omega
      · intro x _ y _ h; exact s4_odd_inj h
      · intro j hj
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        have ⟨_, _, _, hgej, hle⟩ := s4_odd_props j hj.2.1
        simp only [p_le_sub, hj.2.2, ↓reduceIte]
        exact Nat.le_trans (p_le_mono_k (by omega)) (p_le_mono_m (by omega) (by omega))
    omega
  -- Bound the small head sums (j = 0, 1, 2) by R_rem M
  have hhead :
      sumRange 3 (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j)) +
      2 * sumRange 3 (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j)) + 1 ≤ R_rem M := by
    simp only [sumRange_succ, sumRange_zero, Nat.zero_add, p_le_sub, Nat.mul_zero, Nat.mul_one,
      Nat.sub_zero, Nat.reduceMul, Nat.reduceAdd, Nat.zero_le, ↓reduceIte]
    have hM1 : 3 ≤ M + 2 := by omega
    have hM2 : 6 ≤ M + 2 := by omega
    have hM3 : 3 ≤ M + 1 := by omega
    have hM4 : 6 ≤ M + 1 := by omega
    simp only [hM1, hM2, hM3, hM4, ↓reduceIte]
    unfold R_rem
    have ha0 : p_le 1 (M + 2) ≤ p_le 2 (M + 2) := p_le_mono_k (by omega)
    have hb0 : p_le 2 (M + 1) ≤ p_le 2 (M + 2) := p_le_mono_m (by omega) (by omega)
    have ha1 : p_le 3 (M + 2 - 3) ≤ p_le 4 (M - 1) := by
      have : M + 2 - 3 = M - 1 := by omega
      rw [this]; exact p_le_mono_k (by omega)
    have hb1 : p_le 4 (M + 1 - 3) ≤ p_le 4 (M - 1) := p_le_mono_m (by omega) (by omega)
    have ha2 : p_le 5 (M + 2 - 6) ≤ p_le 6 (M - 4) := by
      have : M + 2 - 6 = M - 4 := by omega
      rw [this]; exact p_le_mono_k (by omega)
    have hb2 : p_le 6 (M + 1 - 6) ≤ p_le 6 (M - 4) := p_le_mono_m (by omega) (by omega)
    omega
  -- Expand sumRange 4 and sumRange 6 into sumRange 3 + individual terms
  have hsr4 : sumRange 4 (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j)) =
      sumRange 3 (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j)) + p_le_sub 8 (M + 1) 9 := by
    rw [sumRange_succ]
  have hsr6 : sumRange 6 (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j)) =
      sumRange 3 (fun j => p_le_sub (2 * j + 2) (M + 1) (3 * j)) +
      p_le_sub 8 (M + 1) 9 + p_le_sub 10 (M + 1) 12 + p_le_sub 12 (M + 1) 15 := by
    rw [sumRange_succ, sumRange_succ, sumRange_succ]
  omega

/-- Even case of Lemma B4 (`n = 2*M + 6`, `M ≥ 20`). -/
theorem pools_even_dom (M : Nat) (hM : M ≥ 20) :
    Pool_even 2 M + Pool_even 3 (M - 3) + Pool_even 4 (M - 7) + R_rem M ≥
    po3_sum (2 * M + 6) + 2 * po3_sum (2 * M + 7) + 1 := by
  have hpo3_ev : po3_sum (2 * M + 6) =
      sumRange (M + 3) (fun j => p_le_sub (2 * j + 2) M (3 * j)) := by
    unfold po3_sum
    have h1 : ¬ ((2 * M + 6) % 2 = 1) := by omega
    have h2 : (2 * M + 6 - 6) / 2 = M := by omega
    simp
  have hpo3_odd : po3_sum (2 * M + 7) =
      sumRange (M + 3) (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j)) := by
    unfold po3_sum
    have h1 : (2 * M + 7) % 2 = 1 := by omega
    have h2 : (2 * M + 7 - 7) / 2 = M := by omega
    simp [h1]
  rw [hpo3_ev, hpo3_odd]
  rw [sumRange_split_head (M + 3) 3 (by omega)]
  have hsplit4 := sumRange_split_head (M + 3) 4 (by omega) (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))
  have hsplit5 := sumRange_split_head (M + 3) 5 (by omega) (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))
  -- Pool 2: peel s = 3 (covers j=3 of Copy 1), rest covers j ≥ 3 of po3(2M+6)
  have hP2 : Pool_even 2 M ≥
      p_le_sub 7 (M + 2) 9 +
      (((List.range (M + 3)).filter (fun j => decide (3 ≤ j))).map
        (fun j => p_le_sub (2 * j + 2) M (3 * j))).sum := by
    unfold Pool_even
    let L2 := (List.range (M + 1)).filter (fun s => 3 ≤ s && s % 5 != 0 && s % 5 != 4)
    have hnd2 : L2.Nodup := List.nodup_range.filter _
    have h3mem : 3 ∈ L2 := by simp [L2]; omega
    rw [peel_one_from_sum 3 hnd2 h3mem]
    have h3ge : p_le_sub 7 (M + 2) 9 ≤ p_le (2 + 2 * 3) (M - 3) := by
      unfold p_le_sub; rw [ite_eq_left (by omega)]
      exact Nat.le_trans (p_le_mono_k (by omega)) (p_le_mono_m (by omega) (by omega))
    have htail : (((List.range (M + 3)).filter (fun j => decide (3 ≤ j))).map
          (fun j => p_le_sub (2 * j + 2) M (3 * j))).sum ≤
        ((L2.filter (fun s => s != 3)).map (fun s => p_le (2 + 2 * s) (M - s))).sum := by
      let A := (List.range (M + 3)).filter (fun j => decide (3 ≤ j ∧ 3 * j ≤ M))
      have hA_eq : (((List.range (M + 3)).filter (fun j => decide (3 ≤ j))).map
            (fun j => p_le_sub (2 * j + 2) M (3 * j))).sum =
          (A.map (fun j => p_le_sub (2 * j + 2) M (3 * j))).sum := by
        have : ∀ l : List Nat, ((l.filter (fun j => decide (3 ≤ j))).map
              (fun j => p_le_sub (2 * j + 2) M (3 * j))).sum =
            ((l.filter (fun j => decide (3 ≤ j ∧ 3 * j ≤ M))).map
              (fun j => p_le_sub (2 * j + 2) M (3 * j))).sum := by
          intro l; induction l with
          | nil => simp
          | cons a t ih =>
            by_cases h1 : 3 ≤ a
            · by_cases h2 : 3 * a ≤ M
              · simp [h1, h2, ih]
              · have h0 : p_le_sub (2 * a + 2) M (3 * a) = 0 := by simp [p_le_sub, h2]
                simp [h1, h2, h0, ih]
            · simp [h1, ih]
        exact this (List.range (M + 3))
      rw [hA_eq]
      apply sum_le_sum_of_inj s2_even (List.nodup_range.filter _)
      · intro j hj
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        have ⟨hge6, hm1, hm2, _, hle⟩ := s2_even_props j hj.2.1
        simp only [L2, List.mem_filter, List.mem_range, bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq]
        omega
      · intro x _ y _ h; exact s2_even_inj h
      · intro j hj
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        have ⟨_, _, _, hgej, hle⟩ := s2_even_props j hj.2.1
        simp only [p_le_sub, hj.2.2, ↓reduceIte]
        exact Nat.le_trans (p_le_mono_k (by omega)) (p_le_mono_m (by omega) (by omega))
    omega
  -- Pool 3: peel s = 4 (j=4 of Copy 2), rest covers j ≥ 4 of Copy 1
  have hP3 : Pool_even 3 (M - 3) ≥
      p_le_sub 9 (M + 2) 12 +
      (((List.range (M + 3)).filter (fun j => decide (4 ≤ j))).map
        (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum := by
    unfold Pool_even
    let L3 := (List.range (M - 3 + 1)).filter (fun s => 4 ≤ s && s % 7 != 0 && s % 7 != 6)
    have hnd3 : L3.Nodup := List.nodup_range.filter _
    have h4mem : 4 ∈ L3 := by simp [L3]; omega
    rw [peel_one_from_sum 4 hnd3 h4mem]
    have h4ge : p_le_sub 9 (M + 2) 12 ≤ p_le (3 + 2 * 4) (M - 3 - 4) := by
      unfold p_le_sub; rw [ite_eq_left (by omega)]
      exact Nat.le_trans (p_le_mono_k (by omega)) (p_le_mono_m (by omega) (by omega))
    have htail : (((List.range (M + 3)).filter (fun j => decide (4 ≤ j))).map
          (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum ≤
        ((L3.filter (fun s => s != 4)).map (fun s => p_le (3 + 2 * s) (M - 3 - s))).sum := by
      let A := (List.range (M + 3)).filter (fun j => decide (4 ≤ j ∧ 3 * j ≤ M + 2))
      have hA_eq : (((List.range (M + 3)).filter (fun j => decide (4 ≤ j))).map
            (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum =
          (A.map (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum := by
        have : ∀ l : List Nat, ((l.filter (fun j => decide (4 ≤ j))).map
              (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum =
            ((l.filter (fun j => decide (4 ≤ j ∧ 3 * j ≤ M + 2))).map
              (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum := by
          intro l; induction l with
          | nil => simp
          | cons a t ih =>
            by_cases h1 : 4 ≤ a
            · by_cases h2 : 3 * a ≤ M + 2
              · simp [h1, h2, ih]
              · have h0 : p_le_sub (2 * a + 1) (M + 2) (3 * a) = 0 := by simp [p_le_sub, h2]
                simp [h1, h2, h0, ih]
            · simp [h1, ih]
        exact this (List.range (M + 3))
      rw [hA_eq]
      apply sum_le_sum_of_inj s3_even (List.nodup_range.filter _)
      · intro j hj
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        have ⟨hge5, hm1, hm2, _, hle⟩ := s3_even_props j hj.2.1
        simp only [L3, List.mem_filter, List.mem_range, bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq]
        omega
      · intro x _ y _ h; exact s3_even_inj h
      · intro j hj
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        have ⟨_, _, _, hgej, hle⟩ := s3_even_props j hj.2.1
        simp only [p_le_sub, hj.2.2, ↓reduceIte]
        exact Nat.le_trans (p_le_mono_k (by omega)) (p_le_mono_m (by omega) (by omega))
    omega
  -- Pool 4: covers all j ≥ 5 of Copy 2
  have hP4 : Pool_even 4 (M - 7) ≥
      (((List.range (M + 3)).filter (fun j => decide (5 ≤ j))).map
        (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum := by
    unfold Pool_even
    let A := (List.range (M + 3)).filter (fun j => decide (5 ≤ j ∧ 3 * j ≤ M + 2))
    have hA_eq : (((List.range (M + 3)).filter (fun j => decide (5 ≤ j))).map
          (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum =
        (A.map (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum := by
      have : ∀ l : List Nat, ((l.filter (fun j => decide (5 ≤ j))).map
            (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum =
          ((l.filter (fun j => decide (5 ≤ j ∧ 3 * j ≤ M + 2))).map
            (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))).sum := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
          by_cases h1 : 5 ≤ a
          · by_cases h2 : 3 * a ≤ M + 2
            · simp [h1, h2, ih]
            · have h0 : p_le_sub (2 * a + 1) (M + 2) (3 * a) = 0 := by simp [p_le_sub, h2]
              simp [h1, h2, h0, ih]
          · simp [h1, ih]
      exact this (List.range (M + 3))
    rw [hA_eq]
    apply sum_le_sum_of_inj s4_even (List.nodup_range.filter _)
    · intro j hj
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
      have ⟨hge6, hm1, hm2, _, hle⟩ := s4_even_props j hj.2.1
      simp only [List.mem_filter, List.mem_range, bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · intro x _ y _ h; exact s4_even_inj h
    · intro j hj
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
      have ⟨_, _, _, hgej, hle⟩ := s4_even_props j hj.2.1
      simp only [p_le_sub, hj.2.2, ↓reduceIte]
      exact Nat.le_trans (p_le_mono_k (by omega)) (p_le_mono_m (by omega) (by omega))
  -- Head terms (j = 0, 1, 2 plus one copy of j = 3 of Y1) ≤ R_rem M
  have hhead :
      sumRange 3 (fun j => p_le_sub (2 * j + 2) M (3 * j)) +
      2 * sumRange 3 (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j)) +
      p_le_sub 7 (M + 2) 9 + 1 ≤ R_rem M := by
    simp only [sumRange_succ, sumRange_zero, Nat.zero_add, p_le_sub, Nat.mul_zero, Nat.mul_one,
      Nat.sub_zero, Nat.reduceMul, Nat.reduceAdd, Nat.zero_le, ↓reduceIte]
    have hM1 : 3 ≤ M := by omega
    have hM2 : 6 ≤ M := by omega
    have hM3 : 3 ≤ M + 2 := by omega
    have hM4 : 6 ≤ M + 2 := by omega
    have hM5 : 9 ≤ M + 2 := by omega
    simp only [hM1, hM2, hM3, hM4, hM5, ↓reduceIte]
    unfold R_rem
    have ha0 : p_le 2 M ≤ p_le 2 (M + 2) := p_le_mono_m (by omega) (by omega)
    have hb0 : p_le 1 (M + 2) ≤ p_le 2 (M + 2) := p_le_mono_k (by omega)
    have ha1 : p_le 4 (M - 3) ≤ p_le 4 (M - 1) := p_le_mono_m (by omega) (by omega)
    have hb1 : p_le 3 (M + 2 - 3) ≤ p_le 4 (M - 1) := by
      have : M + 2 - 3 = M - 1 := by omega
      rw [this]; exact p_le_mono_k (by omega)
    have ha2 : p_le 6 (M - 6) ≤ p_le 6 (M - 4) := p_le_mono_m (by omega) (by omega)
    have hb2 : p_le 5 (M + 2 - 6) ≤ p_le 6 (M - 4) := by
      have : M + 2 - 6 = M - 4 := by omega
      rw [this]; exact p_le_mono_k (by omega)
    have hb3 : p_le 7 (M + 2 - 9) = p_le 7 (M - 7) := by
      have : M + 2 - 9 = M - 7 := by omega
      rw [this]
    omega
  have hsr4 : sumRange 4 (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j)) =
      sumRange 3 (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j)) + p_le_sub 7 (M + 2) 9 := by
    rw [sumRange_succ]
  have hsr5 : sumRange 5 (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j)) =
      sumRange 3 (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j)) +
      p_le_sub 7 (M + 2) 9 + p_le_sub 9 (M + 2) 12 := by
    rw [sumRange_succ, sumRange_succ]
  omega

/-- Main sum inequality for any `n ≥ 46` satisfying `R_rem ((n - 6) / 2) < p_le 17 ((n - 6) / 2 - 18)`. -/
theorem sum_ineq_of_R_lt_p17 (n : Nat) (hn : n ≥ 46)
    (hRlt : R_rem ((n - 6) / 2) < p_le 17 ((n - 6) / 2 - 18)) :
    sumRange (n + 1) (fun r => if r ≥ 2 then A_eq_sum r n else 0) >
    2 * sumRange (n + 1) (fun r => if r ≥ 2 then Y_eq_sum r n else 0) + po3_sum n + 2 * po3_sum (n + 1) := by
  -- Split r ∈ [2, n] into r = 2, 3, 4, 5 and r ≥ 6
  have hsplitA : sumRange (n + 1) (fun r => if r ≥ 2 then A_eq_sum r n else 0) =
      A_eq_sum 2 n + A_eq_sum 3 n + A_eq_sum 4 n + A_eq_sum 5 n +
      sumRange (n + 1) (fun r => if r ≥ 6 then A_eq_sum r n else 0) := by
    have h6 : 6 ≤ n + 1 := by omega
    rw [sumRange_split_head (n + 1) 6 h6]
    have hhead : sumRange 6 (fun r => if r ≥ 2 then A_eq_sum r n else 0) =
        A_eq_sum 2 n + A_eq_sum 3 n + A_eq_sum 4 n + A_eq_sum 5 n := by
      simp [sumRange_succ, sumRange_zero]
    rw [hhead]
    congr 1
    have htail : (((List.range (n + 1)).filter (fun r => decide (6 ≤ r))).map
          (fun r => if r ≥ 2 then A_eq_sum r n else 0)).sum =
        sumRange (n + 1) (fun r => if r ≥ 6 then A_eq_sum r n else 0) := by
      unfold sumRange
      have : ∀ l : List Nat, ((l.filter (fun r => decide (6 ≤ r))).map
            (fun r => if r ≥ 2 then A_eq_sum r n else 0)).sum =
          (l.map (fun r => if r ≥ 6 then A_eq_sum r n else 0)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
          by_cases h : 6 ≤ a
          · have h2 : a ≥ 2 := by omega
            simp [h, h2, ih]
          · simp [h, ih]
      exact this (List.range (n + 1))
    exact htail
  have hsplitY : sumRange (n + 1) (fun r => if r ≥ 2 then Y_eq_sum r n else 0) =
      Y_eq_sum 2 n + Y_eq_sum 3 n + Y_eq_sum 4 n + Y_eq_sum 5 n +
      sumRange (n + 1) (fun r => if r ≥ 6 then Y_eq_sum r n else 0) := by
    have h6 : 6 ≤ n + 1 := by omega
    rw [sumRange_split_head (n + 1) 6 h6]
    have hhead : sumRange 6 (fun r => if r ≥ 2 then Y_eq_sum r n else 0) =
        Y_eq_sum 2 n + Y_eq_sum 3 n + Y_eq_sum 4 n + Y_eq_sum 5 n := by
      simp [sumRange_succ, sumRange_zero]
    rw [hhead]
    congr 1
    unfold sumRange
    have : ∀ l : List Nat, ((l.filter (fun r => decide (6 ≤ r))).map
          (fun r => if r ≥ 2 then Y_eq_sum r n else 0)).sum =
        (l.map (fun r => if r ≥ 6 then Y_eq_sum r n else 0)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        by_cases h : 6 ≤ a
        · have h2 : a ≥ 2 := by omega
          simp [h, h2, ih]
        · simp [h, ih]
    exact this (List.range (n + 1))
  rw [hsplitA, hsplitY]
  have htail6 := tail_r_ge_6_ge (n + 1) n
  have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hpar with hev | hodd
  · let M := (n - 6) / 2
    have hM : M ≥ 20 := by omega
    change R_rem M < p_le 17 (M - 18) at hRlt
    have hn_eq : n = 2 * M + 6 := by omega
    have h2 := A_eq_sum_even_ge 2 n (by omega) (by omega) hev
    have h3 := A_eq_sum_even_ge 3 n (by omega) (by omega) hev
    have h4 := A_eq_sum_even_ge 4 n (by omega) (by omega) hev
    have h5 := A_eq_sum_even_ge 5 n (by omega) (by omega) hev
    have hm2 : (n - 2 * 3) / 2 = M := by omega
    have hm3 : (n - 3 * 4) / 2 = M - 3 := by omega
    have hm4 : (n - 4 * 5) / 2 = M - 7 := by omega
    have hm5 : (n - 5 * 6) / 2 = M - 12 := by omega
    rw [hm2] at h2; rw [hm3] at h3; rw [hm4] at h4; rw [hm5] at h5
    have hdom := pools_even_dom M hM
    have hP5 := Pool5_even_ge M hM
    rw [← hn_eq] at hdom
    have hn1 : 2 * M + 7 = n + 1 := by omega
    rw [hn1] at hdom
    omega
  · let M := (n - 7) / 2
    have hM : M ≥ 20 := by omega
    have hM_eq : (n - 6) / 2 = M := by omega
    rw [hM_eq] at hRlt
    have hn_eq : n = 2 * M + 7 := by omega
    have h2 := A_eq_sum_odd_ge 2 n (by omega) (by omega) hodd
    have h3 := A_eq_sum_odd_ge 3 n (by omega) (by omega) hodd
    have h4 := A_eq_sum_odd_ge 4 n (by omega) (by omega) hodd
    have h5 := A_eq_sum_odd_ge 5 n (by omega) (by omega) hodd
    have hm2 : (n - 2 * 3 - 1) / 2 = M := by omega
    have hm3 : (n - 3 * 4 - 1) / 2 = M - 3 := by omega
    have hm4 : (n - 4 * 5 - 1) / 2 = M - 7 := by omega
    have hm5 : (n - 5 * 6 - 1) / 2 = M - 12 := by omega
    rw [hm2] at h2; rw [hm3] at h3; rw [hm4] at h4; rw [hm5] at h5
    have hdom := pools_odd_dom M hM
    have hP5 := Pool5_odd_ge M hM
    rw [← hn_eq] at hdom
    have hn1 : 2 * M + 8 = n + 1 := by omega
    rw [hn1] at hdom
    omega

/-- Main sum inequality for all `n ≥ 606`. -/
theorem sum_ineq_ge_606 (n : Nat) (hn : n ≥ 606) :
    sumRange (n + 1) (fun r => if r ≥ 2 then A_eq_sum r n else 0) >
    2 * sumRange (n + 1) (fun r => if r ≥ 2 then Y_eq_sum r n else 0) + po3_sum n + 2 * po3_sum (n + 1) := by
  apply sum_ineq_of_R_lt_p17 n (by omega)
  have h1 := R_rem_lt_p_le_8 ((n - 6) / 2) (by omega)
  have h2 : p_le 8 ((n - 6) / 2 - 18) ≤ p_le 17 ((n - 6) / 2 - 18) := p_le_mono_k (by omega)
  omega

end Conj10_3b
