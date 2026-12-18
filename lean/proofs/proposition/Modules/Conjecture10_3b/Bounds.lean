/-
Kaan Basmacı, Complete Resolution of the Remaining Section 10 Conjectures
on Parity Bias in Integer Partitions, lean_10_3b.
https://zenodo.org/records/24783514
Adapted for Lean 4.35.0 and the Lean4Human verifier. Header and comments
updated. The archive licenses the paper and documentation under CC BY 4.0
and the Lean verification code under the MIT License.
Conditional rewrites now use the Lean 4.35.0 lemma names.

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

/-!
# Lemmas B3, B4, B5 for Conjecture 10.3(b)

Pure-`Nat` proofs of:
- `A_eq_sum r n` and `Y_eq_sum r n` (the `p_le` sums from Lemma B2),
- Lemma B3: `A_eq_sum r n ≥ 2 * Y_eq_sum r n + Pool_r n` for `n ≠ r*(r+1)`, and `A_eq_sum r (r*(r+1)) = 1 = Y_eq_sum r (r*(r+1))`,
- Lemma B4: explicit tail domination of `po3_sum n + 2 * po3_sum (n + 1)` by Pools 2, 3, 4,
- Lemma B5: pure-`Nat` simplex bounds on `p_le k m` and closure for all `n ≥ 606` (`M ≥ 300`).
-/

namespace Conj10_3b

/-! ## Signed-shift helper `p_le_opt` and the exact `p_le` sums -/

/-- `p_le_sub k a b`: `p_le k (a - b)` if `b ≤ a`, else `0`. -/
def p_le_sub (k a b : Nat) : Nat :=
  if b ≤ a then p_le k (a - b) else 0

theorem p_le_sub_mono {k₁ k₂ a b₁ b₂ : Nat} (hk₁ : k₁ ≥ 1) (hk : k₁ ≤ k₂) (hb : b₂ ≤ b₁) :
    p_le_sub k₁ a b₁ ≤ p_le_sub k₂ a b₂ := by
  unfold p_le_sub
  split
  · rename_i h1
    have h2 : b₂ ≤ a := by omega
    rw [ite_eq_left h2]
    exact Nat.le_trans (p_le_mono_k hk) (p_le_mono_m (by omega) (by omega))
  · exact Nat.zero_le _

/-- `sumRange N f = ∑_{s=0}^{N-1} f s`. -/
def sumRange (N : Nat) (f : Nat → Nat) : Nat :=
  ((List.range N).map f).sum

theorem sumRange_zero (f : Nat → Nat) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (N : Nat) (f : Nat → Nat) :
    sumRange (N + 1) f = sumRange N f + f N := by
  unfold sumRange
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem sumRange_le_of_le {N : Nat} {f g : Nat → Nat} (h : ∀ s < N, f s ≤ g s) :
    sumRange N f ≤ sumRange N g := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih =>
    rw [sumRange_succ, sumRange_succ]
    have h1 := ih (fun s hs => h s (by omega))
    have h2 := h N (by omega)
    omega

theorem sumRange_add (N : Nat) (f g : Nat → Nat) :
    sumRange N (fun s => f s + g s) = sumRange N f + sumRange N g := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]; omega

theorem sumRange_ext {N : Nat} {f g : Nat → Nat} (h : ∀ s < N, f s = g s) :
    sumRange N f = sumRange N g :=
  Nat.le_antisymm
    (sumRange_le_of_le (fun s hs => Nat.le_of_eq (h s hs)))
    (sumRange_le_of_le (fun s hs => Nat.le_of_eq (h s hs).symm))

theorem sumRange_eq_of_zero_above {N₁ N₂ : Nat} {f : Nat → Nat} (hle : N₁ ≤ N₂)
    (hz : ∀ s, N₁ ≤ s → s < N₂ → f s = 0) : sumRange N₁ f = sumRange N₂ f := by
  induction N₂ with
  | zero =>
    have h0 : N₁ = 0 := by omega
    rw [h0]
  | succ N₂ ih =>
    by_cases h : N₁ = N₂ + 1
    · subst h; rfl
    · rw [sumRange_succ, hz N₂ (by omega) (by omega), Nat.add_zero]
      exact ih (by omega) (fun s hs1 hs2 => hz s hs1 (by omega))

theorem sum_le_sum_of_inj {A B : List Nat} {f g : Nat → Nat} (φ : Nat → Nat)
    (hnd : A.Nodup)
    (hmem : ∀ x ∈ A, φ x ∈ B)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, φ x = φ y → x = y)
    (hle : ∀ x ∈ A, f x ≤ g (φ x)) :
    (A.map f).sum ≤ (B.map g).sum := by
  induction A generalizing B with
  | nil => simp
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    have hfa : φ a ∈ B := hmem a (by simp)
    obtain ⟨s, u, hsu⟩ := List.append_of_mem hfa
    subst hsu
    have hmem' : ∀ x ∈ t, φ x ∈ s ++ u := by
      intro x hx
      have hxB := hmem x (by simp [hx])
      simp only [List.mem_append, List.mem_cons] at hxB ⊢
      rcases hxB with h | heq | h
      · exact Or.inl h
      · exfalso; exact ha (hinj x (by simp [hx]) a (by simp) heq ▸ hx)
      · exact Or.inr h
    have hrec := ih (B := s ++ u) ht hmem'
      (fun x hx y hy h => hinj x (by simp [hx]) y (by simp [hy]) h)
      (fun x hx => hle x (by simp [hx]))
    have hfa_le := hle a (by simp)
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hrec ⊢
    omega

/-- Exact `p_le` sum for `A_{=r}(n)` (Lemma B2). -/
def A_eq_sum (r n : Nat) : Nat :=
  if n < r * (r + 1) then 0
  else if n % 2 = 0 then
    let Mr := (n - r * (r + 1)) / 2
    sumRange (Mr + 1) (fun s => p_le (r + 2 * s) (Mr - s))
  else
    let Mr := (n - r * (r + 1) - 1) / 2
    sumRange (Mr + 1) (fun s => p_le (r + 1 + 2 * s) (Mr - s))

/-- Exact `p_le` sum for `Y_{=r}(n)` (Lemma B2). -/
def Y_eq_sum (r n : Nat) : Nat :=
  if n < r * (r + 1) then 0
  else if n % 2 = 0 then
    let Mr := (n - r * (r + 1)) / 2
    sumRange (Mr + 1) (fun s => p_le_sub (r + 2 * s) Mr ((2 * r + 1) * s))
  else
    let Mr := (n - r * (r + 1) - 1) / 2
    sumRange (Mr + 1) (fun s => p_le_sub (r + 1 + 2 * s) Mr (r + (2 * r + 1) * s))

/-- Exact `p_le` sum for `p_{o,≥3}(n)` when `n ≥ 6` (Lemma B2). -/
def po3_sum (n : Nat) : Nat :=
  if n % 2 = 1 then
    let M := (n - 7) / 2
    sumRange (M + 3) (fun j => p_le_sub (2 * j + 1) (M + 2) (3 * j))
  else
    let M := (n - 6) / 2
    sumRange (M + 3) (fun j => p_le_sub (2 * j + 2) M (3 * j))

/-! ## Lemma B3: Universal lower bound on `A_eq_sum r n` vs `2 * Y_eq_sum r n` -/

def Pool_odd (r Mr : Nat) : Nat :=
  ((List.range (Mr + 1)).filter (fun s => s % (2 * r + 1) != r && s % (2 * r + 1) != r - 1)).map
    (fun s => p_le (r + 1 + 2 * s) (Mr - s)) |>.sum

def Pool_even (r Mr : Nat) : Nat :=
  ((List.range (Mr + 1)).filter (fun s => r + 1 ≤ s && s % (2 * r + 1) != 0 && s % (2 * r + 1) != 2 * r)).map
    (fun s => p_le (r + 2 * s) (Mr - s)) |>.sum

theorem pronic_even (r : Nat) : (r * (r + 1)) % 2 = 0 := by
  have h : r % 2 = 0 ∨ r % 2 = 1 := by omega
  rcases h with h | h
  · rw [Nat.mul_mod, h]; simp
  · rw [Nat.mul_mod, h, Nat.add_mod, h]

theorem A_eq_sum_pronic (r : Nat) (_hr : r ≥ 1) :
    A_eq_sum r (r * (r + 1)) = 1 ∧ Y_eq_sum r (r * (r + 1)) = 1 := by
  have hev : (r * (r + 1)) % 2 = 0 := pronic_even r
  unfold A_eq_sum Y_eq_sum
  simp [hev, sumRange, p_le_zero_m, p_le_sub]

theorem A_eq_sum_odd_ge (r n : Nat) (hr : r ≥ 1) (hgt : n > r * (r + 1)) (hodd : n % 2 = 1) :
    A_eq_sum r n ≥ 2 * Y_eq_sum r n + Pool_odd r ((n - r * (r + 1) - 1) / 2) := by
  unfold A_eq_sum Y_eq_sum
  have hnotlt : ¬ (n < r * (r + 1)) := by omega
  have hne0 : ¬ (n % 2 = 0) := by omega
  simp only [hnotlt, hne0, ↓reduceIte]
  let Mr := (n - r * (r + 1) - 1) / 2
  change sumRange (Mr + 1) (fun s => p_le (r + 1 + 2 * s) (Mr - s)) ≥
    2 * sumRange (Mr + 1) (fun s => p_le_sub (r + 1 + 2 * s) Mr (r + (2 * r + 1) * s)) + Pool_odd r Mr
  let f : Nat → Nat := fun s => p_le (r + 1 + 2 * s) (Mr - s)
  let p1 : Nat → Bool := fun s => s % (2 * r + 1) == r
  let p2 : Nat → Bool := fun s => s % (2 * r + 1) == r - 1
  let p3 : Nat → Bool := fun s => s % (2 * r + 1) != r && s % (2 * r + 1) != r - 1
  -- Partition `List.range (Mr + 1)` into three disjoint filters p1, p2, p3
  have hpart : ∀ l : List Nat,
      (l.map f).sum = ((l.filter p1).map f).sum + ((l.filter p2).map f).sum + ((l.filter p3).map f).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      have h12 : ¬ (p1 a = true ∧ p2 a = true) := by
        simp only [p1, p2, beq_iff_eq]; omega
      cases hp1 : p1 a <;> cases hp2 : p2 a
      · have hp3 : p3 a = true := by simp [p3, p1, p2] at hp1 hp2 ⊢; exact ⟨hp1, hp2⟩
        simp [hp1, hp2, hp3, ih]; omega
      · have hp3 : p3 a = false := by simp [p3, p2] at hp2 ⊢; intro _; exact hp2
        simp [hp1, hp2, hp3, ih]; omega
      · have hp3 : p3 a = false := by simp [p3, p1] at hp1 ⊢; omega
        simp [hp1, hp2, hp3, ih]; omega
      · exact absurd ⟨hp1, hp2⟩ h12
  change ((List.range (Mr + 1)).map f).sum ≥ _
  rw [hpart (List.range (Mr + 1))]
  -- Bound Y_eq_sum by filter p1 (via s ↦ (2r+1)*s + r) and by filter p2 (via s ↦ (2r+1)*s + r - 1)
  let g : Nat → Nat := fun s => p_le_sub (r + 1 + 2 * s) Mr (r + (2 * r + 1) * s)
  let act := (List.range (Mr + 1)).filter (fun s => r + (2 * r + 1) * s ≤ Mr)
  have hY_eq : sumRange (Mr + 1) g = (act.map g).sum := by
    unfold sumRange act
    have : ∀ l : List Nat, (l.map g).sum = ((l.filter (fun s => decide (r + (2 * r + 1) * s ≤ Mr))).map g).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        by_cases h : r + (2 * r + 1) * a ≤ Mr
        · simp [h, ih]
        · have hga : g a = 0 := by simp [g, p_le_sub, h]
          simp [h, hga, ih]
    exact this (List.range (Mr + 1))
  have hnd_act : act.Nodup := List.nodup_range.filter _
  have hle1 : (act.map g).sum ≤ (((List.range (Mr + 1)).filter p1).map f).sum := by
    apply sum_le_sum_of_inj (fun s => (2 * r + 1) * s + r) hnd_act
    · intro s hs
      simp only [act, List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
      simp only [List.mem_filter, List.mem_range, p1, beq_iff_eq]
      refine ⟨by omega, ?_⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · intro x _ y _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * r + 1) (by omega)
    · intro s hs
      simp only [act, List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
      simp only [g, f, p_le_sub, hs.2, ↓reduceIte]
      have hs_le : s ≤ (2 * r + 1) * s := Nat.le_mul_of_pos_left s (by omega)
      have h1 : p_le (r + 1 + 2 * s) (Mr - (r + (2 * r + 1) * s)) ≤
                p_le (r + 1 + 2 * ((2 * r + 1) * s + r)) (Mr - (r + (2 * r + 1) * s)) :=
        p_le_mono_k (by omega)
      have h2 : Mr - (r + (2 * r + 1) * s) = Mr - ((2 * r + 1) * s + r) := by omega
      rw [← h2]; exact h1
  have hle2 : (act.map g).sum ≤ (((List.range (Mr + 1)).filter p2).map f).sum := by
    apply sum_le_sum_of_inj (fun s => (2 * r + 1) * s + (r - 1)) hnd_act
    · intro s hs
      simp only [act, List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
      simp only [List.mem_filter, List.mem_range, p2, beq_iff_eq]
      refine ⟨by omega, ?_⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · intro x _ y _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * r + 1) (by omega)
    · intro s hs
      simp only [act, List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
      simp only [g, f, p_le_sub, hs.2, ↓reduceIte]
      have hs_le : s ≤ (2 * r + 1) * s := Nat.le_mul_of_pos_left s (by omega)
      exact Nat.le_trans (p_le_mono_k (by omega)) (p_le_mono_m (by omega) (by omega))
  rw [hY_eq]
  change _ ≥ 2 * (act.map g).sum + (((List.range (Mr + 1)).filter p3).map f).sum
  omega

theorem A_eq_sum_even_ge (r n : Nat) (hr : r ≥ 1) (hgt : n > r * (r + 1)) (hev : n % 2 = 0) :
    A_eq_sum r n ≥ 2 * Y_eq_sum r n + Pool_even r ((n - r * (r + 1)) / 2) := by
  unfold A_eq_sum Y_eq_sum
  have hnotlt : ¬ (n < r * (r + 1)) := by omega
  simp only [hnotlt, hev, ↓reduceIte]
  let Mr := (n - r * (r + 1)) / 2
  have hMr_pos : Mr ≥ 1 := by
    have hpr_ev : (r * (r + 1)) % 2 = 0 := pronic_even r
    omega
  change sumRange (Mr + 1) (fun s => p_le (r + 2 * s) (Mr - s)) ≥
    2 * sumRange (Mr + 1) (fun s => p_le_sub (r + 2 * s) Mr ((2 * r + 1) * s)) + Pool_even r Mr
  let f : Nat → Nat := fun s => p_le (r + 2 * s) (Mr - s)
  let q0 : Nat → Bool := fun s => s == 0
  let qR : Nat → Bool := fun s => decide (1 ≤ s ∧ s ≤ r)
  let q1 : Nat → Bool := fun s => decide (s ≥ 2 * r ∧ s % (2 * r + 1) = 0)
  let q2 : Nat → Bool := fun s => decide (s ≥ 2 * r ∧ s % (2 * r + 1) = 2 * r)
  let qP : Nat → Bool := fun s => decide (r + 1 ≤ s) && s % (2 * r + 1) != 0 && s % (2 * r + 1) != 2 * r
  have hpart : ∀ l : List Nat,
      (l.map f).sum ≥ ((l.filter q0).map f).sum + ((l.filter qR).map f).sum +
        ((l.filter q1).map f).sum + ((l.filter q2).map f).sum + ((l.filter qP).map f).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      -- At most one of q0, qR, q1, q2, qP holds for any `a`
      by_cases h0 : a = 0
      · subst h0
        have h0' : q0 0 = true := by simp [q0]
        have hR' : qR 0 = false := by simp [qR]
        have h1' : q1 0 = false := by simp [q1]; omega
        have h2' : q2 0 = false := by simp [q2]; omega
        have hP' : qP 0 = false := by simp [qP]
        simp [h0', hR', h1', h2', hP']; omega
      · by_cases hR : 1 ≤ a ∧ a ≤ r
        · have h1 : q1 a = false := by simp [q1]; omega
          have h2 : q2 a = false := by simp [q2]; omega
          have hP : qP a = false := by simp [qP]; omega
          have h0' : q0 a = false := by simp [q0]; omega
          have hR' : qR a = true := by simp [qR]; omega
          simp [h0', hR', h1, h2, hP]; omega
        · have h0' : q0 a = false := by simp [q0]; omega
          have hR' : qR a = false := by simp [qR]; omega
          by_cases h1 : a ≥ 2 * r ∧ a % (2 * r + 1) = 0
          · have h1' : q1 a = true := by simp [q1, h1]
            have h2' : q2 a = false := by simp [q2]; omega
            have hP' : qP a = false := by simp [qP, h1.2]
            simp [h0', hR', h1', h2', hP']; omega
          · have h1' : q1 a = false := by simp [q1]; omega
            by_cases h2 : a ≥ 2 * r ∧ a % (2 * r + 1) = 2 * r
            · have h2' : q2 a = true := by simp [q2, h2]
              have hP' : qP a = false := by simp [qP, h2.2]
              simp [h0', hR', h1', h2', hP']; omega
            · have h2' : q2 a = false := by simp [q2]; omega
              cases hP' : qP a <;> simp [h0', hR', h1', h2', hP'] <;> omega
  -- Split Y_eq_sum into s = 0 (value p_le r Mr) and s ≥ 1
  let g : Nat → Nat := fun s => p_le_sub (r + 2 * s) Mr ((2 * r + 1) * s)
  have hY_split : sumRange (Mr + 1) g = p_le r Mr +
      (((List.range (Mr + 1)).filter (fun s => decide (1 ≤ s ∧ (2 * r + 1) * s ≤ Mr))).map g).sum := by
    unfold sumRange
    have h0_eq : g 0 = p_le r Mr := by simp [g, p_le_sub]
    have hrange : List.range (Mr + 1) = 0 :: (List.range Mr).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrange, List.map_cons, List.sum_cons, h0_eq]
    congr 1
    have hfilt0 : decide (1 ≤ 0 ∧ (2 * r + 1) * 0 ≤ Mr) = false := by simp
    rw [List.filter_cons, hfilt0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have : ∀ l : List Nat, (∀ x ∈ l, 1 ≤ x) →
        (l.map g).sum = ((l.filter (fun s => decide (1 ≤ s ∧ (2 * r + 1) * s ≤ Mr))).map g).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha : 1 ≤ a := hl a (by simp)
        have iht := ih (fun x hx => hl x (by simp [hx]))
        by_cases h : (2 * r + 1) * a ≤ Mr
        · simp [ha, h, iht]
        · have hga : g a = 0 := by simp [g, p_le_sub, h]
          simp [ha, h, hga, iht]
    exact this ((List.range Mr).map (· + 1)) (by intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; omega)
  -- Bound first copy of p_le r Mr by q0
  have hq0 : p_le r Mr ≤ (((List.range (Mr + 1)).filter q0).map f).sum := by
    have hmem : 0 ∈ (List.range (Mr + 1)).filter q0 := by simp [q0]
    obtain ⟨s, u, hsu⟩ := List.append_of_mem hmem
    rw [hsu, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    simp [f]; omega
  -- Bound second copy of p_le r Mr by qR using p_le_largest_sum
  have hqR : p_le r Mr ≤ (((List.range (Mr + 1)).filter qR).map f).sum := by
    rw [p_le_largest_sum r Mr hMr_pos]
    apply sum_le_sum_of_inj (fun i => i + 1) List.nodup_range
    · intro i hi
      simp only [List.mem_range] at hi
      simp only [List.mem_filter, List.mem_range, qR, decide_eq_true_eq]
      omega
    · intro x _ y _ h; omega
    · intro i hi
      simp only [List.mem_range] at hi
      simp only [f]
      exact p_le_mono_k (by omega)
  -- Bound tail of Y_eq_sum by q1 and q2
  let act := (List.range (Mr + 1)).filter (fun s => decide (1 ≤ s ∧ (2 * r + 1) * s ≤ Mr))
  have hnd_act : act.Nodup := List.nodup_range.filter _
  have hq1 : (act.map g).sum ≤ (((List.range (Mr + 1)).filter q1).map f).sum := by
    apply sum_le_sum_of_inj (fun s => (2 * r + 1) * s) hnd_act
    · intro s hs
      simp only [act, List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
      simp only [List.mem_filter, List.mem_range, q1, decide_eq_true_eq]
      have hge : 2 * r ≤ (2 * r + 1) * s := by
        have := Nat.le_mul_of_pos_right (2 * r + 1) (by omega : 0 < s); omega
      refine ⟨by omega, hge, Nat.mul_mod_right _ _⟩
    · intro x _ y _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * r + 1) h
    · intro s hs
      simp only [act, List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
      simp only [g, f, p_le_sub, hs.2.2, ↓reduceIte]
      have hs_le : s ≤ (2 * r + 1) * s := Nat.le_mul_of_pos_left s (by omega)
      exact p_le_mono_k (by omega)
  have hq2 : (act.map g).sum ≤ (((List.range (Mr + 1)).filter q2).map f).sum := by
    apply sum_le_sum_of_inj (fun s => (2 * r + 1) * s - 1) hnd_act
    · intro s hs
      simp only [act, List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
      simp only [List.mem_filter, List.mem_range, q2, decide_eq_true_eq]
      have hge1 : 1 ≤ s := hs.2.1
      have hge2r : 2 * r + 1 ≤ (2 * r + 1) * s := Nat.le_mul_of_pos_right (2 * r + 1) (by omega)
      have hrew : (2 * r + 1) * s - 1 = (2 * r + 1) * (s - 1) + 2 * r := by
        cases s with
        | zero => omega
        | succ s' => simp [Nat.mul_succ]
      refine ⟨by omega, by omega, ?_⟩
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · intro x hx y hy h
      simp only [act, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx hy
      have hx1 : 1 ≤ (2 * r + 1) * x := Nat.mul_pos (by omega) (by omega)
      have hy1 : 1 ≤ (2 * r + 1) * y := Nat.mul_pos (by omega) (by omega)
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * r + 1) (by omega)
    · intro s hs
      simp only [act, List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
      simp only [g, f, p_le_sub, hs.2.2, ↓reduceIte]
      have hs_le : s ≤ (2 * r + 1) * s - 1 := by
        have h1 : 3 * s ≤ (2 * r + 1) * s := Nat.mul_le_mul_right s (by omega)
        have : 1 ≤ s := hs.2.1
        omega
      exact Nat.le_trans (p_le_mono_k (by omega)) (p_le_mono_m (by omega) (by omega))
  have hmain := hpart (List.range (Mr + 1))
  change ((List.range (Mr + 1)).map f).sum ≥ _
  rw [hY_split]
  change _ ≥ 2 * (p_le r Mr + (act.map g).sum) + (((List.range (Mr + 1)).filter qP).map f).sum
  omega

/-! ## Lemma B5: Pure-`Nat` simplex bounds on `p_le k m` -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : fact n ≥ 1 := by
  induction n with
  | zero => simp [fact]
  | succ n ih => simp [fact]; exact Nat.mul_pos (Nat.succ_pos n) ih

/-- Helper: `d * (x - y) * y ^ (d - 1) ≤ x ^ d - y ^ d ≤ d * (x - y) * x ^ (d - 1)` for `y ≤ x, d ≥ 1`. -/
theorem pow_sub_bounds (x y d : Nat) (hxy : y ≤ x) (hd : d ≥ 1) :
    d * (x - y) * y ^ (d - 1) + y ^ d ≤ x ^ d ∧
    x ^ d ≤ y ^ d + d * (x - y) * x ^ (d - 1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      simp; omega
    | succ d' =>
      have ⟨hlo, hhi⟩ := ih (by omega)
      simp only [Nat.succ_sub_one] at hlo hhi ⊢
      have hpow_le : y ^ (d' + 1) ≤ x ^ (d' + 1) := Nat.pow_le_pow_left hxy _
      constructor
      · -- (d'+2)*(x-y)*y^(d'+1) + y^(d'+2) ≤ x^(d'+2)
        have h1 : x ^ (d' + 2) = x * x ^ (d' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have h2 : y ^ (d' + 2) = y * y ^ (d' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h1, h2]
        have hmul := Nat.mul_le_mul_left x hlo
        have hxy' : x = (x - y) + y := (Nat.sub_add_cancel hxy).symm
        have hstep1 : x * ((d' + 1) * (x - y) * y ^ d' + y ^ (d' + 1)) ≥
            y * ((d' + 1) * (x - y) * y ^ d') + x * y ^ (d' + 1) := by
          rw [Nat.mul_add]
          have := Nat.mul_le_mul_right ((d' + 1) * (x - y) * y ^ d') hxy
          omega
        have hstep2 : y * ((d' + 1) * (x - y) * y ^ d') = (d' + 1) * (x - y) * y ^ (d' + 1) := by
          rw [Nat.pow_succ]; ac_rfl
        have hstep3 : x * y ^ (d' + 1) = (x - y) * y ^ (d' + 1) + y * y ^ (d' + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hxy]
        have hstep4 : (d' + 2) * (x - y) * y ^ (d' + 1) =
            (d' + 1) * (x - y) * y ^ (d' + 1) + (x - y) * y ^ (d' + 1) := by
          have : d' + 2 = (d' + 1) + 1 := rfl
          rw [this, Nat.add_mul, Nat.one_mul, Nat.add_mul]
        have hstep5 : d' + 1 + 1 = d' + 2 := rfl
        rw [hstep5]
        omega
      · -- x^(d'+2) ≤ y^(d'+2) + (d'+2)*(x-y)*x^(d'+1)
        have h1 : x ^ (d' + 2) = x * x ^ (d' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have h2 : y ^ (d' + 2) = y * y ^ (d' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h1, h2]
        have hmul := Nat.mul_le_mul_left y hhi
        have hstep1 : x * x ^ (d' + 1) = (x - y) * x ^ (d' + 1) + y * x ^ (d' + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hxy]
        have hstep3 : y * (y ^ (d' + 1) + (d' + 1) * (x - y) * x ^ d') =
            y * y ^ (d' + 1) + y * ((d' + 1) * (x - y) * x ^ d') := Nat.mul_add _ _ _
        have hstep4 : y * ((d' + 1) * (x - y) * x ^ d') ≤ (d' + 1) * (x - y) * x ^ (d' + 1) := by
          have : x * ((d' + 1) * (x - y) * x ^ d') = (d' + 1) * (x - y) * x ^ (d' + 1) := by
            rw [Nat.pow_succ]; ac_rfl
          rw [← this]
          exact Nat.mul_le_mul_right _ hxy
        have hstep5 : (d' + 2) * (x - y) * x ^ (d' + 1) =
            (d' + 1) * (x - y) * x ^ (d' + 1) + (x - y) * x ^ (d' + 1) := by
          have : d' + 2 = (d' + 1) + 1 := rfl
          rw [this, Nat.add_mul, Nat.one_mul, Nat.add_mul]
        have hstep6 : d' + 1 + 1 = d' + 2 := rfl
        rw [hstep6]
        omega

/-- Iterated recurrence: `p_le (k+1) m = ∑_{j=0}^{m/(k+1)} p_le k (m - j*(k+1))`. -/
theorem p_le_iter_sum (k m : Nat) :
    p_le (k + 1) m = sumRange (m / (k + 1) + 1) (fun j => p_le k (m - j * (k + 1))) := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    rw [p_le_recurrence]
    by_cases h : m ≥ k + 1
    · rw [ite_eq_left h]
      rw [ih (m - (k + 1)) (by omega)]
      have hdiv : m / (k + 1) = (m - (k + 1)) / (k + 1) + 1 := by
        have := Nat.div_eq_sub_div (Nat.succ_pos k) h
        omega
      rw [hdiv]
      symm
      unfold sumRange
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [Nat.zero_mul, Nat.sub_zero]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, Nat.succ_mul]
      congr 1; omega
    · rw [ite_eq_right h]
      have hdiv : m / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv]
      simp [sumRange]

/-- Lemma B5 (Lower bound): `m ^ (k - 1) ≤ fact k * fact (k - 1) * p_le k m` for `k ≥ 1`. -/
theorem p_le_simplex_lower (k : Nat) (hk : k ≥ 1) :
    ∀ m : Nat, m ^ (k - 1) ≤ fact k * fact (k - 1) * p_le k m := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro m; simp [fact, p_le_one]
    | succ k' =>
      intro m
      have hih := ih (by omega)
      rw [p_le_iter_sum (k' + 1) m]
      let K := k' + 2
      change m ^ (K - 1) ≤ fact K * fact (K - 1) * sumRange (m / K + 1) (fun j => p_le (K - 1) (m - j * K))
      have hfact : fact K * fact (K - 1) = K * (K - 1) * (fact (K - 1) * fact (K - 2)) := by
        have h1 : K - 1 = k' + 1 := rfl
        have h2 : K - 2 = k' := rfl
        rw [h1, h2]
        simp only [K, fact]; ac_rfl
      -- Distribute multiplication into sumRange
      have hmul_sum : ∀ N (f : Nat → Nat) (c : Nat), c * sumRange N f = sumRange N (fun j => c * f j) := by
        intro N f c
        induction N with
        | zero => simp [sumRange]
        | succ N ihN => rw [sumRange_succ, sumRange_succ, Nat.mul_add, ihN]
      rw [hmul_sum]
      have hstep : sumRange (m / K + 1) (fun j => K * (K - 1) * (m - j * K) ^ (K - 2)) ≤
          sumRange (m / K + 1) (fun j => fact K * fact (K - 1) * p_le (K - 1) (m - j * K)) := by
        apply sumRange_le_of_le
        intro j _
        rw [hfact, Nat.mul_assoc (K * (K - 1))]
        exact Nat.mul_le_mul_left (K * (K - 1)) (hih (m - j * K))
      refine Nat.le_trans ?_ hstep
      -- Telescope: m^(K-1) ≤ sumRange (m/K + 1) (fun j => K*(K-1)*(m - j*K)^(K-2))
      have htele : ∀ n : Nat, n ^ (K - 1) ≤ sumRange (n / K + 1) (fun j => K * (K - 1) * (n - j * K) ^ (K - 2)) := by
        intro n
        induction n using Nat.strongRecOn with
        | _ n ihn =>
          by_cases h : n ≥ K
          · have hdiv : n / K = (n - K) / K + 1 := by
              have := Nat.div_eq_sub_div (by omega : 0 < K) h; omega
            rw [hdiv]
            have hpeel : sumRange ((n - K) / K + 1 + 1) (fun j => K * (K - 1) * (n - j * K) ^ (K - 2)) =
                K * (K - 1) * n ^ (K - 2) +
                sumRange ((n - K) / K + 1) (fun j => K * (K - 1) * ((n - K) - j * K) ^ (K - 2)) := by
              unfold sumRange
              rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
              simp only [Nat.zero_mul, Nat.sub_zero]
              congr 1
              apply congrArg List.sum
              apply List.map_congr_left
              intro j _
              simp only [Function.comp_apply, Nat.succ_mul]
              congr 2; omega
            rw [hpeel]
            have hrec := ihn (n - K) (by omega)
            have hbd := (pow_sub_bounds n (n - K) (K - 1) (by omega) (by omega)).2
            have hdiff : n - (n - K) = K := by omega
            rw [hdiff] at hbd
            have hcomm : (K - 1) * K * n ^ (K - 2) = K * (K - 1) * n ^ (K - 2) := by ac_rfl
            have hsub2 : K - 1 - 1 = K - 2 := by omega
            rw [hsub2, hcomm] at hbd
            omega
          · have hdiv : n / K = 0 := Nat.div_eq_of_lt (by omega)
            rw [hdiv, Nat.zero_add]
            have hsr : sumRange 1 (fun j => K * (K - 1) * (n - j * K) ^ (K - 2)) =
                K * (K - 1) * n ^ (K - 2) := by
              simp [sumRange]
            rw [hsr]
            have hpow : n ^ (K - 1) = n * n ^ (K - 2) := by
              have : K - 1 = (K - 2) + 1 := by omega
              rw [this, Nat.pow_succ, Nat.mul_comm]
            rw [hpow]
            have hlt : n ≤ K * (K - 1) := by
              have : K ≤ K * (K - 1) := Nat.le_mul_of_pos_right K (by omega)
              omega
            exact Nat.mul_le_mul_right _ hlt
      exact htele m

/-- Lemma B5 (Upper bound): `fact k * fact (k - 1) * p_le k m ≤ (m + k*(k+1)/2) ^ (k - 1)` for `k ≥ 1`. -/
theorem p_le_simplex_upper (k : Nat) (hk : k ≥ 1) :
    ∀ m : Nat, fact k * fact (k - 1) * p_le k m ≤ (m + k * (k + 1) / 2) ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro m; simp [fact, p_le_one]
    | succ k' =>
      intro m
      have hih := ih (by omega)
      rw [p_le_iter_sum (k' + 1) m]
      let K := k' + 2
      let S_prev := (K - 1) * K / 2
      let S_cur := K * (K + 1) / 2
      change fact K * fact (K - 1) * sumRange (m / K + 1) (fun j => p_le (K - 1) (m - j * K)) ≤ (m + S_cur) ^ (K - 1)
      have hfact : fact K * fact (K - 1) = K * (K - 1) * (fact (K - 1) * fact (K - 2)) := by
        have h1 : K - 1 = k' + 1 := rfl
        have h2 : K - 2 = k' := rfl
        rw [h1, h2]
        simp only [K, fact]; ac_rfl
      have hmul_sum : ∀ N (f : Nat → Nat) (c : Nat), c * sumRange N f = sumRange N (fun j => c * f j) := by
        intro N f c
        induction N with
        | zero => simp [sumRange]
        | succ N ihN => rw [sumRange_succ, sumRange_succ, Nat.mul_add, ihN]
      rw [hmul_sum]
      have hS_step : S_cur = S_prev + K := by
        have h1 : K * (K + 1) = (K - 1) * K + 2 * K := by
          have : K + 1 = (K - 1) + 2 := by omega
          rw [this, Nat.mul_add, Nat.mul_comm K (K - 1), Nat.mul_comm K 2]
        have h2 : ((K - 1) * K + 2 * K) / 2 = (K - 1) * K / 2 + K := by
          rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
        simp only [S_cur, S_prev, h1, h2]
      have hstep : sumRange (m / K + 1) (fun j => fact K * fact (K - 1) * p_le (K - 1) (m - j * K)) ≤
          sumRange (m / K + 1) (fun j => K * (K - 1) * (m - j * K + S_prev) ^ (K - 2)) := by
        apply sumRange_le_of_le
        intro j _
        rw [hfact, Nat.mul_assoc]
        have h1 := hih (m - j * K)
        have hK1 : (k' + 1) * (k' + 1 + 1) / 2 = S_prev := rfl
        rw [hK1] at h1
        exact Nat.mul_le_mul_left (K * (K - 1)) h1
      refine Nat.le_trans hstep ?_
      -- Telescope: sumRange (n/K + 1) (fun j => K*(K-1)*(n - j*K + S_prev)^(K-2)) ≤ (n + S_cur)^(K-1)
      have htele : ∀ n : Nat,
          sumRange (n / K + 1) (fun j => K * (K - 1) * (n - j * K + S_prev) ^ (K - 2)) ≤
          (n + S_cur) ^ (K - 1) := by
        intro n
        induction n using Nat.strongRecOn with
        | _ n ihn =>
          by_cases h : n ≥ K
          · have hdiv : n / K = (n - K) / K + 1 := by
              have := Nat.div_eq_sub_div (by omega : 0 < K) h; omega
            rw [hdiv]
            have hpeel : sumRange ((n - K) / K + 1 + 1) (fun j => K * (K - 1) * (n - j * K + S_prev) ^ (K - 2)) =
                K * (K - 1) * (n + S_prev) ^ (K - 2) +
                sumRange ((n - K) / K + 1) (fun j => K * (K - 1) * ((n - K) - j * K + S_prev) ^ (K - 2)) := by
              unfold sumRange
              rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
              simp only [Nat.zero_mul, Nat.sub_zero]
              congr 1
              apply congrArg List.sum
              apply List.map_congr_left
              intro j _
              simp only [Function.comp_apply, Nat.succ_mul]
              congr 3; omega
            rw [hpeel]
            have hrec := ihn (n - K) (by omega)
            have hbd := (pow_sub_bounds (n + S_cur) (n + S_prev) (K - 1) (by omega) (by omega)).1
            have hdiff : (n + S_cur) - (n + S_prev) = K := by omega
            rw [hdiff] at hbd
            have hcomm : (K - 1) * K * (n + S_prev) ^ (K - 2) = K * (K - 1) * (n + S_prev) ^ (K - 2) := by ac_rfl
            have hsub2 : K - 1 - 1 = K - 2 := by omega
            have hshift : (n - K) + S_cur = n + S_prev := by omega
            rw [hsub2, hcomm] at hbd
            rw [hshift] at hrec
            omega
          · have hdiv : n / K = 0 := Nat.div_eq_of_lt (by omega)
            rw [hdiv, Nat.zero_add]
            have hsr : sumRange 1 (fun j => K * (K - 1) * (n - j * K + S_prev) ^ (K - 2)) =
                K * (K - 1) * (n + S_prev) ^ (K - 2) := by
              simp [sumRange]
            rw [hsr]
            have hbd := (pow_sub_bounds (n + S_cur) (n + S_prev) (K - 1) (by omega) (by omega)).1
            have hdiff : (n + S_cur) - (n + S_prev) = K := by omega
            rw [hdiff] at hbd
            have hcomm : (K - 1) * K * (n + S_prev) ^ (K - 2) = K * (K - 1) * (n + S_prev) ^ (K - 2) := by ac_rfl
            have hsub2 : K - 1 - 1 = K - 2 := by omega
            rw [hsub2, hcomm] at hbd
            omega
      exact htele m

/-! ## Pure-`Nat` closure for `M ≥ 300` (`n ≥ 606`) -/

def R_rem (M : Nat) : Nat :=
  3 * p_le 2 (M + 2) + 3 * p_le 4 (M - 1) + 3 * p_le 6 (M - 4) + p_le 7 (M - 7) + 1

theorem R_rem_lt_p_le_8 (M : Nat) (hM : M ≥ 300) :
    R_rem M < p_le 8 (M - 18) := by
  have h2 := p_le_simplex_upper 2 (by omega) (M + 2)
  have h4 := p_le_simplex_upper 4 (by omega) (M - 1)
  have h6 := p_le_simplex_upper 6 (by omega) (M - 4)
  have h7 := p_le_simplex_upper 7 (by omega) (M - 7)
  have h8 := p_le_simplex_lower 8 (by omega) (M - 18)
  -- Evaluate factorials and triangular numbers
  have hf2 : fact 2 * fact 1 = 2 := rfl
  have hf4 : fact 4 * fact 3 = 144 := rfl
  have hf6 : fact 6 * fact 5 = 86400 := rfl
  have hf7 : fact 7 * fact 6 = 3628800 := rfl
  have hf8 : fact 8 * fact 7 = 203212800 := rfl
  rw [hf2] at h2; rw [hf4] at h4; rw [hf6] at h6; rw [hf7] at h7; rw [hf8] at h8
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.pow_one] at h2 h4 h6 h7 h8
  let X := M + 21
  have hX : X ≥ 321 := by omega
  have ha2 : M + 2 + 3 ≤ X := by omega
  have ha4 : M - 1 + 10 ≤ X := by omega
  have ha6 : M - 4 + 21 ≤ X := by omega
  have ha7 : M - 7 + 28 = X := by omega
  rw [ha7] at h7
  -- Bound 3628800 * R_rem M < 2 * X ^ 6
  have ht2 : 3628800 * (3 * p_le 2 (M + 2)) ≤ 5443200 * X := by
    have : 3628800 * (3 * p_le 2 (M + 2)) = 5443200 * (2 * p_le 2 (M + 2)) := by omega
    rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_trans h2 ha2)
  have ht4 : 3628800 * (3 * p_le 4 (M - 1)) ≤ 75600 * X ^ 3 := by
    have : 3628800 * (3 * p_le 4 (M - 1)) = 75600 * (144 * p_le 4 (M - 1)) := by omega
    rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_trans h4 (Nat.pow_le_pow_left ha4 3))
  have ht6 : 3628800 * (3 * p_le 6 (M - 4)) ≤ 126 * X ^ 5 := by
    have : 3628800 * (3 * p_le 6 (M - 4)) = 126 * (86400 * p_le 6 (M - 4)) := by omega
    rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_trans h6 (Nat.pow_le_pow_left ha6 5))
  have h1_lt : 3628800 < X ^ 5 := by
    have : 321 ^ 5 ≤ X ^ 5 := Nat.pow_le_pow_left hX 5
    omega
  have h2_lt : 5443200 * X < X ^ 5 := by
    have hpow : X ^ 5 = X ^ 4 * X := by rw [Nat.pow_succ]
    rw [hpow]
    have : 5443200 < 321 ^ 4 := by decide
    have : 321 ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left hX 4
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h4_lt : 75600 * X ^ 3 < X ^ 5 := by
    have hpow : X ^ 5 = X ^ 2 * X ^ 3 := by rw [← Nat.pow_add]
    rw [hpow]
    have : 75600 < 321 ^ 2 := by decide
    have : 321 ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hX 2
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  have h129_lt : 129 * X ^ 5 < X ^ 6 := by
    have hpow : X ^ 6 = X * X ^ 5 := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  have hR_bound : 3628800 * R_rem M < 2 * X ^ 6 := by
    unfold R_rem
    have hdist : 3628800 * (3 * p_le 2 (M + 2) + 3 * p_le 4 (M - 1) + 3 * p_le 6 (M - 4) + p_le 7 (M - 7) + 1) =
        3628800 * (3 * p_le 2 (M + 2)) + 3628800 * (3 * p_le 4 (M - 1)) +
        3628800 * (3 * p_le 6 (M - 4)) + 3628800 * p_le 7 (M - 7) + 3628800 := by
      omega
    rw [hdist]
    omega
  -- Now show 112 * X ^ 6 < (M - 18) ^ 7
  have hratio : 7 * X ≤ 8 * (M - 18) := by omega
  have hpow6 : 7 ^ 6 * X ^ 6 ≤ 8 ^ 6 * (M - 18) ^ 6 := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hratio 6
  have hconst : 112 * 8 ^ 6 < 282 * 7 ^ 6 := by decide
  have hM18 : 282 ≤ M - 18 := by omega
  have hpow7 : 112 * X ^ 6 < (M - 18) ^ 7 := by
    have hpos : 0 < 7 ^ 6 := by decide
    have h1 : 7 ^ 6 * (112 * X ^ 6) = 112 * (7 ^ 6 * X ^ 6) := by ac_rfl
    have h2' : 112 * (7 ^ 6 * X ^ 6) ≤ 112 * (8 ^ 6 * (M - 18) ^ 6) :=
      Nat.mul_le_mul_left 112 hpow6
    have h3 : 112 * (8 ^ 6 * (M - 18) ^ 6) = (112 * 8 ^ 6) * (M - 18) ^ 6 := by ac_rfl
    have h4' : (112 * 8 ^ 6) * (M - 18) ^ 6 < (282 * 7 ^ 6) * (M - 18) ^ 6 :=
      Nat.mul_lt_mul_of_pos_right hconst (Nat.pow_pos (by omega))
    have h5 : (282 * 7 ^ 6) * (M - 18) ^ 6 ≤ ((M - 18) * 7 ^ 6) * (M - 18) ^ 6 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM18)
    have h6' : ((M - 18) * 7 ^ 6) * (M - 18) ^ 6 = 7 ^ 6 * (M - 18) ^ 7 := by
      rw [Nat.pow_succ]; ac_rfl
    have hlt : 7 ^ 6 * (112 * X ^ 6) < 7 ^ 6 * (M - 18) ^ 7 := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  -- Combine: 203212800 * R_rem M = 56 * (3628800 * R_rem M) < 112 * X ^ 6 < (M - 18) ^ 7 ≤ 203212800 * p_le 8 (M - 18)
  have hfin : 203212800 * R_rem M < 203212800 * p_le 8 (M - 18) := by
    have : 203212800 * R_rem M = 56 * (3628800 * R_rem M) := by omega
    rw [this]
    have : 56 * (3628800 * R_rem M) < 56 * (2 * X ^ 6) := Nat.mul_lt_mul_of_pos_left hR_bound (by omega)
    omega
  exact Nat.lt_of_mul_lt_mul_left hfin

end Conj10_3b
