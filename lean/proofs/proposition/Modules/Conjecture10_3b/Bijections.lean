/-
Kaan Basmacı, Complete Resolution of the Remaining Section 10 Conjectures
on Parity Bias in Integer Partitions, lean_10_3b.
https://zenodo.org/records/24783514
Adapted for Lean 4.35.0 and the Lean4Human verifier. Header and comments
updated. The archive licenses the paper and documentation under CC BY 4.0
and the Lean verification code under the MIT License.
Updated conditional rewrites, simplifier calls and unused variable names.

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

import Conjecture10_3b.Conj
import Conjecture10_3b.TailDom

/-!
# Lemmas B1 and B2 for Conjecture 10.3(b)

Proves the exact bijections connecting `(P_ou_ed_BW_list n).length` and `(P_ed_ou_BW_list n).length`
to `A_eq_sum`, `Y_eq_sum`, and `po3_sum` for all `n ≥ 6`.
-/

namespace Conj10_3b

/-! ## Partitioning a list by a `Nat`-valued key -/

theorem length_eq_sumRange_filter {α : Type} (L : List α) (key : α → Nat) (N : Nat)
    (hbound : ∀ x ∈ L, key x < N) :
    L.length = sumRange N (fun k => (L.filter (fun x => decide (key x = k))).length) := by
  induction L with
  | nil =>
    have : ∀ K, sumRange K (fun _ => 0) = 0 := by
      intro K; induction K with
      | zero => rfl
      | succ K ih => rw [sumRange_succ, ih]
    simpa using (this N).symm
  | cons a t ih =>
    have ha : key a < N := hbound a (by simp)
    have iht := ih (fun x hx => hbound x (by simp [hx]))
    rw [List.length_cons, iht]
    have hstep : ∀ K, key a < K →
        sumRange K (fun k => ((a :: t).filter (fun x => decide (key x = k))).length) =
        sumRange K (fun k => (t.filter (fun x => decide (key x = k))).length) + 1 := by
      intro K hK
      induction K with
      | zero => omega
      | succ K ihK =>
        rw [sumRange_succ, sumRange_succ]
        by_cases heq : key a = K
        · have hno : ∀ k < K, key a ≠ k := fun k hk => by omega
          have hpre : sumRange K (fun k => ((a :: t).filter (fun x => decide (key x = k))).length) =
              sumRange K (fun k => (t.filter (fun x => decide (key x = k))).length) := by
            apply sumRange_ext
            intro k hk; simp [hno k hk]
          rw [hpre]; simp [heq]; omega
        · have hlt : key a < K := by omega
          rw [ihK hlt]; simp [heq]; omega
    exact (hstep N ha).symm

/-! ## Odd partitions with lower bound `c` and length `≥ r` -/

def oddParts (m c : Nat) : List (List Nat) :=
  (allPartitions m).filter (fun l => decide (∀ x ∈ l, x % 2 = 1 ∧ c ≤ x))

def oddPartsGeLen (m c r : Nat) : List (List Nat) :=
  (oddParts m c).filter (fun l => decide (r ≤ l.length))

theorem mem_oddParts (m c : Nat) (l : List Nat) :
    l ∈ oddParts m c ↔ IsPartition m l ∧ ∀ x ∈ l, x % 2 = 1 ∧ c ≤ x := by
  unfold oddParts
  rw [List.mem_filter, mem_allPartitions, decide_eq_true_eq]

theorem mem_oddPartsGeLen (m c r : Nat) (l : List Nat) :
    l ∈ oddPartsGeLen m c r ↔ IsPartition m l ∧ r ≤ l.length ∧ ∀ x ∈ l, x % 2 = 1 ∧ c ≤ x := by
  unfold oddPartsGeLen
  rw [List.mem_filter, mem_oddParts, decide_eq_true_eq]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem nodup_oddParts (m c : Nat) : (oddParts m c).Nodup := (nodup_allPartitions m).filter _
theorem nodup_oddPartsGeLen (m c r : Nat) : (oddPartsGeLen m c r).Nodup := (nodup_oddParts m c).filter _

theorem length_le_sum_of_pos {l : List Nat} (hpos : ∀ x ∈ l, x ≥ 1) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hpos a (by simp)
    have ht := ih (fun x hx => hpos x (by simp [hx]))
    simp; omega

theorem oddPartsGeLen_length_sumRange (m c r : Nat) (hc_odd : c % 2 = 1) :
    (oddPartsGeLen m c r).length =
    sumRange (m + 1) (fun k =>
      if r ≤ k ∧ c * k ≤ m ∧ (m - c * k) % 2 = 0 then p_le k ((m - c * k) / 2) else 0) := by
  rw [length_eq_sumRange_filter (oddPartsGeLen m c r) List.length (m + 1) (by
    intro l hl
    rw [mem_oddPartsGeLen] at hl
    have := length_le_sum_of_pos hl.1.2.1
    rw [hl.1.2.2] at this; omega)]
  apply sumRange_ext
  intro k _
  by_cases hrk : r ≤ k
  · have heq : ((oddPartsGeLen m c r).filter (fun l => decide (l.length = k))).length =
        (oddPartsExactLen m c k).length := by
      apply length_eq_of_nodup_equiv ((nodup_oddPartsGeLen m c r).filter _) (nodup_oddPartsExactLen m c k)
      intro l
      rw [List.mem_filter, mem_oddPartsGeLen, mem_oddPartsExactLen, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨h1, _, h3⟩, rfl⟩; exact ⟨h1, rfl, h3⟩
      · rintro ⟨h1, rfl, h3⟩; exact ⟨⟨h1, hrk, h3⟩, rfl⟩
    rw [heq, oddPartsExactLen_length m c k hc_odd]
    simp [hrk]
  · have hnil : (oddPartsGeLen m c r).filter (fun l => decide (l.length = k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro l hl; rw [mem_oddPartsGeLen] at hl; simp; omega
    rw [hnil]; simp [hrk]

/-! ## Connecting `oddPartsGeLen` to `A_eq_sum`, `Y_eq_sum`, and `po3_sum` -/

theorem sumRange_reindex_parity {N M : Nat} {f : Nat → Nat} (start : Nat)
    (hzero : ∀ k < N, (k < start ∨ (k - start) % 2 = 1 ∨ (k - start) / 2 ≥ M) → f k = 0)
    (hbound2 : ∀ s < M, start + 2 * s ≥ N → f (start + 2 * s) = 0) :
    sumRange N f = sumRange M (fun s => f (start + 2 * s)) := by
  have h1 : sumRange N f =
      (((List.range N).filter (fun k => decide (start ≤ k ∧ (k - start) % 2 = 0 ∧ (k - start) / 2 < M))).map f).sum := by
    unfold sumRange
    have : ∀ l : List Nat, (∀ k ∈ l, k < N) →
        (l.map f).sum = ((l.filter (fun k => decide (start ≤ k ∧ (k - start) % 2 = 0 ∧ (k - start) / 2 < M))).map f).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha : a < N := hl a (by simp)
        have iht := ih (fun k hk => hl k (by simp [hk]))
        by_cases hcond : start ≤ a ∧ (a - start) % 2 = 0 ∧ (a - start) / 2 < M
        · simp [hcond, iht]
        · have hfa : f a = 0 := hzero a ha (by omega)
          simp [hcond, hfa, iht]
    exact this (List.range N) (fun k hk => List.mem_range.mp hk)
  have h2 : sumRange M (fun s => f (start + 2 * s)) =
      (((List.range M).filter (fun s => decide (start + 2 * s < N))).map (fun s => f (start + 2 * s))).sum := by
    unfold sumRange
    have : ∀ l : List Nat, (∀ s ∈ l, s < M) →
        (l.map (fun s => f (start + 2 * s))).sum =
        ((l.filter (fun s => decide (start + 2 * s < N))).map (fun s => f (start + 2 * s))).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha : a < M := hl a (by simp)
        have iht := ih (fun s hs => hl s (by simp [hs]))
        by_cases hlt : start + 2 * a < N
        · simp [hlt, iht]
        · have hfa : f (start + 2 * a) = 0 := hbound2 a ha (by omega)
          simp [hlt, hfa, iht]
    exact this (List.range M) (fun s hs => List.mem_range.mp hs)
  rw [h1, h2]
  apply Nat.le_antisymm
  · apply sum_le_sum_of_inj (fun k => (k - start) / 2) (List.nodup_range.filter _)
    · intro k hk
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk ⊢
      omega
    · intro k₁ h1 k₂ h2 heq
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at h1 h2
      omega
    · intro k hk
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
      have heq : start + 2 * ((k - start) / 2) = k := by omega
      rw [heq]; exact Nat.le_refl _
  · apply sum_le_sum_of_inj (fun s => start + 2 * s) (List.nodup_range.filter _)
    · intro s hs
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hs ⊢
      omega
    · intro s₁ _ s₂ _ heq; omega
    · intro s _; exact Nat.le_refl _

theorem oddPartsGeLen_A_eq_sum (r n : Nat) (hr : r ≥ 1) (hn : r * r ≤ n) :
    (oddPartsGeLen (n - r * r) 1 r).length = A_eq_sum r n := by
  rw [oddPartsGeLen_length_sumRange (n - r * r) 1 r (by decide)]
  unfold A_eq_sum
  have hpr_ev : (r * (r + 1)) % 2 = 0 := pronic_even r
  have hrr : r * (r + 1) = r * r + r := by rw [Nat.mul_add, Nat.mul_one]
  by_cases hlt : n < r * (r + 1)
  · simp only [hlt, ↓reduceIte]
    have : ∀ K, (∀ k < K, (if r ≤ k ∧ 1 * k ≤ n - r * r ∧ (n - r * r - 1 * k) % 2 = 0
        then p_le k ((n - r * r - 1 * k) / 2) else 0) = 0) →
        sumRange K (fun k => if r ≤ k ∧ 1 * k ≤ n - r * r ∧ (n - r * r - 1 * k) % 2 = 0
          then p_le k ((n - r * r - 1 * k) / 2) else 0) = 0 := by
      intro K hK; induction K with
      | zero => rfl
      | succ K ih => rw [sumRange_succ, hK K (by omega), ih (fun k hk => hK k (by omega))]
    apply this
    intro k _; split
    · omega
    · rfl
  · simp only [hlt, ↓reduceIte]
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte]
      let Mr := (n - r * (r + 1)) / 2
      have hstart_ev : (n - r * r - r) % 2 = 0 := by omega
      rw [sumRange_reindex_parity (M := Mr + 1) r]
      · apply sumRange_ext
        intro s hs
        have hcond : r ≤ r + 2 * s ∧ 1 * (r + 2 * s) ≤ n - r * r ∧ (n - r * r - 1 * (r + 2 * s)) % 2 = 0 := by omega
        rw [ite_eq_left hcond]
        congr 1; omega
      · intro k _ hk
        split
        · omega
        · rfl
      · intro s hs hge
        split
        · omega
        · rfl
    · simp only [hev, ↓reduceIte]
      let Mr := (n - r * (r + 1) - 1) / 2
      rw [sumRange_reindex_parity (M := Mr + 1) (r + 1)]
      · apply sumRange_ext
        intro s hs
        have hcond : r ≤ r + 1 + 2 * s ∧ 1 * (r + 1 + 2 * s) ≤ n - r * r ∧ (n - r * r - 1 * (r + 1 + 2 * s)) % 2 = 0 := by omega
        rw [ite_eq_left hcond]
        congr 1; omega
      · intro k _ hk
        split
        · omega
        · rfl
      · intro s hs hge
        split
        · omega
        · rfl

theorem oddPartsGeLen_Y_eq_sum (r n : Nat) (hr : r ≥ 1) :
    (oddPartsGeLen (n + r * r) (2 * r + 1) r).length = Y_eq_sum r n := by
  rw [oddPartsGeLen_length_sumRange (n + r * r) (2 * r + 1) r (by omega)]
  unfold Y_eq_sum
  have hpr_ev : (r * (r + 1)) % 2 = 0 := pronic_even r
  have hrr : r * (r + 1) = r * r + r := by rw [Nat.mul_add, Nat.mul_one]
  have h2r1 : (2 * r + 1) * r = 2 * (r * r) + r := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  by_cases hlt : n < r * (r + 1)
  · simp only [hlt, ↓reduceIte]
    have : ∀ K, (∀ k < K, (if r ≤ k ∧ (2 * r + 1) * k ≤ n + r * r ∧ (n + r * r - (2 * r + 1) * k) % 2 = 0
        then p_le k ((n + r * r - (2 * r + 1) * k) / 2) else 0) = 0) →
        sumRange K (fun k => if r ≤ k ∧ (2 * r + 1) * k ≤ n + r * r ∧ (n + r * r - (2 * r + 1) * k) % 2 = 0
          then p_le k ((n + r * r - (2 * r + 1) * k) / 2) else 0) = 0 := by
      intro K hK; induction K with
      | zero => rfl
      | succ K ih => rw [sumRange_succ, hK K (by omega), ih (fun k hk => hK k (by omega))]
    apply this
    intro k _; split
    · rename_i hc
      have : (2 * r + 1) * r ≤ (2 * r + 1) * k := Nat.mul_le_mul_left _ hc.1
      omega
    · rfl
  · simp only [hlt, ↓reduceIte]
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte]
      let Mr := (n - r * (r + 1)) / 2
      rw [sumRange_reindex_parity (M := Mr + 1) r]
      · apply sumRange_ext
        intro s hs
        have hmul : (2 * r + 1) * (r + 2 * s) = 2 * (r * r) + r + 2 * ((2 * r + 1) * s) := by
          rw [Nat.mul_add, h2r1]; ac_rfl
        unfold p_le_sub
        by_cases hle : (2 * r + 1) * s ≤ Mr
        · have hcond : r ≤ r + 2 * s ∧ (2 * r + 1) * (r + 2 * s) ≤ n + r * r ∧
              (n + r * r - (2 * r + 1) * (r + 2 * s)) % 2 = 0 := by omega
          rw [ite_eq_left hcond, ite_eq_left hle]
          congr 1; omega
        · have hnot : ¬ (r ≤ r + 2 * s ∧ (2 * r + 1) * (r + 2 * s) ≤ n + r * r ∧
              (n + r * r - (2 * r + 1) * (r + 2 * s)) % 2 = 0) := by omega
          rw [ite_eq_right hnot, ite_eq_right hle]
      · intro k _ hk
        split
        · rename_i hc
          have hpar : ((2 * r + 1) * k) % 2 = k % 2 := by
            rw [Nat.mul_mod]; have : (2 * r + 1) % 2 = 1 := by omega
            rw [this, Nat.one_mul, Nat.mod_mod]
          have hr2 : (r * r) % 2 = r % 2 := by
            have : r % 2 = 0 ∨ r % 2 = 1 := by omega
            rcases this with h | h <;> rw [Nat.mul_mod, h] <;> simp
          have hbig : (k - r) / 2 ≥ Mr + 1 → (2 * r + 1) * k > n + r * r := by
            intro hge
            have hk_ge : k ≥ r + 2 * (Mr + 1) := by omega
            have h1 : (2 * r + 1) * (r + 2 * (Mr + 1)) ≤ (2 * r + 1) * k := Nat.mul_le_mul_left _ hk_ge
            have h2 : (2 * r + 1) * (r + 2 * (Mr + 1)) = 2 * (r * r) + r + 2 * ((2 * r + 1) * (Mr + 1)) := by
              rw [Nat.mul_add, h2r1]; ac_rfl
            have h3 : 2 * (Mr + 1) ≤ 2 * ((2 * r + 1) * (Mr + 1)) :=
              Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (by omega))
            omega
          rcases hk with h1 | h2 | h3
          · omega
          · omega
          · have := hbig h3; omega
        · rfl
      · intro s hs hge; split
        · rename_i hc
          have h1 : r + 2 * s ≤ (2 * r + 1) * (r + 2 * s) := Nat.le_mul_of_pos_left _ (by omega)
          omega
        · rfl
    · simp only [hev, ↓reduceIte]
      let Mr := (n - r * (r + 1) - 1) / 2
      rw [sumRange_reindex_parity (M := Mr + 1) (r + 1)]
      · apply sumRange_ext
        intro s hs
        have hmul : (2 * r + 1) * (r + 1 + 2 * s) = 2 * (r * r) + 3 * r + 1 + 2 * ((2 * r + 1) * s) := by
          have h2s : (2 * r + 1) * (2 * s) = 2 * ((2 * r + 1) * s) := by ac_rfl
          rw [Nat.mul_add, Nat.mul_add, h2r1, Nat.mul_one, h2s]; omega
        unfold p_le_sub
        by_cases hle : r + (2 * r + 1) * s ≤ Mr
        · have hcond : r ≤ r + 1 + 2 * s ∧ (2 * r + 1) * (r + 1 + 2 * s) ≤ n + r * r ∧
              (n + r * r - (2 * r + 1) * (r + 1 + 2 * s)) % 2 = 0 := by omega
          rw [ite_eq_left hcond, ite_eq_left hle]
          congr 1; omega
        · have hnot : ¬ (r ≤ r + 1 + 2 * s ∧ (2 * r + 1) * (r + 1 + 2 * s) ≤ n + r * r ∧
              (n + r * r - (2 * r + 1) * (r + 1 + 2 * s)) % 2 = 0) := by omega
          rw [ite_eq_right hnot, ite_eq_right hle]
      · intro k _ hk
        split
        · rename_i hc
          have hpar : ((2 * r + 1) * k) % 2 = k % 2 := by
            rw [Nat.mul_mod]; have : (2 * r + 1) % 2 = 1 := by omega
            rw [this, Nat.one_mul, Nat.mod_mod]
          have hr2 : (r * r) % 2 = r % 2 := by
            have : r % 2 = 0 ∨ r % 2 = 1 := by omega
            rcases this with h | h <;> rw [Nat.mul_mod, h] <;> simp
          have hbig : (k - (r + 1)) / 2 ≥ Mr + 1 → (2 * r + 1) * k > n + r * r := by
            intro hge
            have hk_ge : k ≥ r + 1 + 2 * (Mr + 1) := by omega
            have h1 : (2 * r + 1) * (r + 1 + 2 * (Mr + 1)) ≤ (2 * r + 1) * k := Nat.mul_le_mul_left _ hk_ge
            have h2 : (2 * r + 1) * (r + 1 + 2 * (Mr + 1)) = 2 * (r * r) + 3 * r + 1 + 2 * ((2 * r + 1) * (Mr + 1)) := by
              have h2m : (2 * r + 1) * (2 * (Mr + 1)) = 2 * ((2 * r + 1) * (Mr + 1)) := by ac_rfl
              rw [Nat.mul_add, Nat.mul_add, h2r1, Nat.mul_one, h2m]; omega
            have h3 : 2 * (Mr + 1) ≤ 2 * ((2 * r + 1) * (Mr + 1)) :=
              Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (by omega))
            omega
          rcases hk with h1 | h2 | h3
          · omega
          · omega
          · have := hbig h3; omega
        · rfl
      · intro s hs hge; split
        · rename_i hc
          have h1 : r + 1 + 2 * s ≤ (2 * r + 1) * (r + 1 + 2 * s) := Nat.le_mul_of_pos_left _ (by omega)
          omega
        · rfl

theorem oddParts_3_eq_po3_sum (n : Nat) (hn : n ≥ 6) :
    (oddParts n 3).length = po3_sum n := by
  have hge1 : (oddParts n 3).length = (oddPartsGeLen n 3 1).length := by
    apply length_eq_of_nodup_equiv (nodup_oddParts n 3) (nodup_oddPartsGeLen n 3 1)
    intro l
    rw [mem_oddParts, mem_oddPartsGeLen]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_, h2⟩
      cases l with
      | nil => have := h1.2.2; simp at this; omega
      | cons _ _ => simp
    · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
  rw [hge1, oddPartsGeLen_length_sumRange n 3 1 (by decide)]
  unfold po3_sum
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte]
    let M := (n - 7) / 2
    rw [sumRange_reindex_parity (M := M + 3) 1]
    · apply sumRange_ext
      intro j _
      unfold p_le_sub
      by_cases hle : 3 * j ≤ M + 2
      · have hcond : 1 ≤ 1 + 2 * j ∧ 3 * (1 + 2 * j) ≤ n ∧ (n - 3 * (1 + 2 * j)) % 2 = 0 := by omega
        rw [ite_eq_left hcond, ite_eq_left hle]
        have hk : 1 + 2 * j = 2 * j + 1 := by omega
        rw [hk]; congr 1; omega
      · have hnot : ¬ (1 ≤ 1 + 2 * j ∧ 3 * (1 + 2 * j) ≤ n ∧ (n - 3 * (1 + 2 * j)) % 2 = 0) := by omega
        rw [ite_eq_right hnot, ite_eq_right hle]
    · intro k _ hk
      split
      · omega
      · rfl
    · intro j _ hge
      split
      · omega
      · rfl
  · simp only [hodd, ↓reduceIte]
    let M := (n - 6) / 2
    rw [sumRange_reindex_parity (M := M + 3) 2]
    · apply sumRange_ext
      intro j _
      unfold p_le_sub
      by_cases hle : 3 * j ≤ M
      · have hcond : 1 ≤ 2 + 2 * j ∧ 3 * (2 + 2 * j) ≤ n ∧ (n - 3 * (2 + 2 * j)) % 2 = 0 := by omega
        rw [ite_eq_left hcond, ite_eq_left hle]
        have hk : 2 + 2 * j = 2 * j + 2 := by omega
        rw [hk]; congr 1; omega
      · have hnot : ¬ (1 ≤ 2 + 2 * j ∧ 3 * (2 + 2 * j) ≤ n ∧ (n - 3 * (2 + 2 * j)) % 2 = 0) := by omega
        rw [ite_eq_right hnot, ite_eq_right hle]
    · intro k _ hk
      split
      · omega
      · rfl
    · intro j _ hge
      split
      · omega
      · rfl

theorem dropLast_append_getLast' {α : Type} : ∀ (l : List α) (h : l ≠ []),
    l.dropLast ++ [l.getLast h] = l
  | [], h => absurd rfl h
  | [a], _ => rfl
  | a :: b :: t, _ => by
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t), List.getLast_cons (List.cons_ne_nil b t),
      List.cons_append]
    exact congrArg (a :: ·) (dropLast_append_getLast' (b :: t) (List.cons_ne_nil b t))

/-- `p_o n = p_o (n - 1) + p_{o,≥3}(n)` for `n ≥ 1`. -/
theorem oddParts_1_split (n : Nat) (hn : n ≥ 1) :
    (oddParts n 1).length = (oddParts (n - 1) 1).length + (oddParts n 3).length := by
  let has1 : List Nat → Bool := fun l => decide (1 ∈ l)
  rw [length_filter_split (oddParts n 1) has1, Nat.add_comm]
  congr 1
  · -- Partitions with a `1`: remove one `1` from the end (`dropLast`) ↔ append `1` at the end
    apply length_eq_of_bij List.dropLast (fun l => l ++ [1])
      ((nodup_oddParts n 1).filter _) (nodup_oddParts (n - 1) 1)
    · intro l hl
      rw [List.mem_filter, mem_oddParts, decide_eq_true_eq] at hl
      obtain ⟨⟨⟨hp, hpos, hsum⟩, hodd⟩, h1mem⟩ := hl
      -- Since l is weakly decreasing and 1 ∈ l and all parts ≥ 1, its last element is 1
      have hne : l ≠ [] := by intro h; subst h; simp at h1mem
      have hlast : l = l.dropLast ++ [1] := by
        have hdl := dropLast_append_getLast' l hne
        have hgl_ge : l.getLast hne ≥ 1 := hpos _ (List.getLast_mem hne)
        have hgl_le : l.getLast hne ≤ 1 := by
          rw [← hdl] at h1mem hp
          simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h1mem
          rcases h1mem with h1 | h1
          · exact (List.pairwise_append.mp hp).2.2 1 h1 _ (by simp)
          · omega
        have hgl1 : l.getLast hne = 1 := by omega
        rw [hgl1] at hdl
        exact hdl.symm
      rw [mem_oddParts]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hlast] at hp; exact (List.pairwise_append.mp hp).1
      · intro x hx; exact hpos x (by rw [hlast]; simp [hx])
      · rw [hlast, List.sum_append] at hsum; simp at hsum; omega
      · intro x hx; exact hodd x (by rw [hlast]; simp [hx])
    · intro l hl
      rw [mem_oddParts] at hl
      obtain ⟨⟨hp, hpos, hsum⟩, hodd⟩ := hl
      rw [List.mem_filter, mem_oddParts, decide_eq_true_eq]
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, by simp⟩
      · rw [List.pairwise_append]
        exact ⟨hp, by simp, fun a ha b hb => by simp at hb; subst hb; exact hpos a ha⟩
      · intro x hx; simp at hx; rcases hx with hx | rfl; exact hpos x hx; omega
      · rw [List.sum_append, hsum]; simp; omega
      · intro x hx; simp at hx; rcases hx with hx | rfl; exact hodd x hx; omega
    · intro l hl
      rw [List.mem_filter, mem_oddParts, decide_eq_true_eq] at hl
      obtain ⟨⟨⟨hp, hpos, _⟩, _⟩, h1mem⟩ := hl
      have hne : l ≠ [] := by intro h; subst h; simp at h1mem
      have hdl := dropLast_append_getLast' l hne
      have hgl_ge : l.getLast hne ≥ 1 := hpos _ (List.getLast_mem hne)
      have hgl_le : l.getLast hne ≤ 1 := by
        rw [← hdl] at h1mem hp
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h1mem
        rcases h1mem with h1 | h1
        · exact (List.pairwise_append.mp hp).2.2 1 h1 _ (by simp)
        · omega
      have : l.getLast hne = 1 := by omega
      rw [← this]; exact hdl
    · intro l _; exact List.dropLast_concat
  · -- Partitions with no `1`: odd parts ≥ 1 and ≠ 1 ↔ odd parts ≥ 3
    apply length_eq_of_nodup_equiv ((nodup_oddParts n 1).filter _) (nodup_oddParts n 3)
    intro l
    rw [List.mem_filter, mem_oddParts, mem_oddParts]
    simp only [has1, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨h1, hodd⟩, hno1⟩
      refine ⟨h1, fun x hx => ⟨(hodd x hx).1, ?_⟩⟩
      have h1' := (hodd x hx).1
      have h2' := (hodd x hx).2
      have hne : x ≠ 1 := fun h => hno1 (h ▸ hx)
      omega
    · rintro ⟨h1, hodd⟩
      refine ⟨⟨h1, fun x hx => ⟨(hodd x hx).1, by have := (hodd x hx).2; omega⟩⟩, ?_⟩
      intro h1mem; have := (hodd 1 h1mem).2; omega

/-! ## Staircase bijections for `A_{=r}(n)` and `Y_{=r}(n)` (Lemma B2, zero sorting!) -/

/-- Subtract `2*(r-1)+1, 2*(r-2)+1, ..., 1` from a list of length `r`. -/
def subStair : List Nat → List Nat
  | [] => []
  | a :: t => (a - (2 * t.length + 1)) :: subStair t

/-- Add `2*(r-1)+1, 2*(r-2)+1, ..., 1` to a list of length `r`. -/
def addStairDesc : List Nat → List Nat
  | [] => []
  | a :: t => (a + (2 * t.length + 1)) :: addStairDesc t

/-- Add `1, 3, ..., 2*(r-1)+1` to a list of length `r` (starting at `k = 1`). -/
def addStairAsc (k : Nat) : List Nat → List Nat
  | [] => []
  | a :: t => (a + k) :: addStairAsc (k + 2) t

/-- Subtract `1, 3, ..., 2*(r-1)+1` from a list of length `r` (starting at `k = 1`). -/
def subStairAsc (k : Nat) : List Nat → List Nat
  | [] => []
  | a :: t => (a - k) :: subStairAsc (k + 2) t

theorem length_subStair (E : List Nat) : (subStair E).length = E.length := by
  induction E with | nil => rfl | cons _ t ih => simp [subStair, ih]

theorem length_addStairDesc (L : List Nat) : (addStairDesc L).length = L.length := by
  induction L with | nil => rfl | cons _ t ih => simp [addStairDesc, ih]

theorem length_addStairAsc (k : Nat) (E : List Nat) : (addStairAsc k E).length = E.length := by
  induction E generalizing k with | nil => rfl | cons _ t ih => simp [addStairAsc, ih]

theorem length_subStairAsc (k : Nat) (L : List Nat) : (subStairAsc k L).length = L.length := by
  induction L generalizing k with | nil => rfl | cons _ t ih => simp [subStairAsc, ih]

theorem strict_even_lower_bound {E : List Nat} (_hp : E.Pairwise (· > ·))
    (_hev : ∀ x ∈ E, x % 2 = 0 ∧ x ≥ 2) :
    ∀ x ∈ E, x ≥ 2 * (E.length - 1) + 2 → True := fun _ _ _ => trivial

theorem head_ge_of_strict_even {a : Nat} {t : List Nat}
    (hp : (a :: t).Pairwise (· > ·)) (hev : ∀ x ∈ a :: t, x % 2 = 0 ∧ x ≥ 2) :
    a ≥ 2 * t.length + 2 := by
  induction t generalizing a with
  | nil => have := (hev a (by simp)).2; simp; omega
  | cons b u ih =>
    have ⟨ha, ht⟩ := List.pairwise_cons.mp hp
    have hb_ge := ih ht (fun x hx => hev x (by simp [hx]))
    have hab : a > b := ha b (by simp)
    have ha_ev := (hev a (by simp)).1
    have hb_ev := (hev b (by simp)).1
    simp only [List.length_cons]; omega

theorem subStair_props {E : List Nat} (hp : E.Pairwise (· > ·))
    (hev : ∀ x ∈ E, x % 2 = 0 ∧ x ≥ 2) :
    (subStair E).Pairwise (· ≥ ·) ∧
    (∀ x ∈ subStair E, x % 2 = 1 ∧ x ≥ 1) ∧
    (subStair E).sum + E.length * E.length = E.sum ∧
    (∀ m, (∀ e ∈ E, e > m) → ∀ x ∈ subStair E, x ≥ m) ∧
    addStairDesc (subStair E) = E := by
  induction E with
  | nil => simp [subStair, addStairDesc]
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.pairwise_cons.mp hp
    have ⟨h1, h2, h3, h4, h5⟩ := ih ht (fun x hx => hev x (by simp [hx]))
    have ha_ge := head_ge_of_strict_even hp hev
    have ha_ev := (hev a (by simp)).1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [subStair, List.pairwise_cons]
      refine ⟨?_, h1⟩
      intro y hy
      cases t with
      | nil => simp [subStair] at hy
      | cons b u =>
        have hb_ev := (hev b (by simp)).1
        have hab : a > b := ha b (by simp)
        have hstep : a - (2 * (b :: u).length + 1) ≥ b - (2 * u.length + 1) := by
          simp only [List.length_cons]; omega
        simp only [subStair, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hstep
        · have hby := (List.pairwise_cons.mp h1).1 y hy
          omega
    · intro x hx
      simp only [subStair, List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact h2 x hx
    · simp only [subStair, List.sum_cons, List.length_cons]
      have hsq : (t.length + 1) * (t.length + 1) = t.length * t.length + (2 * t.length + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega
    · intro m hm x hx
      simp only [subStair, List.mem_cons] at hx
      rcases hx with rfl | hx
      · cases t with
        | nil => have := hm a (by simp); simp; omega
        | cons b u =>
          have hbm := h4 m (fun e he => hm e (by simp [he])) (b - (2 * u.length + 1)) (by simp [subStair])
          have hb_ev := (hev b (by simp)).1
          have hab : a > b := ha b (by simp)
          simp only [List.length_cons]; omega
      · exact h4 m (fun e he => hm e (by simp [he])) x hx
    · simp only [subStair, addStairDesc, length_subStair, h5]
      congr 1; omega

theorem addStairDesc_props {L : List Nat} (hp : L.Pairwise (· ≥ ·))
    (hodd : ∀ x ∈ L, x % 2 = 1 ∧ x ≥ 1) :
    (addStairDesc L).Pairwise (· > ·) ∧
    (∀ x ∈ addStairDesc L, x % 2 = 0 ∧ x ≥ 2) ∧
    (addStairDesc L).sum = L.sum + L.length * L.length ∧
    (∀ m, (∀ x ∈ L, x ≥ m) → ∀ e ∈ addStairDesc L, e > m) ∧
    subStair (addStairDesc L) = L := by
  induction L with
  | nil => simp [addStairDesc, subStair]
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.pairwise_cons.mp hp
    have ⟨h1, h2, h3, h4, h5⟩ := ih ht (fun x hx => hodd x (by simp [hx]))
    have ha_odd := (hodd a (by simp)).1
    have ha_ge := (hodd a (by simp)).2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [addStairDesc, List.pairwise_cons]
      refine ⟨?_, h1⟩
      intro y hy
      cases t with
      | nil => simp [addStairDesc] at hy
      | cons b u =>
        have hab : a ≥ b := ha b (by simp)
        simp only [addStairDesc, List.mem_cons] at hy
        rcases hy with rfl | hy
        · simp only [List.length_cons]; omega
        · have hby := (List.pairwise_cons.mp h1).1 y hy
          simp only [List.length_cons]; omega
    · intro x hx
      simp only [addStairDesc, List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact h2 x hx
    · simp only [addStairDesc, List.sum_cons, List.length_cons]
      have hsq : (t.length + 1) * (t.length + 1) = t.length * t.length + (2 * t.length + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega
    · intro m hm e he
      simp only [addStairDesc, List.mem_cons] at he
      rcases he with rfl | he
      · have := hm a (by simp); omega
      · exact h4 m (fun x hx => hm x (by simp [hx])) e he
    · simp only [addStairDesc, subStair, length_addStairDesc, h5]
      congr 1; omega

/-- Helper: sum of `k, k+2, ..., k+2*(len-1)` is `len * (k + len - 1)`. -/
theorem addStairAsc_props (k : Nat) (hk_odd : k % 2 = 1) {E : List Nat}
    (hp : E.Pairwise (· > ·)) (hev : ∀ x ∈ E, x % 2 = 0 ∧ x ≥ 2) :
    (addStairAsc k E).Pairwise (· ≥ ·) ∧
    (∀ x ∈ addStairAsc k E, x % 2 = 1 ∧ x ≥ k + 2 * E.length) ∧
    (addStairAsc k E).sum = E.sum + E.length * (k + E.length - 1) ∧
    (∀ m, (∀ e ∈ E, m > e) → ∀ x ∈ addStairAsc k E, m + (k - 1) ≥ x) ∧
    subStairAsc k (addStairAsc k E) = E := by
  induction E generalizing k with
  | nil => simp [addStairAsc, subStairAsc]
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.pairwise_cons.mp hp
    have ⟨h1, h2, h3, h4, h5⟩ := ih (k + 2) (by omega) ht (fun x hx => hev x (by simp [hx]))
    have ha_ge := head_ge_of_strict_even hp hev
    have ha_ev := (hev a (by simp)).1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [addStairAsc, List.pairwise_cons]
      refine ⟨?_, h1⟩
      intro y hy
      cases t with
      | nil => simp [addStairAsc] at hy
      | cons b u =>
        have hb_ev := (hev b (by simp)).1
        have hab : a > b := ha b (by simp)
        simp only [addStairAsc, List.mem_cons] at hy
        rcases hy with rfl | hy
        · omega
        · have hby := (List.pairwise_cons.mp h1).1 y hy; omega
    · intro x hx
      simp only [addStairAsc, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp only [List.length_cons]; omega
      · have ⟨ho, hge⟩ := h2 x hx
        simp only [List.length_cons]; omega
    · simp only [addStairAsc, List.sum_cons, List.length_cons, h3]
      have hmul1 : (t.length + 1) * (k + (t.length + 1) - 1) =
          t.length * (k + t.length) + (k + t.length) := by
        have : k + (t.length + 1) - 1 = k + t.length := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      have hmul2 : t.length * (k + 2 + t.length - 1) = t.length * (k + t.length) + t.length := by
        have : k + 2 + t.length - 1 = (k + t.length) + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one]
      omega
    · intro m hm x hx
      simp only [addStairAsc, List.mem_cons] at hx
      rcases hx with rfl | hx
      · have := hm a (by simp); omega
      · cases t with
        | nil => simp [addStairAsc] at hx
        | cons b u =>
          have hab : a > b := ha b (by simp)
          have hb_ev := (hev b (by simp)).1
          have hma : m > a := hm a (by simp)
          have hrec := h4 (m - 2) (fun e he => by
            simp only [List.mem_cons] at he
            rcases he with rfl | he
            · omega
            · have := (List.pairwise_cons.mp ht).1 e he; omega) x hx
          omega
    · simp only [addStairAsc, subStairAsc, h5]
      congr 1; omega

theorem subStairAsc_props (k : Nat) (hk_odd : k % 2 = 1) {L : List Nat}
    (hp : L.Pairwise (· ≥ ·)) (hodd : ∀ x ∈ L, x % 2 = 1 ∧ x ≥ k + 2 * L.length) :
    (subStairAsc k L).Pairwise (· > ·) ∧
    (∀ e ∈ subStairAsc k L, e % 2 = 0 ∧ e ≥ 2) ∧
    (subStairAsc k L).sum + L.length * (k + L.length - 1) = L.sum ∧
    (∀ m, (∀ x ∈ L, m ≥ x) → ∀ e ∈ subStairAsc k L, m + (k - 1) > e) ∧
    addStairAsc k (subStairAsc k L) = L := by
  induction L generalizing k with
  | nil => simp [subStairAsc, addStairAsc]
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.pairwise_cons.mp hp
    have ht_odd : ∀ x ∈ t, x % 2 = 1 ∧ x ≥ (k + 2) + 2 * t.length := by
      intro x hx; have ⟨ho, hg⟩ := hodd x (by simp [hx]); simp only [List.length_cons] at hg; exact ⟨ho, by omega⟩
    have ⟨h1, h2, h3, h4, h5⟩ := ih (k + 2) (by omega) ht ht_odd
    have ⟨ha_odd, ha_ge⟩ := hodd a (by simp)
    simp only [List.length_cons] at ha_ge
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [subStairAsc, List.pairwise_cons]
      refine ⟨?_, h1⟩
      intro y hy
      cases t with
      | nil => simp [subStairAsc] at hy
      | cons b u =>
        have hab : a ≥ b := ha b (by simp)
        simp only [subStairAsc, List.mem_cons] at hy
        rcases hy with rfl | hy
        · omega
        · have hby := (List.pairwise_cons.mp h1).1 y hy; omega
    · intro e he
      simp only [subStairAsc, List.mem_cons] at he
      rcases he with rfl | he
      · omega
      · exact h2 e he
    · simp only [subStairAsc, List.sum_cons, List.length_cons]
      have hmul1 : (t.length + 1) * (k + (t.length + 1) - 1) =
          t.length * (k + t.length) + (k + t.length) := by
        have : k + (t.length + 1) - 1 = k + t.length := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      have hmul2 : t.length * (k + 2 + t.length - 1) = t.length * (k + t.length) + t.length := by
        have : k + 2 + t.length - 1 = (k + t.length) + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one]
      omega
    · intro m hm e he
      simp only [subStairAsc, List.mem_cons] at he
      rcases he with rfl | he
      · have := hm a (by simp); omega
      · cases t with
        | nil => simp [subStairAsc] at he
        | cons b u =>
          have hbm : m ≥ b := hm b (by simp)
          have hbg : b ≥ (k + 2) + 2 * (b :: u).length := (ht_odd b (by simp)).2
          simp only [subStairAsc, List.mem_cons] at he
          rcases he with rfl | he
          · omega
          · have hby := (List.pairwise_cons.mp h1).1 e he
            omega
    · simp only [subStairAsc, addStairAsc, h5]
      congr 1; omega

/-! ## Prefix/Suffix split lemmas for `P_ou_ed_BW` and `P_ed_ou_BW` -/

theorem split_P_ou_ed_BW_aux (l : List Nat) (hp : l.Pairwise (· ≥ ·))
    (hsep : ∀ e ∈ l, e % 2 = 0 → ∀ o ∈ l, o % 2 = 1 → e > o) :
    let r := (l.filter (fun x => x % 2 == 0)).length
    l.take r = l.filter (fun x => x % 2 == 0) ∧
    l.drop r = l.filter (fun x => x % 2 == 1) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.pairwise_cons.mp hp
    have ih' := ih ht (fun e he hev o ho hodd => hsep e (by simp [he]) hev o (by simp [ho]) hodd)
    by_cases ha_ev : a % 2 = 0
    · have hb : (a % 2 == 0) = true := by simp [ha_ev]
      have hbo : (a % 2 == 1) = false := by simp; omega
      simp only [List.filter_cons, hb, hbo, ↓reduceIte, Bool.false_eq_true, List.length_cons,
        List.take_succ_cons, List.drop_succ_cons]
      exact ⟨congrArg (a :: ·) ih'.1, ih'.2⟩
    · have ha_odd : a % 2 = 1 := by omega
      have hno_ev : t.filter (fun x => x % 2 == 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he; simp only [beq_iff_eq]
        intro hev
        have h1 := hsep e (by simp [he]) hev a (by simp) ha_odd
        have h2 := ha e he
        omega
      have hall_odd : t.filter (fun x => x % 2 == 1) = t := by
        rw [List.filter_eq_self]
        intro x hx; simp only [beq_iff_eq]
        by_cases hx_odd : x % 2 = 1
        · exact hx_odd
        · have hev : x % 2 = 0 := by omega
          have h1 := hsep x (by simp [hx]) hev a (by simp) ha_odd
          have h2 := ha x hx
          omega
      have hb : (a % 2 == 0) = false := by simp; omega
      have hbo : (a % 2 == 1) = true := by simp [ha_odd]
      simp [hb, hbo, hno_ev, hall_odd]

theorem split_P_ou_ed_BW {n : Nat} {l : List Nat} (hl : IsP_ou_ed_BW n l) :
    let r := (l.filter (fun x => x % 2 == 0)).length
    l.take r = l.filter (fun x => x % 2 == 0) ∧
    l.drop r = l.filter (fun x => x % 2 == 1) :=
  split_P_ou_ed_BW_aux l hl.1.1 hl.2.2

theorem split_P_ed_ou_BW_aux (l : List Nat) (hp : l.Pairwise (· ≥ ·))
    (hsep : ∀ o ∈ l, o % 2 = 1 → ∀ e ∈ l, e % 2 = 0 → o > e) :
    let r := (l.filter (fun x => x % 2 == 0)).length
    l.take (l.length - r) = l.filter (fun x => x % 2 == 1) ∧
    l.drop (l.length - r) = l.filter (fun x => x % 2 == 0) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.pairwise_cons.mp hp
    have ih' := ih ht (fun o ho hodd e he hev => hsep o (by simp [ho]) hodd e (by simp [he]) hev)
    by_cases ha_odd : a % 2 = 1
    · have hb : (a % 2 == 0) = false := by simp; omega
      have hbo : (a % 2 == 1) = true := by simp [ha_odd]
      have hle : (t.filter (fun x => x % 2 == 0)).length ≤ t.length := List.length_filter_le _ _
      simp only [List.filter_cons, hb, hbo, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hsub : t.length + 1 - (t.filter (fun x => x % 2 == 0)).length =
          (t.length - (t.filter (fun x => x % 2 == 0)).length) + 1 := by omega
      rw [hsub, List.take_succ_cons, List.drop_succ_cons]
      exact ⟨congrArg (a :: ·) ih'.1, ih'.2⟩
    · have ha_ev : a % 2 = 0 := by omega
      have hno_odd : t.filter (fun x => x % 2 == 1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro o ho; simp only [beq_iff_eq]
        intro hodd
        have h1 := hsep o (by simp [ho]) hodd a (by simp) ha_ev
        have h2 := ha o ho
        omega
      have hall_ev : t.filter (fun x => x % 2 == 0) = t := by
        rw [List.filter_eq_self]
        intro x hx; simp only [beq_iff_eq]
        by_cases hx_ev : x % 2 = 0
        · exact hx_ev
        · have hodd : x % 2 = 1 := by omega
          have h1 := hsep x (by simp [hx]) hodd a (by simp) ha_ev
          have h2 := ha x hx
          omega
      have hb : (a % 2 == 0) = true := by simp [ha_ev]
      have hbo : (a % 2 == 1) = false := by simp; omega
      simp [hb, hbo, hno_odd, hall_ev]

theorem split_P_ed_ou_BW {n : Nat} {l : List Nat} (hl : IsP_ed_ou_BW n l) :
    let r := (l.filter (fun x => x % 2 == 0)).length
    l.take (l.length - r) = l.filter (fun x => x % 2 == 1) ∧
    l.drop (l.length - r) = l.filter (fun x => x % 2 == 0) :=
  split_P_ed_ou_BW_aux l hl.1.1 hl.2.2

/-! ## Exact counts of `A_{=r}(n)` and `Y_{=r}(n)` -/

theorem A_eq_r_count (r n : Nat) (hr : r ≥ 1) :
    ((P_ou_ed_BW_list n).filter (fun l => decide ((l.filter (fun x => x % 2 == 0)).length = r))).length =
    A_eq_sum r n := by
  by_cases hlt : n < r * r
  · have hA0 : A_eq_sum r n = 0 := by
      unfold A_eq_sum
      have hrr : r * (r + 1) = r * r + r := by rw [Nat.mul_add, Nat.mul_one]
      have hlt2 : n < r * (r + 1) := by omega
      simp [hlt2]
    rw [hA0, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro l hl
    rw [mem_P_ou_ed_BW_list] at hl
    simp only [decide_eq_true_eq]
    intro hlen
    have ⟨hpref, _⟩ := split_P_ou_ed_BW hl
    let E := l.filter (fun x => x % 2 == 0)
    have hE_pw : E.Pairwise (· > ·) := hl.2.1
    have hE_ev : ∀ x ∈ E, x % 2 = 0 ∧ x ≥ 2 := by
      intro x hx; simp only [E, List.mem_filter, beq_iff_eq] at hx
      have := hl.1.2.1 x hx.1; omega
    have ⟨_, _, hsumE, _, _⟩ := subStair_props hE_pw hE_ev
    have hE_le : E.sum ≤ n := by
      have htd := List.take_append_drop r l
      rw [← hlen, hpref] at htd
      have hsum_td := congrArg List.sum htd
      rw [List.sum_append, hl.1.2.2] at hsum_td
      change E.sum + (l.drop E.length).sum = n at hsum_td
      omega
    have hElen : E.length = r := hlen
    rw [hElen] at hsumE
    omega
  · have hn_ge : r * r ≤ n := by omega
    rw [← oddPartsGeLen_A_eq_sum r n hr hn_ge]
    let f : List Nat → List Nat := fun l => subStair (l.take r) ++ l.drop r
    let g : List Nat → List Nat := fun u => addStairDesc (u.take r) ++ u.drop r
    apply length_eq_of_bij f g
      ((nodup_P_ou_ed_BW_list n).filter _) (nodup_oddPartsGeLen (n - r * r) 1 r)
    · intro l hl
      rw [List.mem_filter, mem_P_ou_ed_BW_list, decide_eq_true_eq] at hl
      obtain ⟨hP, hlen⟩ := hl
      have ⟨hpref, hsuff⟩ := split_P_ou_ed_BW hP
      rw [hlen] at hpref hsuff
      have hE_pw : (l.take r).Pairwise (· > ·) := hpref ▸ hP.2.1
      have hE_ev : ∀ x ∈ l.take r, x % 2 = 0 ∧ x ≥ 2 := by
        intro x hx; rw [hpref] at hx; simp only [List.mem_filter, beq_iff_eq] at hx
        have := hP.1.2.1 x hx.1; omega
      have hO_odd : ∀ x ∈ l.drop r, x % 2 = 1 ∧ x ≥ 1 := by
        intro x hx; rw [hsuff] at hx; simp only [List.mem_filter, beq_iff_eq] at hx
        exact ⟨hx.2, hP.1.2.1 x hx.1⟩
      have ⟨hp1, ho1, hs1, hge1, _⟩ := subStair_props hE_pw hE_ev
      have hE_len : (l.take r).length = r := by rw [hpref]; exact hlen
      rw [mem_oddPartsGeLen]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hp1, ?_, ?_⟩
        · have htd := List.take_append_drop r l
          have := hP.1.1; rw [← htd] at this; exact (List.pairwise_append.mp this).2.1
        · intro a ha b hb
          apply hge1 b
          · intro e he
            have he' := hpref ▸ he; simp only [List.mem_filter, beq_iff_eq] at he'
            have hb' := hsuff ▸ hb; simp only [List.mem_filter, beq_iff_eq] at hb'
            exact hP.2.2 e he'.1 he'.2 b hb'.1 hb'.2
          · exact ha
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact (ho1 x hx).2
        · exact (hO_odd x hx).2
      · rw [List.sum_append]
        have hsuml : (l.take r).sum + (l.drop r).sum = n := by
          rw [← List.sum_append, List.take_append_drop, hP.1.2.2]
        rw [hE_len] at hs1; omega
      · rw [List.length_append, length_subStair, hE_len]; omega
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact ho1 x hx
        · exact hO_odd x hx
    · intro u hu
      rw [mem_oddPartsGeLen] at hu
      obtain ⟨⟨hp, _, hsum⟩, hlen, hodd⟩ := hu
      have htd := List.take_append_drop r u
      have hpw_split := List.pairwise_append.mp (htd.symm ▸ hp)
      have hT_len : (u.take r).length = r := by simp [hlen]
      have ⟨hp1, he1, hs1, hgt1, _⟩ := addStairDesc_props hpw_split.1 (fun x hx => hodd x (List.mem_of_mem_take hx))
      have hO_odd : ∀ x ∈ u.drop r, x % 2 = 1 ∧ x ≥ 1 := fun x hx => hodd x (List.mem_of_mem_drop hx)
      have hfilt_ev : (g u).filter (fun x => x % 2 == 0) = addStairDesc (u.take r) := by
        dsimp only [g]; rw [List.filter_append]
        have h1 : (addStairDesc (u.take r)).filter (fun x => x % 2 == 0) = addStairDesc (u.take r) :=
          List.filter_eq_self.mpr (fun x hx => by simp [(he1 x hx).1])
        have h2 : (u.drop r).filter (fun x => x % 2 == 0) = [] :=
          List.filter_eq_nil_iff.mpr (fun x hx => by simp; have := (hO_odd x hx).1; omega)
        rw [h1, h2, List.append_nil]
      rw [List.mem_filter, mem_P_ou_ed_BW_list, decide_eq_true_eq]
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · dsimp only [g]; rw [List.pairwise_append]
        refine ⟨hp1.imp (fun {a b} h => Nat.le_of_lt h), hpw_split.2.1, ?_⟩
        intro e he o ho
        exact Nat.le_of_lt (hgt1 o (fun x hx => hpw_split.2.2 x hx o ho) e he)
      · intro x hx; dsimp only [g] at hx; rw [List.mem_append] at hx
        rcases hx with hx | hx
        · have := (he1 x hx).2; omega
        · exact (hO_odd x hx).2
      · dsimp only [g]; rw [List.sum_append, hs1, hT_len]
        have hsumu : (u.take r).sum + (u.drop r).sum = n - r * r := by
          rw [← List.sum_append, List.take_append_drop, hsum]
        omega
      · rw [hfilt_ev]; exact hp1
      · intro e he hev o ho hodd_o
        dsimp only [g] at he ho; rw [List.mem_append] at he ho
        have he_in : e ∈ addStairDesc (u.take r) := by
          rcases he with h | h; exact h; have := (hO_odd e h).1; omega
        have ho_in : o ∈ u.drop r := by
          rcases ho with h | h; have := (he1 o h).1; omega; exact h
        exact hgt1 o (fun x hx => hpw_split.2.2 x hx o ho_in) e he_in
      · rw [hfilt_ev, length_addStairDesc, hT_len]
    · intro l hl
      rw [List.mem_filter, mem_P_ou_ed_BW_list, decide_eq_true_eq] at hl
      obtain ⟨hP, hlen⟩ := hl
      have ⟨hpref, _⟩ := split_P_ou_ed_BW hP
      rw [hlen] at hpref
      have hE_pw : (l.take r).Pairwise (· > ·) := hpref ▸ hP.2.1
      have hE_ev : ∀ x ∈ l.take r, x % 2 = 0 ∧ x ≥ 2 := by
        intro x hx; rw [hpref] at hx; simp only [List.mem_filter, beq_iff_eq] at hx
        have := hP.1.2.1 x hx.1; omega
      have hE_len : (l.take r).length = r := by rw [hpref]; exact hlen
      have hlen_sub : (subStair (l.take r)).length = r := by rw [length_subStair, hE_len]
      dsimp only [f, g]
      rw [List.take_left' hlen_sub, List.drop_left' hlen_sub]
      rw [(subStair_props hE_pw hE_ev).2.2.2.2, List.take_append_drop]
    · intro u hu
      rw [mem_oddPartsGeLen] at hu
      obtain ⟨⟨hp, _, _⟩, hlen, hodd⟩ := hu
      have htd := List.take_append_drop r u
      have hpw_split := List.pairwise_append.mp (htd.symm ▸ hp)
      have hT_len : (u.take r).length = r := by simp [hlen]
      have hlen_add : (addStairDesc (u.take r)).length = r := by rw [length_addStairDesc, hT_len]
      dsimp only [f, g]
      rw [List.take_left' hlen_add, List.drop_left' hlen_add]
      rw [(addStairDesc_props hpw_split.1 (fun x hx => hodd x (List.mem_of_mem_take hx))).2.2.2.2,
        List.take_append_drop]

theorem Y_eq_r_count (r n : Nat) (hr : r ≥ 1) :
    ((P_ed_ou_BW_list n).filter (fun l => decide ((l.filter (fun x => x % 2 == 0)).length = r))).length =
    Y_eq_sum r n := by
  rw [← oddPartsGeLen_Y_eq_sum r n hr]
  let f : List Nat → List Nat := fun l => l.take (l.length - r) ++ addStairAsc 1 (l.drop (l.length - r))
  let g : List Nat → List Nat := fun u => u.take (u.length - r) ++ subStairAsc 1 (u.drop (u.length - r))
  apply length_eq_of_bij f g
    ((nodup_P_ed_ou_BW_list n).filter _) (nodup_oddPartsGeLen (n + r * r) (2 * r + 1) r)
  · intro l hl
    rw [List.mem_filter, mem_P_ed_ou_BW_list, decide_eq_true_eq] at hl
    obtain ⟨hP, hlen⟩ := hl
    have ⟨hpref, hsuff⟩ := split_P_ed_ou_BW hP
    rw [hlen] at hpref hsuff
    have hE_pw : (l.drop (l.length - r)).Pairwise (· > ·) := hsuff ▸ hP.2.1
    have hE_ev : ∀ x ∈ l.drop (l.length - r), x % 2 = 0 ∧ x ≥ 2 := by
      intro x hx; rw [hsuff] at hx; simp only [List.mem_filter, beq_iff_eq] at hx
      have := hP.1.2.1 x hx.1; omega
    have hO_odd : ∀ x ∈ l.take (l.length - r), x % 2 = 1 ∧ x ≥ 1 := by
      intro x hx; rw [hpref] at hx; simp only [List.mem_filter, beq_iff_eq] at hx
      exact ⟨hx.2, hP.1.2.1 x hx.1⟩
    have hE_len : (l.drop (l.length - r)).length = r := by rw [hsuff]; exact hlen
    have ⟨hp1, ho1, hs1, hle1, _⟩ := addStairAsc_props 1 (by decide) hE_pw hE_ev
    rw [hE_len] at ho1 hs1
    rw [mem_oddPartsGeLen]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · dsimp only [f]; rw [List.pairwise_append]
      have htd := List.take_append_drop (l.length - r) l
      have hpw_split := List.pairwise_append.mp (htd.symm ▸ hP.1.1)
      refine ⟨hpw_split.1, hp1, ?_⟩
      intro o ho x hx
      have h := hle1 o (fun e he => by
        have he' := hsuff ▸ he; simp only [List.mem_filter, beq_iff_eq] at he'
        have ho' := hpref ▸ ho; simp only [List.mem_filter, beq_iff_eq] at ho'
        exact hP.2.2 o ho'.1 ho'.2 e he'.1 he'.2) x hx
      omega
    · intro x hx; dsimp only [f] at hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact (hO_odd x hx).2
      · have := (ho1 x hx).2; omega
    · dsimp only [f]; rw [List.sum_append, hs1]
      have hsuml : (l.take (l.length - r)).sum + (l.drop (l.length - r)).sum = n := by
        rw [← List.sum_append, List.take_append_drop, hP.1.2.2]
      have hmul : r * (1 + r - 1) = r * r := by congr 1; omega
      rw [hmul]; omega
    · dsimp only [f]; rw [List.length_append, length_addStairAsc, hE_len]; omega
    · intro x hx; dsimp only [f] at hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · refine ⟨(hO_odd x hx).1, ?_⟩
        -- Since E has length r ≥ 1, its first element e0 ≥ 2r, and x > e0 so x ≥ 2r + 1!
        cases hE : l.drop (l.length - r) with
        | nil => rw [hE] at hE_len; simp at hE_len; omega
        | cons e0 rest =>
          have hge := head_ge_of_strict_even (hE ▸ hE_pw) (hE ▸ hE_ev)
          have hlen_rest : rest.length + 1 = r := by rw [hE] at hE_len; simp at hE_len; exact hE_len
          have he0_mem : e0 ∈ l.drop (l.length - r) := by rw [hE]; simp
          have he0' := hsuff ▸ he0_mem; simp only [List.mem_filter, beq_iff_eq] at he0'
          have hx' := hpref ▸ hx; simp only [List.mem_filter, beq_iff_eq] at hx'
          have hgt := hP.2.2 x hx'.1 hx'.2 e0 he0'.1 he0'.2
          omega
      · have ⟨ho, hge⟩ := ho1 x hx; exact ⟨ho, by omega⟩
  · intro u hu
    rw [mem_oddPartsGeLen] at hu
    obtain ⟨⟨hp, _, hsum⟩, hlen, hodd⟩ := hu
    have htd := List.take_append_drop (u.length - r) u
    have hpw_split := List.pairwise_append.mp (htd.symm ▸ hp)
    have hD_len : (u.drop (u.length - r)).length = r := by simp; omega
    have hD_odd : ∀ x ∈ u.drop (u.length - r), x % 2 = 1 ∧ x ≥ 1 + 2 * (u.drop (u.length - r)).length := by
      intro x hx; rw [hD_len]; have ⟨ho, hge⟩ := hodd x (List.mem_of_mem_drop hx); exact ⟨ho, by omega⟩
    have ⟨hp1, he1, hs1, hgt1, _⟩ := subStairAsc_props 1 (by decide) hpw_split.2.1 hD_odd
    rw [hD_len] at hs1
    have hO_odd : ∀ x ∈ u.take (u.length - r), x % 2 = 1 ∧ x ≥ 1 := by
      intro x hx; have ⟨ho, hge⟩ := hodd x (List.mem_of_mem_take hx); exact ⟨ho, by omega⟩
    have hfilt_ev : (g u).filter (fun x => x % 2 == 0) = subStairAsc 1 (u.drop (u.length - r)) := by
      dsimp only [g]; rw [List.filter_append]
      have h1 : (u.take (u.length - r)).filter (fun x => x % 2 == 0) = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by simp; have := (hO_odd x hx).1; omega)
      have h2 : (subStairAsc 1 (u.drop (u.length - r))).filter (fun x => x % 2 == 0) =
          subStairAsc 1 (u.drop (u.length - r)) :=
        List.filter_eq_self.mpr (fun x hx => by simp [(he1 x hx).1])
      rw [h1, h2, List.nil_append]
    rw [List.mem_filter, mem_P_ed_ou_BW_list, decide_eq_true_eq]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · dsimp only [g]; rw [List.pairwise_append]
      refine ⟨hpw_split.1, hp1.imp (fun {a b} h => Nat.le_of_lt h), ?_⟩
      intro o ho e he
      have h := hgt1 o (fun x hx => hpw_split.2.2 o ho x hx) e he
      omega
    · intro x hx; dsimp only [g] at hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact (hO_odd x hx).2
      · have := (he1 x hx).2; omega
    · dsimp only [g]; rw [List.sum_append]
      have hsumu : (u.take (u.length - r)).sum + (u.drop (u.length - r)).sum = n + r * r := by
        rw [← List.sum_append, List.take_append_drop, hsum]
      have hmul : r * (1 + r - 1) = r * r := by congr 1; omega
      rw [hmul] at hs1; omega
    · rw [hfilt_ev]; exact hp1
    · intro o ho hodd_o e he hev
      dsimp only [g] at ho he; rw [List.mem_append] at ho he
      have ho_in : o ∈ u.take (u.length - r) := by
        rcases ho with h | h; exact h; have := (he1 o h).1; omega
      have he_in : e ∈ subStairAsc 1 (u.drop (u.length - r)) := by
        rcases he with h | h; have := (hO_odd e h).1; omega; exact h
      have h := hgt1 o (fun x hx => hpw_split.2.2 o ho_in x hx) e he_in
      omega
    · rw [hfilt_ev, length_subStairAsc, hD_len]
  · intro l hl
    rw [List.mem_filter, mem_P_ed_ou_BW_list, decide_eq_true_eq] at hl
    obtain ⟨hP, hlen⟩ := hl
    have ⟨_, hsuff⟩ := split_P_ed_ou_BW hP
    rw [hlen] at hsuff
    have hE_pw : (l.drop (l.length - r)).Pairwise (· > ·) := hsuff ▸ hP.2.1
    have hE_ev : ∀ x ∈ l.drop (l.length - r), x % 2 = 0 ∧ x ≥ 2 := by
      intro x hx; rw [hsuff] at hx; simp only [List.mem_filter, beq_iff_eq] at hx
      have := hP.1.2.1 x hx.1; omega
    have hE_len : (l.drop (l.length - r)).length = r := by rw [hsuff]; exact hlen
    have hle_len : r ≤ l.length := by rw [← hlen]; exact List.length_filter_le _ _
    have hlen_f : (f l).length = l.length := by
      dsimp only [f]; rw [List.length_append, length_addStairAsc, hE_len]; simp; omega
    have hlen_pref : (l.take (l.length - r)).length = l.length - r := by simp
    dsimp only [f, g]
    rw [hlen_f, List.take_left' hlen_pref, List.drop_left' hlen_pref]
    rw [(addStairAsc_props 1 (by decide) hE_pw hE_ev).2.2.2.2, List.take_append_drop]
  · intro u hu
    rw [mem_oddPartsGeLen] at hu
    obtain ⟨⟨hp, _, _⟩, hlen, hodd⟩ := hu
    have htd := List.take_append_drop (u.length - r) u
    have hpw_split := List.pairwise_append.mp (htd.symm ▸ hp)
    have hD_len : (u.drop (u.length - r)).length = r := by simp; omega
    have hD_odd : ∀ x ∈ u.drop (u.length - r), x % 2 = 1 ∧ x ≥ 1 + 2 * (u.drop (u.length - r)).length := by
      intro x hx; rw [hD_len]; have ⟨ho, hge⟩ := hodd x (List.mem_of_mem_drop hx); exact ⟨ho, by omega⟩
    have hlen_g : (g u).length = u.length := by
      dsimp only [g]; rw [List.length_append, length_subStairAsc, hD_len]; simp; omega
    have hlen_pref : (u.take (u.length - r)).length = u.length - r := by simp
    dsimp only [f, g]
    rw [hlen_g, List.take_left' hlen_pref, List.drop_left' hlen_pref]
    rw [(subStairAsc_props 1 (by decide) hpw_split.2.1 hD_odd).2.2.2.2, List.take_append_drop]

/-! ## Master equivalence (Lemmas B1 + B2 combined) -/

theorem BW_counts_eq (n : Nat) (hn : n ≥ 6) :
    (P_ou_ed_BW_list n).length =
      (oddParts n 1).length + (oddParts (n - 1) 1).length +
      sumRange (n + 1) (fun r => if r ≥ 2 then A_eq_sum r n else 0) ∧
    (P_ed_ou_BW_list n).length =
      (oddParts n 1).length + po3_sum (n + 1) +
      sumRange (n + 1) (fun r => if r ≥ 2 then Y_eq_sum r n else 0) := by
  have hboundA : ∀ l ∈ P_ou_ed_BW_list n, (l.filter (fun x => x % 2 == 0)).length < n + 1 := by
    intro l hl; rw [mem_P_ou_ed_BW_list] at hl
    have h1 := List.length_filter_le (fun x => x % 2 == 0) l
    have h2 := length_le_sum_of_pos hl.1.2.1
    rw [hl.1.2.2] at h2; omega
  have hboundB : ∀ l ∈ P_ed_ou_BW_list n, (l.filter (fun x => x % 2 == 0)).length < n + 1 := by
    intro l hl; rw [mem_P_ed_ou_BW_list] at hl
    have h1 := List.length_filter_le (fun x => x % 2 == 0) l
    have h2 := length_le_sum_of_pos hl.1.2.1
    rw [hl.1.2.2] at h2; omega
  have hA0 : ((P_ou_ed_BW_list n).filter (fun l => decide ((l.filter (fun x => x % 2 == 0)).length = 0))).length =
      (oddParts n 1).length := by
    apply length_eq_of_nodup_equiv ((nodup_P_ou_ed_BW_list n).filter _) (nodup_oddParts n 1)
    intro l
    rw [List.mem_filter, mem_P_ou_ed_BW_list, mem_oddParts, decide_eq_true_eq, List.length_eq_zero_iff,
      List.filter_eq_nil_iff]
    constructor
    · rintro ⟨⟨h1, _, _⟩, hno⟩
      exact ⟨h1, fun x hx => ⟨by have := hno x hx; simp at this; omega, h1.2.1 x hx⟩⟩
    · rintro ⟨h1, hodd⟩
      refine ⟨⟨h1, ?_, ?_⟩, fun x hx => by simp; have := (hodd x hx).1; omega⟩
      · have hnil : l.filter (fun x => x % 2 == 0) = [] :=
          List.filter_eq_nil_iff.mpr (fun x hx => by simp; have := (hodd x hx).1; omega)
        rw [hnil]; simp
      · intro e he hev; have := (hodd e he).1; omega
  have hB0 : ((P_ed_ou_BW_list n).filter (fun l => decide ((l.filter (fun x => x % 2 == 0)).length = 0))).length =
      (oddParts n 1).length := by
    apply length_eq_of_nodup_equiv ((nodup_P_ed_ou_BW_list n).filter _) (nodup_oddParts n 1)
    intro l
    rw [List.mem_filter, mem_P_ed_ou_BW_list, mem_oddParts, decide_eq_true_eq, List.length_eq_zero_iff,
      List.filter_eq_nil_iff]
    constructor
    · rintro ⟨⟨h1, _, _⟩, hno⟩
      exact ⟨h1, fun x hx => ⟨by have := hno x hx; simp at this; omega, h1.2.1 x hx⟩⟩
    · rintro ⟨h1, hodd⟩
      refine ⟨⟨h1, ?_, ?_⟩, fun x hx => by simp; have := (hodd x hx).1; omega⟩
      · have hnil : l.filter (fun x => x % 2 == 0) = [] :=
          List.filter_eq_nil_iff.mpr (fun x hx => by simp; have := (hodd x hx).1; omega)
        rw [hnil]; simp
      · intro o _ _ e he hev; have := (hodd e he).1; omega
  have hA1 : A_eq_sum 1 n = (oddParts (n - 1) 1).length := by
    rw [← oddPartsGeLen_A_eq_sum 1 n (by omega) (by omega)]
    apply length_eq_of_nodup_equiv (nodup_oddPartsGeLen (n - 1 * 1) 1 1) (nodup_oddParts (n - 1) 1)
    intro l; rw [mem_oddPartsGeLen, mem_oddParts]
    constructor
    · rintro ⟨h1, _, h2⟩; exact ⟨by simpa using h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa using h1, ?_, h2⟩
      cases l with
      | nil => have := h1.2.2; simp at this; omega
      | cons _ _ => simp
  have hY1 : Y_eq_sum 1 n = po3_sum (n + 1) := by
    rw [← oddPartsGeLen_Y_eq_sum 1 n (by omega), ← oddParts_3_eq_po3_sum (n + 1) (by omega)]
    apply length_eq_of_nodup_equiv (nodup_oddPartsGeLen (n + 1 * 1) (2 * 1 + 1) 1) (nodup_oddParts (n + 1) 3)
    intro l; rw [mem_oddPartsGeLen, mem_oddParts]
    constructor
    · rintro ⟨h1, _, h2⟩; exact ⟨by simpa using h1, by simpa using h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa using h1, ?_, by simpa using h2⟩
      cases l with
      | nil => have := h1.2.2; simp at this
      | cons _ _ => simp
  constructor
  · rw [length_eq_sumRange_filter (P_ou_ed_BW_list n) (fun l => (l.filter (fun x => x % 2 == 0)).length) (n + 1) hboundA]
    rw [sumRange_split_head (n + 1) 2 (by omega)]
    have hhead : sumRange 2 (fun k => ((P_ou_ed_BW_list n).filter (fun x => decide ((x.filter (fun x => x % 2 == 0)).length = k))).length) =
        (oddParts n 1).length + (oddParts (n - 1) 1).length := by
      simp only [sumRange_succ, sumRange_zero, Nat.zero_add, hA0, A_eq_r_count 1 n (by omega), hA1]
    rw [hhead]
    congr 1
    unfold sumRange
    have : ∀ L : List Nat, ((L.filter (fun r => decide (2 ≤ r))).map
          (fun r => ((P_ou_ed_BW_list n).filter (fun l => decide ((l.filter (fun x => x % 2 == 0)).length = r))).length)).sum =
        (L.map (fun r => if r ≥ 2 then A_eq_sum r n else 0)).sum := by
      intro L; induction L with
      | nil => simp
      | cons a t ih =>
        by_cases h2 : 2 ≤ a
        · simp [h2, A_eq_r_count a n (by omega), ih]
        · simp [h2, ih]
    exact this (List.range (n + 1))
  · rw [length_eq_sumRange_filter (P_ed_ou_BW_list n) (fun l => (l.filter (fun x => x % 2 == 0)).length) (n + 1) hboundB]
    rw [sumRange_split_head (n + 1) 2 (by omega)]
    have hhead : sumRange 2 (fun k => ((P_ed_ou_BW_list n).filter (fun x => decide ((x.filter (fun x => x % 2 == 0)).length = k))).length) =
        (oddParts n 1).length + po3_sum (n + 1) := by
      simp only [sumRange_succ, sumRange_zero, Nat.zero_add, hB0, Y_eq_r_count 1 n (by omega), hY1]
    rw [hhead]
    congr 1
    unfold sumRange
    have : ∀ L : List Nat, ((L.filter (fun r => decide (2 ≤ r))).map
          (fun r => ((P_ed_ou_BW_list n).filter (fun l => decide ((l.filter (fun x => x % 2 == 0)).length = r))).length)).sum =
        (L.map (fun r => if r ≥ 2 then Y_eq_sum r n else 0)).sum := by
      intro L; induction L with
      | nil => simp
      | cons a t ih =>
        by_cases h2 : 2 ≤ a
        · simp [h2, Y_eq_r_count a n (by omega), ih]
        · simp [h2, ih]
    exact this (List.range (n + 1))

theorem BW_ineq_iff_sum_ineq (n : Nat) (hn : n ≥ 6) :
    (P_ou_ed_BW_list n).length > 2 * (P_ed_ou_BW_list n).length ↔
    sumRange (n + 1) (fun r => if r ≥ 2 then A_eq_sum r n else 0) >
    2 * sumRange (n + 1) (fun r => if r ≥ 2 then Y_eq_sum r n else 0) + po3_sum n + 2 * po3_sum (n + 1) := by
  have ⟨hA, hB⟩ := BW_counts_eq n hn
  have hpo := oddParts_1_split n (by omega)
  have hpo3 := oddParts_3_eq_po3_sum n hn
  omega

end Conj10_3b
