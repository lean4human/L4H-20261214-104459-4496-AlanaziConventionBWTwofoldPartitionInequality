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

/-!
# Ferrers Conjugation and Odd-Part Length Counting (Pure Lean 4)

Proves:
1. Ferrers conjugation `conjPart` is a bijection between partitions of `N` with length `≤ k`
   and partitions of `N` with all parts `≤ k` (`partsLE N k`), hence their counts equal `p_le k N`.
2. Odd partitions of `m` with exact length `k` and all parts `≥ c` (for odd `c ≥ 1`) have count
   `p_le k ((m - c * k) / 2)` when `c * k ≤ m` and `(m - c * k) % 2 = 0`, and `0` otherwise.
-/

namespace Conj10_3b

/-! ## Ferrers conjugation -/

/-- Conjugate (transpose) of a weakly decreasing list of positive naturals. -/
def conjPart (l : List Nat) : List Nat :=
  match l with
  | [] => []
  | a :: _ => (List.range a).map (fun i => (l.filter (fun x => decide (i < x))).length)

theorem length_filter_gt_mono {l : List Nat} {i j : Nat} (hij : i ≤ j) :
    (l.filter (fun x => decide (j < x))).length ≤ (l.filter (fun x => decide (i < x))).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases hj : j < a
    · have hi : i < a := by omega
      simp [hj, hi]; omega
    · by_cases hi : i < a <;> simp [hj, hi] <;> omega

theorem pairwise_conjPart (l : List Nat) : (conjPart l).Pairwise (· ≥ ·) := by
  cases l with
  | nil => simp [conjPart]
  | cons a t =>
    unfold conjPart
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun {i j} hij => length_filter_gt_mono (Nat.le_of_lt hij))

theorem mem_conjPart_bounds {l : List Nat} (hp : l.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ l, x ≥ 1) :
    ∀ y ∈ conjPart l, 1 ≤ y ∧ y ≤ l.length := by
  cases l with
  | nil => simp [conjPart]
  | cons a t =>
    intro y hy
    simp only [conjPart, List.mem_map, List.mem_range] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    constructor
    · simp only [List.filter_cons, decide_eq_true_eq, hi, ↓reduceIte, List.length_cons]
      omega
    · exact List.length_filter_le _ _

/-- Helper: `∑_{i < M} (l.filter (i < ·)).length = l.sum` whenever all elements of `l` are `≤ M`. -/
theorem sum_filter_gt_eq_sum (M : Nat) (l : List Nat) (hM : ∀ x ∈ l, x ≤ M) :
    ((List.range M).map (fun i => (l.filter (fun x => decide (i < x))).length)).sum = l.sum := by
  induction l with
  | nil =>
    have : ∀ K, ((List.range K).map (fun _ : Nat => 0)).sum = 0 := by
      intro K; induction K with
      | zero => simp
      | succ K ih => rw [List.range_succ, List.map_append, List.sum_append]; simp [ih]
    exact this M
  | cons a t ih =>
    have ha : a ≤ M := hM a (by simp)
    have ht := ih (fun x hx => hM x (by simp [hx]))
    have hsplit : ∀ K, ((List.range K).map (fun i => ((a :: t).filter (fun x => decide (i < x))).length)).sum =
        min a K + ((List.range K).map (fun i => (t.filter (fun x => decide (i < x))).length)).sum := by
      intro K
      induction K with
      | zero => simp
      | succ K ihK =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        by_cases hKa : K < a
        · simp [hKa, ihK]; omega
        · simp [hKa, ihK]; omega
    rw [hsplit M, ht, List.sum_cons]
    omega

theorem sum_conjPart {l : List Nat} (hp : l.Pairwise (· ≥ ·)) : (conjPart l).sum = l.sum := by
  cases l with
  | nil => simp [conjPart]
  | cons a t =>
    unfold conjPart
    apply sum_filter_gt_eq_sum a (a :: t)
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp hp).1 x hx

/-- For a weakly decreasing list `l`, `(l.filter (i < ·)).length > j` iff `j < l.length` and `l[j] > i`. -/
theorem filter_gt_length_iff {l : List Nat} (hp : l.Pairwise (· ≥ ·)) (i j : Nat) :
    j < (l.filter (fun x => decide (i < x))).length ↔ ∃ (h : j < l.length), i < l[j] := by
  induction l generalizing j with
  | nil => simp
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.pairwise_cons.mp hp
    by_cases hia : i < a
    · simp only [List.filter_cons, decide_eq_true_eq, hia, ↓reduceIte, List.length_cons]
      cases j with
      | zero => simp [hia]
      | succ j' =>
        simp only [Nat.succ_lt_succ_iff, List.getElem_cons_succ]
        exact ih ht j'
    · simp only [List.filter_cons, decide_eq_true_eq, hia, ↓reduceIte]
      have hnil : t.filter (fun x => decide (i < x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; have := ha x hx; simp; omega
      rw [hnil]
      simp only [List.length_nil, Nat.not_lt_zero, false_iff, not_exists]
      intro h hlt
      cases j with
      | zero => simp at hlt; omega
      | succ j' =>
        have hmem : t[j']'(Nat.lt_of_succ_lt_succ h) ∈ t := List.getElem_mem _
        have := ha _ hmem
        simp only [List.getElem_cons_succ] at hlt; omega

/-- Helper: count of `i < a` satisfying `j < (l.filter (i < ·)).length` is `l[j]` (for `j < l.length`). -/
theorem filter_range_lt_length (a b : Nat) (hba : b ≤ a) :
    ((List.range a).filter (fun i => decide (i < b))).length = b := by
  induction a with
  | zero => simp; omega
  | succ a ih =>
    by_cases h : b ≤ a
    · rw [List.range_succ, List.filter_append, List.length_append]
      have hnot : ¬ (a < b) := by omega
      simp [hnot, ih h]
    · have hba' : b = a + 1 := by omega
      subst hba'
      have hall : (List.range (a + 1)).filter (fun i => decide (i < a + 1)) = List.range (a + 1) :=
        List.filter_eq_self.mpr (fun i hi => by simp only [List.mem_range] at hi; simp [hi])
      rw [hall, List.length_range]

theorem conjPart_involutive {l : List Nat} (hp : l.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ l, x ≥ 1) :
    conjPart (conjPart l) = l := by
  cases l with
  | nil => simp [conjPart]
  | cons a t =>
    have ha1 : a ≥ 1 := hpos a (by simp)
    have hhead : (conjPart (a :: t)).head? = some ((a :: t).length) := by
      cases a with
      | zero => omega
      | succ a' =>
        dsimp only [conjPart]
        rw [List.range_succ_eq_map, List.map_cons]
        simp only [List.head?_cons]
        congr 1
        have hall : ((a' + 1) :: t).filter (fun x => decide (0 < x)) = (a' + 1) :: t :=
          List.filter_eq_self.mpr (fun x hx => by simp; have := hpos x hx; omega)
        rw [hall]
    have hconj_cons : ∃ rest, conjPart (a :: t) = (a :: t).length :: rest := by
      cases hc : conjPart (a :: t) with
      | nil => rw [hc] at hhead; simp at hhead
      | cons b rest => rw [hc] at hhead; simp at hhead; subst hhead; exact ⟨rest, rfl⟩
    obtain ⟨rest, hrest⟩ := hconj_cons
    have hstep : conjPart (conjPart (a :: t)) =
        (List.range (a :: t).length).map (fun j => ((conjPart (a :: t)).filter (fun x => decide (j < x))).length) := by
      calc conjPart (conjPart (a :: t))
          = conjPart ((a :: t).length :: rest) := by rw [hrest]
        _ = (List.range (a :: t).length).map (fun j => (((a :: t).length :: rest).filter (fun x => decide (j < x))).length) := rfl
        _ = (List.range (a :: t).length).map (fun j => ((conjPart (a :: t)).filter (fun x => decide (j < x))).length) := by rw [← hrest]
    rw [hstep]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      simp only [conjPart, List.filter_map, List.length_map]
      have hpred : (fun i => decide (j < ((a :: t).filter (fun x => decide (i < x))).length)) =
                   (fun i => decide (i < (a :: t)[j]'hj2)) := by
        funext i
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        rw [filter_gt_length_iff hp i j]
        constructor
        · rintro ⟨_, hlt⟩; exact hlt
        · intro hlt; exact ⟨hj2, hlt⟩
      change ((List.range a).filter (fun i => decide (j < ((a :: t).filter (fun x => decide (i < x))).length))).length = _
      rw [hpred]
      apply filter_range_lt_length
      cases j with
      | zero => simp
      | succ j' =>
        have hmem : t[j']'(Nat.lt_of_succ_lt_succ hj2) ∈ t := List.getElem_mem _
        exact (List.pairwise_cons.mp hp).1 _ hmem

/-- Partitions of `N` with length `≤ k` have exact count `p_le k N`. -/
theorem length_partitions_len_le (N k : Nat) :
    ((allPartitions N).filter (fun l => decide (l.length ≤ k))).length = p_le k N := by
  unfold p_le
  apply length_eq_of_bij conjPart conjPart
    ((nodup_allPartitions N).filter _) (nodup_partsLE N k)
  · intro l hl
    rw [List.mem_filter, mem_allPartitions, decide_eq_true_eq] at hl
    obtain ⟨⟨hp, hpos, hsum⟩, hlen⟩ := hl
    rw [mem_partsLE]
    refine ⟨pairwise_conjPart l, ?_, sum_conjPart hp ▸ hsum⟩
    intro y hy
    have ⟨h1, h2⟩ := mem_conjPart_bounds hp hpos y hy
    exact ⟨h1, Nat.le_trans h2 hlen⟩
  · intro l hl
    rw [mem_partsLE] at hl
    obtain ⟨hp, hb, hsum⟩ := hl
    rw [List.mem_filter, mem_allPartitions, decide_eq_true_eq]
    refine ⟨⟨pairwise_conjPart l, fun y hy => (mem_conjPart_bounds hp (fun x hx => (hb x hx).1) y hy).1,
      sum_conjPart hp ▸ hsum⟩, ?_⟩
    cases l with
    | nil => simp [conjPart]
    | cons a t =>
      simp only [conjPart, List.length_map, List.length_range]
      exact (hb a (by simp)).2
  · intro l hl
    rw [List.mem_filter, mem_allPartitions] at hl
    exact conjPart_involutive hl.1.1 hl.1.2.1
  · intro l hl
    rw [mem_partsLE] at hl
    exact conjPart_involutive hl.1 (fun x hx => (hl.2.1 x hx).1)

/-! ## Odd partitions of `m` with exact length `k` and all parts `≥ c` -/

/-- `oddPartsExactLen m c k`: partitions of `m` into `k` odd parts, all `≥ c`. -/
def oddPartsExactLen (m c k : Nat) : List (List Nat) :=
  (allPartitions m).filter (fun l =>
    decide (l.length = k ∧ ∀ x ∈ l, x % 2 = 1 ∧ c ≤ x))

theorem mem_oddPartsExactLen (m c k : Nat) (l : List Nat) :
    l ∈ oddPartsExactLen m c k ↔
    IsPartition m l ∧ l.length = k ∧ ∀ x ∈ l, x % 2 = 1 ∧ c ≤ x := by
  unfold oddPartsExactLen
  rw [List.mem_filter, mem_allPartitions, decide_eq_true_eq]

theorem nodup_oddPartsExactLen (m c k : Nat) : (oddPartsExactLen m c k).Nodup :=
  (nodup_allPartitions m).filter _

theorem oddPartsExactLen_length (m c k : Nat) (hc_odd : c % 2 = 1) :
    (oddPartsExactLen m c k).length =
    if c * k ≤ m ∧ (m - c * k) % 2 = 0 then p_le k ((m - c * k) / 2) else 0 := by
  split
  · rename_i hcond
    obtain ⟨hle, hev⟩ := hcond
    let N := (m - c * k) / 2
    rw [← length_partitions_len_le N k]
    -- Bijection: l (length k, odd parts ≥ c) ↔ strip zeros from (l.map (fun x => (x - c) / 2))
    let f : List Nat → List Nat := fun l => (l.map (fun x => (x - c) / 2)).filter (fun y => decide (y ≥ 1))
    let g : List Nat → List Nat := fun u => (u.map (fun y => c + 2 * y)) ++ List.replicate (k - u.length) c
    apply length_eq_of_bij f g (nodup_oddPartsExactLen m c k) ((nodup_allPartitions N).filter _)
    · intro l hl
      rw [mem_oddPartsExactLen] at hl
      obtain ⟨⟨hp, _, hsum⟩, hlen, hodd⟩ := hl
      rw [List.mem_filter, mem_allPartitions, decide_eq_true_eq]
      have hf_pw : (f l).Pairwise (· ≥ ·) := by
        apply List.Pairwise.filter
        rw [List.pairwise_map]
        exact hp.imp (fun {a b} hab => Nat.div_le_div_right (Nat.sub_le_sub_right hab c))
      have hf_pos : ∀ y ∈ f l, y ≥ 1 := by
        intro y hy; simp only [f, List.mem_filter, decide_eq_true_eq] at hy; exact hy.2
      have hf_sum : (f l).sum = N := by
        have hsum_drop0 : ∀ u : List Nat, (u.filter (fun y => decide (y ≥ 1))).sum = u.sum := by
          intro u; induction u with
          | nil => simp
          | cons a t ih =>
            by_cases h1 : a ≥ 1
            · simp [h1, ih]
            · have ha0 : a = 0 := by omega
              subst ha0; simp [ih]
        have h2sum_gen : ∀ v : List Nat, (∀ x ∈ v, x % 2 = 1 ∧ c ≤ x) →
            2 * (v.map (fun x => (x - c) / 2)).sum + c * v.length = v.sum := by
          intro v hv
          induction v with
          | nil => simp
          | cons a t ih =>
            have ⟨ha_odd, ha_ge⟩ := hv a (by simp)
            have iht := ih (fun x hx => hv x (by simp [hx]))
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 : 2 * ((a - c) / 2) + c = a := by omega
            have h2 : c * (t.length + 1) = c * t.length + c := by rw [Nat.mul_add, Nat.mul_one]
            have h3 : 2 * ((a - c) / 2 + (t.map (fun x => (x - c) / 2)).sum) =
                2 * ((a - c) / 2) + 2 * (t.map (fun x => (x - c) / 2)).sum := Nat.mul_add _ _ _
            omega
        have h2sum := h2sum_gen l hodd
        unfold f
        rw [hsum_drop0]
        rw [hsum, hlen] at h2sum
        omega
      have hf_len : (f l).length ≤ k := by
        have h1 := List.length_filter_le (fun y => decide (y ≥ 1)) (l.map (fun x => (x - c) / 2))
        simp [hlen] at h1; exact h1
      exact ⟨⟨hf_pw, hf_pos, hf_sum⟩, hf_len⟩
    · intro u hu
      rw [List.mem_filter, mem_allPartitions, decide_eq_true_eq] at hu
      obtain ⟨⟨hp, hpos, hsum⟩, hlen⟩ := hu
      rw [mem_oddPartsExactLen]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨?_, List.pairwise_replicate.mpr (Or.inr (Nat.le_refl c)), ?_⟩
        · rw [List.pairwise_map]; exact hp.imp (fun {a b} hab => by omega)
        · intro a ha b hb
          have hb' := List.eq_of_mem_replicate hb; subst hb'
          rcases List.mem_map.mp ha with ⟨y, _, rfl⟩; omega
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; omega
        · have := List.eq_of_mem_replicate hx; subst this; omega
      · rw [List.sum_append, sum_replicate_nat]
        have hmap_sum : ∀ v : List Nat, (v.map (fun y => c + 2 * y)).sum = c * v.length + 2 * v.sum := by
          intro v; induction v with
          | nil => simp
          | cons a t ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
            have : c * (t.length + 1) = c * t.length + c := by rw [Nat.mul_add, Nat.mul_one]
            omega
        rw [hmap_sum, hsum]
        have hcomm : (k - u.length) * c = c * (k - u.length) := Nat.mul_comm _ _
        have hsum_c : c * u.length + c * (k - u.length) = c * k := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hlen]
        omega
      · simp [g]; omega
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; omega
        · have := List.eq_of_mem_replicate hx; subst this; omega
    · intro l hl
      rw [mem_oddPartsExactLen] at hl
      obtain ⟨⟨hp, _, _⟩, hlen, hodd⟩ := hl
      -- Every element of l is either > c (gives y ≥ 1) or = c (gives y = 0), and since l is weakly decreasing,
      -- the > c elements form a prefix and the = c elements form a suffix!
      have hsplit_eq : ∀ v : List Nat, v.Pairwise (· ≥ ·) → (∀ x ∈ v, x % 2 = 1 ∧ c ≤ x) →
          ((v.map (fun x => (x - c) / 2)).filter (fun y => decide (y ≥ 1))).map (fun y => c + 2 * y) ++
          List.replicate (v.length - ((v.map (fun x => (x - c) / 2)).filter (fun y => decide (y ≥ 1))).length) c = v := by
        intro v hv hvodd
        induction v with
        | nil => simp
        | cons a t ih =>
          have ⟨ha, ht⟩ := List.pairwise_cons.mp hv
          have ⟨ha_odd, ha_ge⟩ := hvodd a (by simp)
          have iht := ih ht (fun x hx => hvodd x (by simp [hx]))
          by_cases hgt : (a - c) / 2 ≥ 1
          · simp only [List.map_cons, List.filter_cons, decide_eq_true_eq, hgt, ↓reduceIte,
              List.length_cons, Nat.succ_sub_succ_eq_sub, List.cons_append]
            have ha_eq : c + 2 * ((a - c) / 2) = a := by omega
            rw [ha_eq, iht]
          · have hac : a = c := by omega
            have hall_c : ∀ x ∈ t, x = c := by
              intro x hx; have := ha x hx; have := (hvodd x (by simp [hx])).2; omega
            have hfilt_nil : (t.map (fun x => (x - c) / 2)).filter (fun y => decide (y ≥ 1)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
              rw [hall_c x hx]; simp
            have ht_rep : ∀ w : List Nat, (∀ x ∈ w, x = c) → w = List.replicate w.length c := by
              intro w hw
              induction w with
              | nil => simp
              | cons b u ihu =>
                rw [List.length_cons, List.replicate_succ]
                congr 1
                · exact hw b (by simp)
                · exact ihu (fun x hx => hw x (by simp [hx]))
            simp only [List.map_cons, List.filter_cons, decide_eq_true_eq, hgt, ↓reduceIte,
              hfilt_nil, List.map_nil, List.nil_append, List.length_nil, Nat.sub_zero,
              List.length_cons, List.replicate_succ]
            congr 1
            · exact hac.symm
            · exact (ht_rep t hall_c).symm
      dsimp only [f, g]
      rw [← hlen]
      exact hsplit_eq l hp hodd
    · intro u hu
      rw [List.mem_filter, mem_allPartitions, decide_eq_true_eq] at hu
      obtain ⟨⟨_, hpos, _⟩, _⟩ := hu
      dsimp only [f, g]
      rw [List.map_append, List.filter_append]
      have h1 : ((u.map (fun y => c + 2 * y)).map (fun x => (x - c) / 2)).filter (fun y => decide (y ≥ 1)) = u := by
        rw [List.map_map]
        have hmap : ∀ v : List Nat, v.map ((fun x => (x - c) / 2) ∘ (fun y => c + 2 * y)) = v := by
          intro v; induction v with
          | nil => rfl
          | cons a t ih =>
            simp only [List.map_cons, Function.comp_apply, ih]
            congr 1; omega
        rw [hmap u]
        exact List.filter_eq_self.mpr (fun y hy => by simp; exact hpos y hy)
      have h2 : ((List.replicate (k - u.length) c).map (fun x => (x - c) / 2)).filter (fun y => decide (y ≥ 1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        rw [List.eq_of_mem_replicate hx]; simp
      rw [h1, h2, List.append_nil]
  · rename_i hnot
    rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    intro l hl
    rw [mem_oddPartsExactLen] at hl
    obtain ⟨⟨_, _, hsum⟩, hlen, hodd⟩ := hl
    have hge_and_ev_gen : ∀ v : List Nat, (∀ x ∈ v, x % 2 = 1 ∧ c ≤ x) →
        c * v.length ≤ v.sum ∧ (v.sum - c * v.length) % 2 = 0 := by
      intro v hv
      induction v with
      | nil => simp
      | cons a t ih =>
        have ⟨ha_odd, ha_ge⟩ := hv a (by simp)
        have ⟨h1, h2⟩ := ih (fun x hx => hv x (by simp [hx]))
        simp only [List.length_cons, List.sum_cons]
        have : c * (t.length + 1) = c * t.length + c := by rw [Nat.mul_add, Nat.mul_one]
        omega
    have hge_and_ev := hge_and_ev_gen l hodd
    rw [hsum, hlen] at hge_and_ev
    exact hnot hge_and_ev

end Conj10_3b
