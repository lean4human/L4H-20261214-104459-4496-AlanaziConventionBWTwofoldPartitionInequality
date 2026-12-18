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

/-!
# Definitions for Conjecture 10.3(b) (Convention BW of arXiv:2611.38934v1)

Partitions are represented as weakly decreasing lists of positive naturals.
Everything uses only Lean 4 core (no Mathlib).
-/

namespace Conj10_3b

/-- `l` is a partition of `n`: weakly decreasing, all parts `≥ 1`, and sum `n`. -/
def IsPartition (n : Nat) (l : List Nat) : Prop :=
  l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, x ≥ 1) ∧ l.sum = n

/-- `P_ou^ed,(BW)(n)`: partitions of `n` with unrestricted odd parts, distinct even parts,
and every even part strictly larger than every odd part (pure-odd and pure-even allowed). -/
def IsP_ou_ed_BW (n : Nat) (l : List Nat) : Prop :=
  IsPartition n l ∧
  (l.filter (fun x => x % 2 == 0)).Pairwise (· > ·) ∧
  (∀ e ∈ l, e % 2 = 0 → ∀ o ∈ l, o % 2 = 1 → e > o)

/-- `P_ed^ou,(BW)(n)`: partitions of `n` with distinct even parts, unrestricted odd parts,
and every odd part strictly larger than every even part (pure-odd and pure-even allowed). -/
def IsP_ed_ou_BW (n : Nat) (l : List Nat) : Prop :=
  IsPartition n l ∧
  (l.filter (fun x => x % 2 == 0)).Pairwise (· > ·) ∧
  (∀ o ∈ l, o % 2 = 1 → ∀ e ∈ l, e % 2 = 0 → o > e)

instance (n : Nat) : DecidablePred (IsPartition n) := fun l => by
  unfold IsPartition; infer_instance

instance (n : Nat) : DecidablePred (IsP_ou_ed_BW n) := fun l => by
  unfold IsP_ou_ed_BW; infer_instance

instance (n : Nat) : DecidablePred (IsP_ed_ou_BW n) := fun l => by
  unfold IsP_ed_ou_BW; infer_instance

/-- `partsLE n k`: all partitions of `n` whose parts are all `≤ k`. -/
def partsLE : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, k => (List.range (min k (n + 1))).flatMap
      (fun i => (partsLE (n - i) (i + 1)).map (fun l => (i + 1) :: l))
termination_by n => n
decreasing_by omega

/-- All partitions of `n`. -/
def allPartitions (n : Nat) : List (List Nat) := partsLE n n

/-- Finite `Nodup` list of all elements of `P_ou^ed,(BW)(n)`. -/
def P_ou_ed_BW_list (n : Nat) : List (List Nat) :=
  (allPartitions n).filter (fun l => decide (IsP_ou_ed_BW n l))

/-- Finite `Nodup` list of all elements of `P_ed^ou,(BW)(n)`. -/
def P_ed_ou_BW_list (n : Nat) : List (List Nat) :=
  (allPartitions n).filter (fun l => decide (IsP_ed_ou_BW n l))

/-- `p_le k m`: number of partitions of `m` into parts `≤ k` (equivalently, `≤ k` parts). -/
def p_le (k m : Nat) : Nat := (partsLE m k).length

/-! ## Correctness of `partsLE` and `allPartitions` -/

theorem mem_partsLE (n k : Nat) (l : List Nat) :
    l ∈ partsLE n k ↔ l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 1 ≤ x ∧ x ≤ k) ∧ l.sum = n := by
  induction n using Nat.strongRecOn generalizing k l with
  | _ n ih =>
    cases n with
    | zero =>
      rw [partsLE]
      constructor
      · intro h; simp at h; subst h; simp
      · rintro ⟨-, h1, h2⟩
        cases l with
        | nil => simp
        | cons a t => have := h1 a (by simp); simp at h2; omega
    | succ n =>
      rw [partsLE]
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨i, hi, l', hl', rfl⟩
        rw [ih (n - i) (by omega)] at hl'
        obtain ⟨h1, h2, h3⟩ := hl'
        refine ⟨List.pairwise_cons.2 ⟨fun x hx => (h2 x hx).2, h1⟩, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · have := h2 x hx; omega
        · simp; omega
      · rintro ⟨h1, h2, h3⟩
        cases l with
        | nil => simp at h3
        | cons a t =>
          have ha := h2 a (by simp)
          simp only [List.sum_cons] at h3
          refine ⟨a - 1, by omega, t, ?_, by congr 1; omega⟩
          rw [ih (n - (a - 1)) (by omega)]
          refine ⟨(List.pairwise_cons.1 h1).2, ?_, by omega⟩
          intro x hx
          have := (List.pairwise_cons.1 h1).1 x hx
          have := h2 x (by simp [hx])
          omega

theorem nodup_partsLE (n k : Nat) : (partsLE n k).Nodup := by
  induction n using Nat.strongRecOn generalizing k with
  | _ n ih =>
    cases n with
    | zero => rw [partsLE]; simp
    | succ n =>
      rw [partsLE]
      unfold List.Nodup
      rw [List.pairwise_flatMap]
      refine ⟨fun i _ => ?_, ?_⟩
      · rw [List.pairwise_map]
        exact (ih (n - i) (by omega) (i + 1)).imp (fun h1 h2 => h1 (List.cons.inj h2).2)
      · refine List.nodup_range.imp ?_
        intro a b hab x hx y hy hxy
        simp only [List.mem_map] at hx hy
        obtain ⟨_, _, rfl⟩ := hx
        obtain ⟨_, _, rfl⟩ := hy
        exact hab (by have := (List.cons.inj hxy).1; omega)

theorem le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem mem_allPartitions (n : Nat) (l : List Nat) :
    l ∈ allPartitions n ↔ IsPartition n l := by
  unfold allPartitions IsPartition
  rw [mem_partsLE]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun x hx => (h2 x hx).1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun x hx => ⟨h2 x hx, h3 ▸ le_sum_of_mem hx⟩, h3⟩

theorem nodup_allPartitions (n : Nat) : (allPartitions n).Nodup := nodup_partsLE n n

theorem mem_P_ou_ed_BW_list (n : Nat) (l : List Nat) :
    l ∈ P_ou_ed_BW_list n ↔ IsP_ou_ed_BW n l := by
  unfold P_ou_ed_BW_list
  rw [List.mem_filter, mem_allPartitions, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem mem_P_ed_ou_BW_list (n : Nat) (l : List Nat) :
    l ∈ P_ed_ou_BW_list n ↔ IsP_ed_ou_BW n l := by
  unfold P_ed_ou_BW_list
  rw [List.mem_filter, mem_allPartitions, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem nodup_P_ou_ed_BW_list (n : Nat) : (P_ou_ed_BW_list n).Nodup :=
  (nodup_allPartitions n).filter _

theorem nodup_P_ed_ou_BW_list (n : Nat) : (P_ed_ou_BW_list n).Nodup :=
  (nodup_allPartitions n).filter _

/-! ## General list-cardinality helpers for bijections & injections -/

theorem length_le_of_nodup_subset {α : Type} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ l₂ := hsub a (by simp)
    have ⟨s, u, hsu⟩ := List.append_of_mem ha2
    subst hsu
    have hsub' : ∀ x ∈ t, x ∈ s ++ u := by
      intro x hx
      have hx2 := hsub x (by simp [hx])
      simp only [List.mem_append, List.mem_cons] at hx2 ⊢
      rcases hx2 with h | rfl | h
      · exact Or.inl h
      · exact absurd hx ha
      · exact Or.inr h
    have := ih ht hsub'
    simp only [List.length_cons, List.length_append] at this ⊢
    omega

theorem length_eq_of_nodup_equiv {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length :=
  Nat.le_antisymm
    (length_le_of_nodup_subset h1 (fun x hx => (heq x).mp hx))
    (length_le_of_nodup_subset h2 (fun x hx => (heq x).mpr hx))

theorem nodup_map_of_inj_on {α β : Type} (f : α → β) {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht (fun x hx y hy h => hinj x (by simp [hx]) y (by simp [hy]) h)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact ha (hinj b (by simp [hb]) a (by simp) hfb ▸ hb)

theorem length_le_of_inj {α β : Type} (f : α → β) {l₁ : List α} {l₂ : List β}
    (hnd : l₁.Nodup)
    (hmem : ∀ x ∈ l₁, f x ∈ l₂)
    (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, f x = f y → x = y) :
    l₁.length ≤ l₂.length := by
  have hmap_nd : (l₁.map f).Nodup := nodup_map_of_inj_on f hnd hinj
  have hsub : ∀ y ∈ l₁.map f, y ∈ l₂ := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact hmem x hx
  have := length_le_of_nodup_subset hmap_nd hsub
  simpa using this

theorem length_eq_of_bij {α β : Type} (f : α → β) (g : β → α) {l₁ : List α} {l₂ : List β}
    (hnd1 : l₁.Nodup) (hnd2 : l₂.Nodup)
    (hf : ∀ x ∈ l₁, f x ∈ l₂)
    (hg : ∀ y ∈ l₂, g y ∈ l₁)
    (hfg : ∀ x ∈ l₁, g (f x) = x)
    (hgf : ∀ y ∈ l₂, f (g y) = y) :
    l₁.length = l₂.length :=
  Nat.le_antisymm
    (length_le_of_inj f hnd1 hf (fun x hx y hy h => by
      have := congrArg g h; rw [hfg x hx, hfg y hy] at this; exact this))
    (length_le_of_inj g hnd2 hg (fun x hx y hy h => by
      have := congrArg f h; rw [hgf x hx, hgf y hy] at this; exact this))

/-! ## Elementary properties of `p_le` -/

theorem p_le_zero_m (k : Nat) : p_le k 0 = 1 := by
  unfold p_le; rw [partsLE]; rfl

theorem p_le_zero_k (m : Nat) (hm : m ≥ 1) : p_le 0 m = 0 := by
  cases m with
  | zero => omega
  | succ m => unfold p_le; rw [partsLE]; simp

theorem p_le_one (m : Nat) : p_le 1 m = 1 := by
  induction m with
  | zero => exact p_le_zero_m 1
  | succ m ih =>
    unfold p_le at ih ⊢
    rw [partsLE]
    have hmin : min 1 (m + 1) = 1 := by omega
    rw [hmin]
    simp [ih]

theorem p_le_mono_k {k₁ k₂ m : Nat} (hk : k₁ ≤ k₂) : p_le k₁ m ≤ p_le k₂ m := by
  unfold p_le
  apply length_le_of_nodup_subset (nodup_partsLE m k₁)
  intro l hl
  rw [mem_partsLE] at hl ⊢
  exact ⟨hl.1, fun x hx => ⟨(hl.2.1 x hx).1, Nat.le_trans (hl.2.1 x hx).2 hk⟩, hl.2.2⟩

theorem sum_replicate_nat (n a : Nat) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

theorem length_filter_split {α : Type} (l : List α) (p : α → Bool) :
    l.length = (l.filter (fun x => !p x)).length + (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [hp] <;> omega

theorem p_le_mono_m {k m₁ m₂ : Nat} (hk : k ≥ 1) (hm : m₁ ≤ m₂) : p_le k m₁ ≤ p_le k m₂ := by
  unfold p_le
  let f : List Nat → List Nat := fun l => l ++ List.replicate (m₂ - m₁) 1
  apply length_le_of_inj f (nodup_partsLE m₁ k)
  · intro l hl
    rw [mem_partsLE] at hl ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hl.1, ?_, ?_⟩
      · exact List.pairwise_replicate.mpr (Or.inr (Nat.le_refl 1))
      · intro a ha b hb
        have hb1 := List.eq_of_mem_replicate hb
        subst hb1
        exact (hl.2.1 a ha).1
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hl.2.1 x hx
      · have := List.eq_of_mem_replicate hx; subst this; omega
    · rw [List.sum_append, hl.2.2, sum_replicate_nat]; omega
  · intro l₁ _ l₂ _ h
    exact List.append_cancel_right h

/-- Exact recurrence: `p_le (k + 1) m = p_le k m + (if m ≥ k + 1 then p_le (k + 1) (m - (k + 1)) else 0)`. -/
theorem p_le_recurrence (k m : Nat) :
    p_le (k + 1) m = p_le k m + if m ≥ k + 1 then p_le (k + 1) (m - (k + 1)) else 0 := by
  unfold p_le
  let hasK : List Nat → Bool := fun l => decide (l.head? == some (k + 1))
  have hsplit := length_filter_split (partsLE m (k + 1)) hasK
  rw [hsplit]
  congr 1
  · apply length_eq_of_nodup_equiv ((nodup_partsLE m (k + 1)).filter _) (nodup_partsLE m k)
    intro l
    rw [List.mem_filter, mem_partsLE, mem_partsLE]
    constructor
    · rintro ⟨⟨hp, hb, hs⟩, hne⟩
      refine ⟨hp, fun x hx => ⟨(hb x hx).1, ?_⟩, hs⟩
      cases l with
      | nil => simp at hx
      | cons a t =>
        have hne' : a ≠ k + 1 := by
          simp [hasK] at hne; exact hne
        have ha := (hb a (by simp)).2
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · have := (List.pairwise_cons.mp hp).1 x hx; omega
    · rintro ⟨hp, hb, hs⟩
      refine ⟨⟨hp, fun x hx => ⟨(hb x hx).1, by have := (hb x hx).2; omega⟩, hs⟩, ?_⟩
      cases l with
      | nil => simp [hasK]
      | cons a t =>
        have := (hb a (by simp)).2
        simp [hasK]; omega
  · split
    · rename_i hge
      apply length_eq_of_bij
        (fun l => l.tail)
        (fun l => (k + 1) :: l)
        ((nodup_partsLE m (k + 1)).filter _)
        (nodup_partsLE (m - (k + 1)) (k + 1))
      · intro l hl
        rw [List.mem_filter, mem_partsLE] at hl
        obtain ⟨⟨hp, hb, hs⟩, hhd⟩ := hl
        cases l with
        | nil => simp [hasK] at hhd
        | cons a t =>
          simp [hasK] at hhd; subst hhd
          rw [mem_partsLE]
          simp only [List.tail_cons]
          refine ⟨(List.pairwise_cons.mp hp).2, fun x hx => hb x (List.mem_cons_of_mem _ hx), ?_⟩
          simp only [List.sum_cons] at hs; omega
      · intro l hl
        rw [mem_partsLE] at hl
        rw [List.mem_filter, mem_partsLE]
        refine ⟨⟨List.pairwise_cons.mpr ⟨fun x hx => (hl.2.1 x hx).2, hl.1⟩, ?_, ?_⟩, by simp [hasK]⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact hl.2.1 x hx
        · simp [hl.2.2]; omega
      · intro l hl
        rw [List.mem_filter] at hl
        cases l with
        | nil => simp [hasK] at hl
        | cons a t => simp [hasK] at hl; simp [hl.2]
      · intro l _; rfl
    · rename_i hlt
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro l hl
      rw [mem_partsLE] at hl
      cases l with
      | nil => simp [hasK]
      | cons a t =>
        simp [hasK]
        intro h; subst h
        simp at hl; omega

/-- Largest-part decomposition: for `m ≥ 1`, `p_le r m = ∑_{d=0}^{r-1} p_le (d+1) (m - (d+1))`. -/
theorem p_le_largest_sum (r m : Nat) (hm : m ≥ 1) :
    p_le r m = ((List.range (min r m)).map (fun i => p_le (i + 1) (m - (i + 1)))).sum := by
  cases m with
  | zero => omega
  | succ m =>
    unfold p_le
    rw [partsLE, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro i _
    simp [Nat.succ_sub_succ_eq_sub]

end Conj10_3b
