import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-- Convention (BW) for `P_{ou}^{ed}`. Odd parts lie below distinct even parts. -/
def AlanaziBWThreshold.oddBelowEven {n : ℕ} (partition : Nat.Partition n) : Prop :=
  (partition.parts.filter (fun part => part % 2 = 0)).Nodup ∧
    ∀ oddPart ∈ partition.parts, ∀ evenPart ∈ partition.parts,
      oddPart % 2 = 1 → evenPart % 2 = 0 → oddPart < evenPart

/-- Convention (BW) for `P_{ed}^{ou}`. Distinct even parts lie below odd parts. -/
def AlanaziBWThreshold.evenBelowOdd {n : ℕ} (partition : Nat.Partition n) : Prop :=
  (partition.parts.filter (fun part => part % 2 = 0)).Nodup ∧
    ∀ evenPart ∈ partition.parts, ∀ oddPart ∈ partition.parts,
      evenPart % 2 = 0 → oddPart % 2 = 1 → evenPart < oddPart

/-- Alanazi et al., Conjecture 10.3, the Convention (BW) clause for (1.16). -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, (n = 23 ∨ 25 ≤ n) →
    2 * Nat.card {p : Nat.Partition n // AlanaziBWThreshold.evenBelowOdd p} <
      Nat.card {p : Nat.Partition n // AlanaziBWThreshold.oddBelowEven p}
