-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Defs.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Card
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Auxiliary discrete torus definitions for Proposition 3.1 (closed good routes)

Extends the core Proposition 3.1 definitions in `BoseSuperfluid.Defs.Basic` (`Lorus`, `torusDist`,
`intNearest`, `isNearestStepOnTorus`, `IsGoodWindingCycle`, `encounterCount`, `HasExpBadBound`)
with internal skeleton-construction helpers (`transDist`, `projTorus`, `torusNearest`, `SkelAux`).
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoseSuperfluid.Routes

/-- Periodic `ℓ_∞` distance on the transverse 2D torus `(ℤ / nℤ)²`. -/
def transDist {n : ℕ} [NeZero n] (x y : Fin 2 → ZMod n) : ℕ :=
  Finset.univ.sup fun i : Fin 2 => min (ZMod.val (x i - y i)) (ZMod.val (y i - x i))

/-- Projection of a lifted integer vertex `v : Fin 3 → ℤ` onto `ℒ_n`. -/
def projTorus (n : ℕ) (v : Fin 3 → ℤ) : Lorus n :=
  fun i => (v i : ZMod n)

/-- Nearest-neighbor adjacency on `ℒ_n`. -/
def torusNearest {n : ℕ} (x y : Lorus n) : Prop :=
  ∃ d : Fin 3 → ℤ, isNearestStepOnTorus x y d

/-- Auxiliary randomness space for Proposition 3.1: uniform transverse starting offset
`V ∈ (ℤ/nℤ)²` together with finite-depth dyadic velocity arrays `U^{(j)}_{ℓ, k} ∈ [-1, 1]`
for `j ∈ Fin 2`, `0 ≤ ℓ ≤ Nat.log 2 (n / 2)`, `0 ≤ k ≤ n / 2`. -/
abbrev SkelAux (n : ℕ) : Type :=
  (Fin 2 → ZMod n) × (Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ)

end BoseSuperfluid.Routes
