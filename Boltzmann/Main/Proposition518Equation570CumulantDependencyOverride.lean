module

public import Boltzmann.Main.Proposition518Equation570CumulantFamilyConstructor

/-!
# Equation-(5.70) cumulant dependency override

## Source map and construction boundary

Equation (3.15) on printed page 34 inserts one cumulant coefficient for each
subset of the current particle carrier.  Equations (3.16)--(3.18) distinguish
the one-particle evolution, positive-layer cumulant estimate, and error data.
Equation (5.70) on printed page 54 supplies the zero-time triangular subset
shape.  Its proof on printed page 55 passes through the initial series
(5.74)--(5.75), inclusion-exclusion (5.76), the Penrose identity (5.77), and
the regrouping (5.78)--(5.79).

This module replaces only the zero-time `cumulant` field of an existing
`Proposition325Dependencies` package by the recursively constructed
equation-(5.70) family.  The initial-law and original-flow matches, equation
(3.16), equation (3.18), and the layer-zero truncation match are definitionally
unchanged.  The public zero and nonzero-time lemmas expose the exact behavior
of the new cumulant field.

Equation (3.15) is not automatic after the replacement.  Relative to an
original package satisfying equation (3.15), the exact necessary and
sufficient zero-target condition is that the supplied target, on every paper
carrier `[s]` with `1 <= s <= A 0`, equals the original complete layer-zero
cumulant expansion.  The corresponding public iff proves both directions.
The empty-cumulant convention is likewise conditional on the supplied target
having empty-carrier value one.

Finally, if a supplied raw family has the same bounded expansion as the
target and has the required nonempty ambient lift, the module builds the
committed `Proposition518Equation570PenroseCumulantConstruction` for the
overridden dependency package.

## Scope and nonclaims

The target family, raw family, bounded raw expansion, and ambient lift are all
premises.  No declaration constructs them from the equation-(1.7) initial
law, an Ursell or Definition-4.8 object, or the original flow.  The override
creates a new dependency package; it does not identify the original cumulants
with the constructed family.  Equation (3.15) is preserved only under the
explicit zero-target condition, and empty normalization is preserved only
under the explicit empty-target condition.

No locality or factor-through property is proved for the ambient
equation-(5.79) raw graph sum.  The Lean selected range is not identified with
all paper forests.  The module proves no unconditional full equation (5.79),
printed equation (5.81), complete equation (5.82), Proposition 5.18, rate, or
Theorem 1.  It exposes no separate equation-(3.17) transport theorem; the
public nonzero-time equality records the underlying positive-time fact.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- Replace only the zero-time cumulant field by the triangular family
constructed from `target`.  Every other dependency field is retained. -/
noncomputable def proposition325DependenciesWithEquation570Cumulant
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (target : Equation570CumulantFamily d) :
    Proposition325Dependencies d parameters :=
  { data with
    cumulant := fun H t z =>
      if t = 0 then
        equation570CumulantFamilyOfCorrelation (data.fA 0) target H z
      else data.cumulant H t z }

/-- At time zero, the overridden cumulant is exactly the triangular family
constructed from the supplied target. -/
@[simp] theorem proposition325DependenciesWithEquation570Cumulant_zero
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (target : Equation570CumulantFamily d)
    (H : Finset ℕ) (z : LabelConfiguration d H) :
    (proposition325DependenciesWithEquation570Cumulant data target).cumulant
        H 0 z =
      equation570CumulantFamilyOfCorrelation (data.fA 0) target H z := by
  simp [proposition325DependenciesWithEquation570Cumulant]

/-- At every nonzero time, the overridden package retains the original
cumulant field. -/
@[simp] theorem proposition325DependenciesWithEquation570Cumulant_ne_zero
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (target : Equation570CumulantFamily d)
    (H : Finset ℕ) (t : ℝ≥0) (ht : t ≠ 0)
    (z : LabelConfiguration d H) :
    (proposition325DependenciesWithEquation570Cumulant data target).cumulant
        H t z = data.cumulant H t z := by
  simp [proposition325DependenciesWithEquation570Cumulant, ht]

/-- The equation-(1.7) initial-law match is definitionally unchanged. -/
theorem proposition325DependenciesWithEquation570Cumulant_matchesInitialLaw_iff
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (target : Equation570CumulantFamily d)
    (initial : Proposition325InitialLaw d parameters) :
    (proposition325DependenciesWithEquation570Cumulant data target).MatchesInitialLaw
        initial ↔
      data.MatchesInitialLaw initial := by
  rfl

/-- The equation-(1.11) original-flow match is definitionally unchanged. -/
theorem proposition325DependenciesWithEquation570Cumulant_matchesOriginalFlow_iff
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (target : Equation570CumulantFamily d)
    (initial : Proposition325InitialLaw d parameters)
    (originalFlow : Proposition325OriginalFlowRealization d) :
    (proposition325DependenciesWithEquation570Cumulant data target).MatchesOriginalFlow
        initial originalFlow ↔
      data.MatchesOriginalFlow initial originalFlow := by
  rfl

private theorem proposition325LayerTime_ne_zero_of_ne_zero
    (parameters : Proposition325Parameters) {ell : ℕ} (hell : ell ≠ 0) :
    parameters.layerTime ell ≠ 0 := by
  unfold Proposition325Parameters.layerTime
  apply mul_ne_zero
  · exact_mod_cast hell
  · exact ne_of_gt parameters.tau.2

/-- Relative to an original equation-(3.15) realization, the overridden
package satisfies equation (3.15) exactly when the new zero-time target agrees
with the original complete layer-zero cumulant expansion on every admissible
paper carrier. -/
theorem
    proposition325DependenciesWithEquation570Cumulant_equation315_iff_zeroTargetCompatible
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (target : Equation570CumulantFamily d)
    (h315 : Proposition325Equation315 data) :
    Proposition325Equation315
        (proposition325DependenciesWithEquation570Cumulant data target) ↔
      ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
        ∀ z : PaperConfiguration d s,
          target (paperParticleLabelSet s) z =
            proposition325LayerZeroCumulantExpansion data s z := by
  constructor
  · intro hnew s hs1 hsA z
    let ell0 : CumulantLayerIndex parameters.L := ⟨0, by simp⟩
    have hnew0 := hnew ell0 s hs1 hsA z
    have hold0 := h315 ell0 s hs1 hsA z
    have htime : parameters.layerTime ell0.1 = 0 := by
      simp [ell0, Proposition325Parameters.layerTime]
    rw [htime] at hnew0 hold0
    simp only [proposition325DependenciesWithEquation570Cumulant_zero] at hnew0
    change data.truncatedCorrelation s 0 z =
      equation570Expansion (data.fA 0)
          (equation570CumulantFamilyOfCorrelation (data.fA 0) target)
          (paperParticleLabelSet s) z + data.totalError s 0 z at hnew0
    rw [equation570Expansion_cumulantFamilyOfCorrelation] at hnew0
    change data.truncatedCorrelation s 0 z =
      proposition325LayerZeroCumulantExpansion data s z +
        data.totalError s 0 z at hold0
    exact add_right_cancel (hnew0.symm.trans hold0)
  · intro hzero ell s hs1 hsA z
    by_cases hell : ell.1 = 0
    · have hsA0 : s ≤ parameters.A 0 := by simpa [hell] using hsA
      have hbase := h315 ell s hs1 hsA z
      rw [show parameters.layerTime ell.1 = 0 by
        simp [Proposition325Parameters.layerTime, hell]] at hbase ⊢
      simp only [proposition325DependenciesWithEquation570Cumulant_zero]
      change data.truncatedCorrelation s 0 z =
        equation570Expansion (data.fA 0)
            (equation570CumulantFamilyOfCorrelation (data.fA 0) target)
            (paperParticleLabelSet s) z + data.totalError s 0 z
      rw [equation570Expansion_cumulantFamilyOfCorrelation,
        hzero s hs1 hsA0 z]
      simpa [proposition325LayerZeroCumulantExpansion] using hbase
    · have ht : parameters.layerTime ell.1 ≠ 0 :=
        proposition325LayerTime_ne_zero_of_ne_zero parameters hell
      simpa [proposition325DependenciesWithEquation570Cumulant, ht] using
        h315 ell s hs1 hsA z

/-- Equation (3.16) is unchanged because no one-particle or error field is
modified. -/
theorem proposition325DependenciesWithEquation570Cumulant_equation316_iff
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (target : Equation570CumulantFamily d)
    (classes : Proposition325ClassEnumerations parameters)
    (integrals : Proposition325IntegralRealizations d parameters data.fA
      classes) :
    Proposition325Equation316
        (proposition325DependenciesWithEquation570Cumulant data target)
        classes integrals ↔
      Proposition325Equation316 data classes integrals := by
  rfl

/-- Equation (3.18) is unchanged because none of its error fields is
modified. -/
theorem proposition325DependenciesWithEquation570Cumulant_equation318_iff
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (target : Equation570CumulantFamily d)
    (classes : Proposition325ClassEnumerations parameters)
    (integrals : Proposition325IntegralRealizations d parameters data.fA
      classes) :
    Proposition325Equation318
        (proposition325DependenciesWithEquation570Cumulant data target)
        classes integrals ↔
      Proposition325Equation318 data classes integrals := by
  rfl

/-- The layer-zero correlation/truncation match is unchanged because neither
of those fields is modified. -/
theorem
    proposition325DependenciesWithEquation570Cumulant_layerZeroTruncationMatch_iff
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (target : Equation570CumulantFamily d) :
    Proposition325LayerZeroTruncationMatch
        (proposition325DependenciesWithEquation570Cumulant data target) ↔
      Proposition325LayerZeroTruncationMatch data := by
  rfl

/-- The empty-cumulant convention is preserved when the supplied target has
empty-carrier value one. -/
theorem proposition325DependenciesWithEquation570Cumulant_emptyCumulant_of
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (target : Equation570CumulantFamily d)
    (hdata : Proposition325EmptyCumulant data)
    (hempty : ∀ z : LabelConfiguration d ∅, target ∅ z = 1) :
    Proposition325EmptyCumulant
      (proposition325DependenciesWithEquation570Cumulant data target) := by
  intro ell z
  by_cases ht : parameters.layerTime ell.1 = 0
  · simp only [proposition325DependenciesWithEquation570Cumulant,
      ht, ite_true]
    rw [equation570CumulantFamilyOfCorrelation_empty, hempty]
  · rw [proposition325DependenciesWithEquation570Cumulant_ne_zero
      data target ∅ (parameters.layerTime ell.1) ht z]
    exact hdata ell z

/-- A raw family expanding the supplied target on every admissible finite
carrier, together with its nonempty ambient lift, builds the committed
equation-(5.70) Penrose construction for the overridden dependency package. -/
noncomputable def proposition518Equation570PenroseCumulantConstruction_of_correlation
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (target raw : Equation570CumulantFamily d)
    (hraw : ∀ (Q : Finset ℕ) (z : LabelConfiguration d Q),
      Q.card ≤ parameters.A 0 →
      equation570Expansion (data.fA 0) raw Q z = target Q z)
    (hlift : ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
      ∀ (H0 : PaperLabelSubset s), H0.1.Nonempty →
      ∀ z : PaperConfiguration d s,
        raw H0.1 (restrictPaperConfiguration H0 z) =
          equation579H0FilteredPenroseFiberGraphSum data H0 z) :
    Proposition518Equation570PenroseCumulantConstruction
      (proposition325DependenciesWithEquation570Cumulant data target) where
  rawLocal := raw
  rawLocal_lift s hs1 hsA H0 hH0 z := by
    rw [show equation579H0FilteredPenroseFiberGraphSum
          (proposition325DependenciesWithEquation570Cumulant data target)
            H0 z = equation579H0FilteredPenroseFiberGraphSum data H0 z by
      simp [equation579H0FilteredPenroseFiberGraphSum,
        Boltzmann.Estimates.equation579AmbientSeriesRealCoefficient,
        proposition325DependenciesWithEquation570Cumulant]]
    exact hlift s hs1 hsA H0 hH0 z
  equation570 Q z hQ := by
    simp only [proposition325DependenciesWithEquation570Cumulant_zero]
    calc
      equation570Expansion (data.fA 0)
          (equation570CumulantFamilyOfCorrelation (data.fA 0) target) Q z =
          target Q z :=
        equation570Expansion_cumulantFamilyOfCorrelation
          (data.fA 0) target Q z
      _ = equation570Expansion (data.fA 0) raw Q z := (hraw Q z hQ).symm

end

end Boltzmann.Main
