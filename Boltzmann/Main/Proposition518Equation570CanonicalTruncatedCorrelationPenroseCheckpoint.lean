module

public import Boltzmann.Main.Proposition518Equation570CanonicalFiniteTruncatedCorrelationTarget

/-!
# Canonical truncated-correlation Penrose checkpoint

## Source map and construction

Equations (3.15)--(3.18) on printed page 34 govern the zero layer and the
positive layers of the Proposition-3.25 dependency package.  The committed
canonical truncated-correlation target already uses equations (3.15) and
(3.18) to preserve the complete equation-(3.15) aggregate on each admissible
paper carrier.  This module records the corresponding preservation of the
whole `Proposition325Formulae` package.  Equation (3.17) is preserved because
the override changes the cumulant only at time zero, whereas every positive
layer time is nonzero.  Equations (3.16) and (3.18), and the remaining fields
that do not inspect the zero-time cumulant, retain their existing values.

Equation (5.70) on printed page 54 is a bounded triangular expansion on every
finite carrier `Q` with `Q.card <= parameters.A 0`.  Given a supplied raw
family satisfying that identity for the canonical truncated-correlation
target, and a supplied lift identifying its restriction with the ambient raw
Penrose-fiber graph sum on every admissible nonempty `H0`, the committed
constructor produces the equation-(5.70) Penrose construction.  The same
construction yields the nonempty raw representation used by the graph-fiber
expansion in equations (5.74)--(5.79) on printed page 55.

## Scope and nonclaims

Preservation of the full Proposition-3.25 package requires the explicit
empty-target normalization `target empty = 1`; it is not inferred from the
nonempty paper range.  The raw family, its bounded expansion `hraw`, and its
admissible nonempty ambient lift `hlift` are all premises.  No declaration
constructs those witnesses, proves raw locality, supplies cross-sector
coherence or relabeling equivariance, or identifies the range with all paper
forests.

The lift is an exact equality on the same ambient configuration and the same
`H0`; it is not derived from an aggregate identity.  This module proves no
unconditional full equation (5.79), printed equation (5.81), complete
equation (5.82), Proposition 5.18, estimate, rate, zero-time bound, or
Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Molecule

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private theorem proposition325PositiveLayerTime_ne_zero
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) :
    parameters.layerTime ell.1 ≠ 0 := by
  unfold Proposition325Parameters.layerTime
  apply mul_ne_zero
  · exact_mod_cast Nat.ne_of_gt (Finset.mem_Icc.mp ell.2).1
  · exact ne_of_gt parameters.tau.2

private theorem
    proposition325DependenciesWithEquation570CanonicalTruncatedCorrelationTarget_equation317_iff
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ClassEnumerations parameters)
    (integrals : Proposition325IntegralRealizations d parameters data.fA
      classes) :
    Proposition325Equation317
        (proposition325DependenciesWithEquation570Cumulant data
          (equation570CanonicalTruncatedCorrelationTarget data))
        classes integrals ↔
      Proposition325Equation317 data classes integrals := by
  constructor
  · intro hnew ell s hs1 hsA H z
    have hvalue := hnew ell s hs1 hsA H z
    rw [proposition325DependenciesWithEquation570Cumulant_ne_zero
      data (equation570CanonicalTruncatedCorrelationTarget data)
        H.1 (parameters.layerTime ell.1)
          (proposition325PositiveLayerTime_ne_zero parameters ell) z] at hvalue
    exact hvalue
  · intro hold ell s hs1 hsA H z
    have hvalue := hold ell s hs1 hsA H z
    rw [proposition325DependenciesWithEquation570Cumulant_ne_zero
      data (equation570CanonicalTruncatedCorrelationTarget data)
        H.1 (parameters.layerTime ell.1)
          (proposition325PositiveLayerTime_ne_zero parameters ell) z]
    exact hvalue

/-- Replacing the zero-time cumulants by the canonical
truncated-correlation target preserves the complete Proposition-3.25 formula
package, provided the target has the separately supplied empty value one. -/
theorem
    proposition325Formulae_withEquation570CanonicalTruncatedCorrelationTarget
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ClassEnumerations parameters)
    (integrals : Proposition325IntegralRealizations d parameters data.fA
      classes)
    (formulae : Proposition325Formulae data classes integrals)
    (hempty : ∀ z : LabelConfiguration d ∅,
      equation570CanonicalTruncatedCorrelationTarget data ∅ z = 1) :
    Proposition325Formulae
      (proposition325DependenciesWithEquation570Cumulant data
        (equation570CanonicalTruncatedCorrelationTarget data))
      classes integrals := by
  refine
    { l1Finiteness :=
        { equation319ErrorTwo := by
            simpa [proposition325DependenciesWithEquation570Cumulant] using
              formulae.l1Finiteness.equation319ErrorTwo
          equation319PreviousTotalError := by
            simpa [proposition325DependenciesWithEquation570Cumulant] using
              formulae.l1Finiteness.equation319PreviousTotalError
          equation320TruncationError := by
            simpa [proposition325DependenciesWithEquation570Cumulant] using
              formulae.l1Finiteness.equation320TruncationError
          equation320TruncationClass := by
            simpa [proposition325DependenciesWithEquation570Cumulant] using
              formulae.l1Finiteness.equation320TruncationClass
          equation320PreviousTotalError := by
            simpa [proposition325DependenciesWithEquation570Cumulant] using
              formulae.l1Finiteness.equation320PreviousTotalError }
      equation314 := by
        simpa [Proposition325Equation314,
          proposition325DependenciesWithEquation570Cumulant] using
          formulae.equation314
      equation315 :=
        proposition325DependenciesWithEquation570CanonicalTruncatedCorrelationTarget_equation315
          data formulae.equation315 formulae.equation318
      emptyCumulant :=
        proposition325DependenciesWithEquation570Cumulant_emptyCumulant_of
          data (equation570CanonicalTruncatedCorrelationTarget data)
            formulae.emptyCumulant hempty
      equation316 :=
        (proposition325DependenciesWithEquation570Cumulant_equation316_iff
          data (equation570CanonicalTruncatedCorrelationTarget data)
            classes integrals).2 formulae.equation316
      equation317 :=
        (proposition325DependenciesWithEquation570CanonicalTruncatedCorrelationTarget_equation317_iff
          data classes integrals).2 formulae.equation317
      equation318 :=
        (proposition325DependenciesWithEquation570Cumulant_equation318_iff
          data (equation570CanonicalTruncatedCorrelationTarget data)
            classes integrals).2 formulae.equation318
      equation319 := by
        simpa [Proposition325Equation319,
          proposition325DependenciesWithEquation570Cumulant] using
          formulae.equation319
      equation320 := by
        simpa [Proposition325Equation320,
          proposition325DependenciesWithEquation570Cumulant] using
          formulae.equation320 }

/-- A supplied bounded raw expansion and its admissible nonempty ambient
lift give the equation-(5.70) construction for the canonical
truncated-correlation override. -/
noncomputable def
    proposition518Equation570CanonicalTruncatedCorrelationPenroseConstruction
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (raw : Equation570CumulantFamily d)
    (hraw : ∀ (Q : Finset ℕ) (z : LabelConfiguration d Q),
      Q.card ≤ parameters.A 0 →
      equation570Expansion (data.fA 0) raw Q z =
        equation570CanonicalTruncatedCorrelationTarget data Q z)
    (hlift : ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
      ∀ (H0 : PaperLabelSubset s), H0.1.Nonempty →
      ∀ z : PaperConfiguration d s,
        raw H0.1 (restrictPaperConfiguration H0 z) =
          equation579H0FilteredPenroseFiberGraphSum data H0 z) :
    Proposition518Equation570PenroseCumulantConstruction
      (proposition325DependenciesWithEquation570Cumulant data
        (equation570CanonicalTruncatedCorrelationTarget data)) :=
  proposition518Equation570PenroseCumulantConstruction_of_correlation
    data (equation570CanonicalTruncatedCorrelationTarget data) raw hraw hlift

/-- The same supplied equation-(5.70) witnesses yield the nonempty raw
Penrose-fiber cumulant representation for the canonical truncated-correlation
override. -/
theorem
    proposition518Equation579NonemptyPenroseFiberCumulantRepresentation_of_canonicalTruncatedCorrelationTarget
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (raw : Equation570CumulantFamily d)
    (hraw : ∀ (Q : Finset ℕ) (z : LabelConfiguration d Q),
      Q.card ≤ parameters.A 0 →
      equation570Expansion (data.fA 0) raw Q z =
        equation570CanonicalTruncatedCorrelationTarget data Q z)
    (hlift : ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
      ∀ (H0 : PaperLabelSubset s), H0.1.Nonempty →
      ∀ z : PaperConfiguration d s,
        raw H0.1 (restrictPaperConfiguration H0 z) =
          equation579H0FilteredPenroseFiberGraphSum data H0 z) :
    Proposition518Equation579NonemptyPenroseFiberCumulantRepresentation
      (proposition325DependenciesWithEquation570Cumulant data
        (equation570CanonicalTruncatedCorrelationTarget data)) :=
  proposition518Equation579NonemptyPenroseFiberCumulantRepresentation_of_equation570
    (proposition518Equation570CanonicalTruncatedCorrelationPenroseConstruction
      data raw hraw hlift)

end

end Boltzmann.Main
