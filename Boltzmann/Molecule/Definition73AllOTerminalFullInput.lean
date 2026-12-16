module

public import Boltzmann.Molecule.Definition73AllOTerminalLiteralWeight
public import Boltzmann.Molecule.Definition73MoleculeIsoFullRegularMeasure

/-!
# Actual terminal regular measure and pointwise complete input coherence

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.11 and 3.22,
printed pages 25--29 and 32--33; Definition 7.3 and equations (7.5)--(7.8),
Definition 8.10 and Proposition 8.13, printed pages 64--73.
Actual incidence/molecule isomorphisms transport complete regular-contact
states and zero-or-Dirac fibers. Proved global confluence CONSTRUCTS the
comparison of two actual complete O-deletion traces; no confluence, measure
identity, endpoint alignment or factor-compatibility premise is supplied.
Original empty/fixed ends, physical labels, real clocks, complete D, minus
shifts and E-star factors remain. This is regular-only all-bottom theory,
not unrestricted Delta, arbitrary fixed-end operators, physical acceptance
or full Proposition 7.5/8.13. Both terminal factors come from the SAME
original admissible value; independently chosen factors need a separate
original-measure almost-everywhere bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical MeasureTheory

noncomputable section

variable {source firstTarget secondTarget : MoleculeData} {d : ℕ}
  (first : AllODeletion source firstTarget) (second : AllODeletion source secondTarget)

/-- The two ACTUAL normalized regular measures coincide under the terminal
chart CONSTRUCTED from proved confluence, with independent schedules and
presentations. No equality of measures or fiber mass is an input. -/
theorem definition73TerminalNormalizationIso_fullRegularMeasure
    (full : source.IsFull)
    (firstSchedule : firstTarget.incidence.Definition73AtomLinearization)
    (secondSchedule : secondTarget.incidence.Definition73AtomLinearization)
    (firstPresentations : firstTarget.incidence.Definition73AtomBranchPresentationFamily)
    (secondPresentations : secondTarget.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    (firstSchedule.definition73FullRegularAssociatedMeasure (d := d)
        (first.target_isFull full) first.target_wellFormed.linePathWellFormed
        firstPresentations epsilon).map
      ((first.definition73TerminalNormalizationIso second).definition73FullRealAssociatedMeasurableEquiv
        (first.target_isFull full) d) =
      secondSchedule.definition73FullRegularAssociatedMeasure
        (second.target_isFull full) second.target_wellFormed.linePathWellFormed
        secondPresentations epsilon :=
  (first.definition73TerminalNormalizationIso second).definition73FullRegularAssociatedMeasure_map_fullRealAssociatedMeasurableEquiv_eq
      (first.target_isFull full) first.target_wellFormed.linePathWellFormed
      firstSchedule secondSchedule firstPresentations secondPresentations epsilon

/-- The COMPLETE original real-time zero-extended literal inputs commute
pointwise with the constructed terminal full-real chart. This retains the
whole strict domain and both actual factors from the SAME original input;
it is not inferred from equal integrals or equal total event counts. -/
theorem definition73TerminalNormalizationIso_fullLiteralInput
    (full : source.IsFull) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) first.source_wellFormed labels epsilon)
    (input : Definition73RealAssociatedVariables d firstTarget.incidence) :
    definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input (second.target_isFull full)
          (by simpa only [← second.bounds_eq] using lowest)
          (second.transportNormalizedLineLabeling labels) tau fA
          (second.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor))
        ((first.definition73TerminalNormalizationIso second).definition73FullRealAssociatedMeasurableEquiv
          (first.target_isFull full) d input) =
      definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input (first.target_isFull full)
          (by simpa only [← first.bounds_eq] using lowest)
          (first.transportNormalizedLineLabeling labels) tau fA
          (first.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor)) input := by
  let iso := first.definition73TerminalNormalizationIso second
  let state := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (first.target_isFull full) input
  have decoded : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (second.target_isFull full)
      (iso.definition73FullRealAssociatedMeasurableEquiv (first.target_isFull full) d input) =
        iso.incidenceIso.definition73RealStateMeasurableEquiv d state := by
    exact (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (second.target_isFull full)).apply_symm_apply _
  have times : (iso.definition73FullRealAssociatedMeasurableEquiv
      (first.target_isFull full) d input).2 ∈
        definition73RealAssociatedTimeDomain secondTarget.layers tau ↔
      input.2 ∈ definition73RealAssociatedTimeDomain firstTarget.layers tau :=
    iso.definition73RealStateMeasurableEquiv_mem_timeDomain_iff tau state
  rw [definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight,
    definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight]
  by_cases intime : input.2 ∈ definition73RealAssociatedTimeDomain firstTarget.layers tau
  · rw [ite_eq_left intime, ite_eq_left (times.mpr intime), decoded,
      iso.incidenceIso.definition73BottomPhaseRestriction_realStateMeasurableEquiv]
    exact first.definition73TerminalNormalizationIso_literalBottomWeight second
      lowest labels tau fA epsilon factor (definition73BottomEndPhaseRestriction state.1)
  · rw [ite_eq_right intime, ite_eq_right (fun ht => intime (times.mp ht))]

end

end Boltzmann.Molecule.AllODeletion
