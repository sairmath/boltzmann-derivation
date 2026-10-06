module

public import Boltzmann.Molecule.Definition73IncidenceIsoRegularJoint
public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral

/-!
# Exact original full-real regular measure transport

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

namespace Boltzmann.Molecule.MoleculeDataIso

open Classical MeasureTheory Set

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- The original full-real carrier chart is the genuine all-edge renaming
conjugated by the TWO existing exact associated-variable charts. Target
fullness is derived; no phase/time carrier or normalization is replaced. -/
def definition73FullRealAssociatedMeasurableEquiv
    (iso : MoleculeDataIso source target) (full : source.IsFull) (d : ℕ) :
    Definition73RealAssociatedVariables d source.incidence ≃ᵐ
      Definition73RealAssociatedVariables d target.incidence :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).trans
    ((iso.incidenceIso.definition73RealStateMeasurableEquiv d).trans
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (iso.isFull_iff.mpr full)).symm)

/-- The original signed real atom clock is retained at its actual mapped
atom, not reset or recovered merely from equality of event counts. -/
theorem definition73FullRealAssociatedMeasurableEquiv_time
    (iso : MoleculeDataIso source target) (full : source.IsFull)
    (input : Definition73RealAssociatedVariables d source.incidence)
    (atom : source.incidence.Atom) :
    (iso.definition73FullRealAssociatedMeasurableEquiv full d input).2
        (iso.incidenceIso.atomEquiv atom) = input.2 atom := by
  exact iso.incidenceIso.definition73RealStateMeasurableEquiv_time
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input) atom

/-- Exact unwindowed regular measure transport on the ORIGINAL full-real
carrier, for any two actual schedules and branch presentation families. -/
theorem definition73FullRegularAssociatedMeasure_map_fullRealAssociatedMeasurableEquiv_eq
    (iso : MoleculeDataIso source target) (full : source.IsFull)
    (hpath : source.incidence.LinePathWellFormed)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    (sourceSchedule.definition73FullRegularAssociatedMeasure (d := d) full
      hpath sourcePresentations epsilon).map
        (iso.definition73FullRealAssociatedMeasurableEquiv full d) =
    targetSchedule.definition73FullRegularAssociatedMeasure (iso.isFull_iff.mpr full)
      (iso.incidenceIso.linePathWellFormed hpath) targetPresentations epsilon := by
  have identity := iso.incidenceIso.definition73ScheduledRegularJointMeasure_map_realStateMeasurableEquiv_eq
    (d := d) hpath sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon
  rw [← sourceSchedule.definition73FullRegularAssociatedMeasure_map_allEdge full
      hpath sourcePresentations epsilon,
    ← targetSchedule.definition73FullRegularAssociatedMeasure_map_allEdge
      (iso.isFull_iff.mpr full) (iso.incidenceIso.linePathWellFormed hpath)
      targetPresentations epsilon] at identity
  have mapped := congrArg
    (fun measure : Measure (Definition73AllEdgeRealAssociatedVariables d target.incidence) =>
      measure.map (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (iso.isFull_iff.mpr full)).symm) identity
  rw [MeasurableEquiv.map_symm_map] at mapped
  rw [Measure.map_map (iso.incidenceIso.definition73RealStateMeasurableEquiv d).measurable
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).measurable,
    Measure.map_map
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (iso.isFull_iff.mpr full)).symm.measurable
      ((iso.incidenceIso.definition73RealStateMeasurableEquiv d).measurable.comp
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).measurable)] at mapped
  exact mapped

/-- The exact original-carrier measure transport also retains the whole
strict layer/parent domain, with no chronological-sector replacement. -/
theorem definition73FullRegularAssociatedMeasure_restrict_domain_map_fullRealAssociatedMeasurableEquiv_eq
    (iso : MoleculeDataIso source target) (full : source.IsFull)
    (hpath : source.incidence.LinePathWellFormed)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) :
    ((sourceSchedule.definition73FullRegularAssociatedMeasure (d := d) full
        hpath sourcePresentations epsilon).restrict
      {input | input.2 ∈ definition73RealAssociatedTimeDomain source.layers tau}).map
        (iso.definition73FullRealAssociatedMeasurableEquiv full d) =
      (targetSchedule.definition73FullRegularAssociatedMeasure (iso.isFull_iff.mpr full)
        (iso.incidenceIso.linePathWellFormed hpath) targetPresentations epsilon).restrict
        {input | input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} := by
  have domains :
      {input : Definition73RealAssociatedVariables d source.incidence |
        input.2 ∈ definition73RealAssociatedTimeDomain source.layers tau} =
      iso.definition73FullRealAssociatedMeasurableEquiv full d ⁻¹'
        {input | input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} := by
    ext input
    exact (iso.definition73RealStateMeasurableEquiv_mem_timeDomain_iff tau
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input)).symm
  rw [domains, ← (iso.definition73FullRealAssociatedMeasurableEquiv full d).restrict_map,
    iso.definition73FullRegularAssociatedMeasure_map_fullRealAssociatedMeasurableEquiv_eq
      full hpath sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon]

end

end Boltzmann.Molecule.MoleculeDataIso
