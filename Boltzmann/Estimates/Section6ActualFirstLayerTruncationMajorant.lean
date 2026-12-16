module

public import Boltzmann.Estimates.Section6ActualFirstLayerTruncationIntegralSource
public import Boltzmann.Molecule.Definition73MoleculeIsoLiteralBottomWeight
public import Boltzmann.Molecule.Definition73IncidenceIsoEpsilonFactor
public import Boltzmann.Molecule.Remark513Normalization

/-!
# Original first-layer truncation source normalization and class transport

The unchanged first-bad physical source is paired with the approved PLUS
functional. A complete molecule-data isomorphism transports that SAME full
regular functional, using the already proved whole-domain regular event,
bottom-coordinate, input-time and initial-link transport laws. No frozen
minus input is identified with the approved plus input.

On the literal roots [s], the original outer epsilon power cancels the root
part of the complete activity power. The remaining factor is exactly the
nonroot prefactor from Definition 3.23. The physical source and all empty
root spectators are unchanged; the initial-sector mass retains Z inverse.

These are the actual normalization and representation-transport inputs for
the finite exact-root source sum. They do not assert the ambient-particle
partition, its factorial regrouping, a geometric-flow identification, a
class bound, or a Proposition-6.3 rate. The corrected initial-gain set is
empty on this first-bad source; empty initial links do not remove nonempty
isolated-gain weights.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualFirstLayerTruncationMajorant
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open Section6ActualFirstLayerTruncationIntegralSource
open scoped NNReal ENNReal BigOperators
noncomputable section

attribute [local instance 100] Fintype.ofFinite

variable {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ layer, 1 ≤ layer → layer ≤ parameters.L → 2 ≤ parameters.Lambda layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)

private theorem plusBottomWeight_iso
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (wellFormed : source.WellFormed) (lower : source.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling source.incidence)
    (links : AdmissibleInitialLinkFactor (d := d) wellFormed labels parameters.epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) :
    definition73Equation78PlusBottomWeight
        (by simpa only [← iso.bounds_eq] using lower.symm.le)
        (iso.definition73TransportNormalizedLineLabeling labels) parameters.tau
        (actualMeasurableLayerApproximation parameters hd two f0 finite)
        (iso.definition73TransportAdmissibleInitialLinkFactor wellFormed labels parameters.epsilon links)
        (iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d bottom) =
      definition73Equation78PlusBottomWeight lower.symm.le labels parameters.tau
        (actualMeasurableLayerApproximation parameters hd two f0 finite) links bottom := by
  unfold definition73Equation78PlusBottomWeight
  rw [iso.definition73NormalizedConfiguration_bottomPhaseMeasurableEquiv wellFormed,
    iso.definition73TransportAdmissibleInitialLinkFactor_value wellFormed]
  congr 1
  rw [← iso.incidenceIso.bottomEndEquiv.prod_comp]
  apply Finset.prod_congr rfl
  intro edge _
  rw [iso.definition73BottomEndStartTime_bottomEndEquiv]
  have phase := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : target.incidence.BottomEnd => PhasePoint d)
    iso.incidenceIso.bottomEndEquiv bottom edge
  rw [show iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d bottom
    (iso.incidenceIso.bottomEndEquiv edge) = bottom edge from phase]

/-- The SAME approved-PLUS first-layer full functional is independent of
its genuine complete data presentation. Target fullness and link factors
are transported; the two branch presentations and schedules may differ. -/
theorem firstLayer_fullRegularAssociatedLIntegral_equation78Plus_iso
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (wellFormed : source.WellFormed) (full : source.IsFull)
    (lower : source.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling source.incidence)
    (links : AdmissibleInitialLinkFactor (d := d) wellFormed labels parameters.epsilon)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral full wellFormed.linePathWellFormed
        sourcePresentations parameters.epsilon (fun input => ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullProofPlusMagnitudeInput full lower.symm.le labels parameters.tau
              (actualMeasurableLayerApproximation parameters hd two f0 finite) links) input)) =
      targetSchedule.definition73FullRegularAssociatedLIntegral (iso.isFull_iff.mpr full)
        (iso.wellFormed wellFormed).linePathWellFormed targetPresentations parameters.epsilon
        (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput (iso.isFull_iff.mpr full)
            (by simpa only [← iso.bounds_eq] using lower.symm.le)
            (iso.definition73TransportNormalizedLineLabeling labels) parameters.tau
            (actualMeasurableLayerApproximation parameters hd two f0 finite)
            (iso.definition73TransportAdmissibleInitialLinkFactor
              wellFormed labels parameters.epsilon links)) input)) := by
  let targetLowest : 1 ≤ target.layers.bounds.ellLo := by
    simpa only [← iso.bounds_eq] using lower.symm.le
  let targetLabels := iso.definition73TransportNormalizedLineLabeling labels
  let targetLinks := iso.definition73TransportAdmissibleInitialLinkFactor
    wellFormed labels parameters.epsilon links
  let targetWeight := definition73Equation78PlusBottomWeight targetLowest targetLabels parameters.tau
    (actualMeasurableLayerApproximation parameters hd two f0 finite) targetLinks
  have measurableWeight : Measurable (fun bottom => ENNReal.ofReal (targetWeight bottom)) :=
    ENNReal.measurable_ofReal.comp (measurable_definition73Equation78PlusBottomWeight
      targetLowest targetLabels parameters.tau
      (actualMeasurableLayerApproximation parameters hd two f0 finite) targetLinks)
  rw [sourceSchedule.definition73FullRegularAssociatedLIntegral_equation78Plus full lower.symm.le,
    targetSchedule.definition73FullRegularAssociatedLIntegral_equation78Plus
      (iso.isFull_iff.mpr full) targetLowest,
    iso.incidenceIso.definition73AssociatedEpsilonFactor_eq d parameters.epsilon]
  congr 1
  have sameSource : Fintype.ofFinite source.incidence.BottomEnd =
      Subtype.fintype source.incidence.IsBottomEnd := Subsingleton.elim _ _
  have sameTarget : Fintype.ofFinite target.incidence.BottomEnd =
      Subtype.fintype target.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [sameSource, sameTarget]
  have weights : (fun bottom => ENNReal.ofReal
      (definition73Equation78PlusBottomWeight lower.symm.le labels parameters.tau
        (actualMeasurableLayerApproximation parameters hd two f0 finite) links bottom)) =
      fun bottom => ENNReal.ofReal (targetWeight
        (iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d bottom)) := by
    funext bottom
    exact congrArg ENNReal.ofReal
      (plusBottomWeight_iso parameters hd two f0 finite iso wellFormed lower labels links bottom).symm
  rw [weights, ← lintegral_map measurableWeight
    (iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d).measurable,
    iso.definition73RegularBottomEventVolume_map_eq wellFormed.linePathWellFormed
      sourcePresentations targetPresentations parameters.epsilon parameters.tau]

private theorem rootWeighted_activityPower (M : LabeledMolecule) (s : ℕ)
    (roots : M.labels.rootLabelSet M.data.layers = paperParticleLabelSet s) :
    ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        boltzmannGradActivity d parameters.epsilon ^ M.data.incidence.lineCount =
      boltzmannGradActivity d parameters.epsilon ^ M.data.layers.nonrootLineNumber := by
  have rootCount := rootLineNumber_eq_of_rootLabelSet_eq_Icc M s roots
  have count := M.data.layers.rootLineNumber_add_nonrootLineNumber
  rw [rootCount, M.data.incidence.particleLineNumber_eq_lineCount] at count
  rw [← count, ENNReal.ofReal_pow parameters.epsilon_positive.le]
  unfold boltzmannGradActivity
  rw [pow_add, ← pow_mul, Nat.mul_comm s (d - 1), ← ENNReal.inv_pow]
  exact ENNReal.mul_inv_cancel_left
    (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr parameters.epsilon_positive)))
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

private theorem associatedEpsilonFactor_eq_activityPower (data : MoleculeData) :
    ENNReal.ofReal (associatedIntegralEpsilonFactor d data parameters.epsilon) =
      boltzmannGradActivity d parameters.epsilon ^ data.layers.nonrootLineNumber := by
  unfold associatedIntegralEpsilonFactor associatedIntegralEpsilonExponent
  rw [zpow_neg, zpow_natCast,
    ENNReal.ofReal_inv_of_pos (pow_pos parameters.epsilon_positive _),
    ENNReal.ofReal_pow parameters.epsilon_positive.le]
  simp only [boltzmannGradActivity, ← pow_mul, ENNReal.inv_pow]

/-- The actual root-weighted full PLUS source has precisely the original
nonroot epsilon normalization. This equality keeps the SAME physical
labeled reduction event and every original root spectator. -/
theorem firstLayer_rootWeighted_fullRegularAssociatedLIntegral_eq_physicalSource
    (M : LabeledMolecule) (s : ℕ)
    (roots : M.labels.rootLabelSet M.data.layers = paperParticleLabelSet s)
    (full : M.data.IsFull)
    (lower : M.data.layers.bounds.ellLo = 1) (upper : M.data.layers.bounds.ellHi = 1)
    (noLinks : M.data.incidence.linkCount = 0)
    (labels : NormalizedLineLabeling M.data.incidence)
    (links : AdmissibleInitialLinkFactor (d := d) M.wellFormed labels parameters.epsilon)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : M.data.incidence.Definition73AtomLinearization) :
    ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        schedule.definition73FullRegularAssociatedLIntegral full M.wellFormed.linePathWellFormed
          presentations parameters.epsilon (fun input => ENNReal.ofReal
            (definition73RealTimeZeroExtension
              (definition73FullProofPlusMagnitudeInput full lower.symm.le labels parameters.tau
                (actualMeasurableLayerApproximation parameters hd two f0 finite) links) input)) =
      ENNReal.ofReal (associatedIntegralEpsilonFactor d M.data parameters.epsilon) *
        ∫⁻ initial in definition73PhysicalLabeledReductionTimeSet M.data parameters.epsilon
          parameters.tau labels (definition73RealAssociatedTimeDomain M.data.layers parameters.tau),
          productDensity f0 initial := by
  rw [firstLayer_fullRegularAssociatedLIntegral_eq_initialProduct parameters hd two f0 finite
    M.wellFormed full lower upper noLinks labels links presentations schedule,
    ← mul_assoc, rootWeighted_activityPower parameters M s roots,
    associatedEpsilonFactor_eq_activityPower parameters]

include hd two finite in
/-- The literal initial-sector source mass, after the original root
rescaling, is bounded by the normalized SAME full PLUS functional. The
partition inverse stays explicit; factorials remain in the external tail. -/
theorem firstLayer_rootWeighted_initialSectorMass_le_physicalSource
    (M : LabeledMolecule) (s : ℕ)
    (roots : M.labels.rootLabelSet M.data.layers = paperParticleLabelSet s)
    (full : M.data.IsFull)
    (lower : M.data.layers.bounds.ellLo = 1) (upper : M.data.layers.bounds.ellHi = 1)
    (noLinks : M.data.incidence.linkCount = 0)
    (labels : NormalizedLineLabeling M.data.incidence)
    (links : AdmissibleInitialLinkFactor (d := d) M.wellFormed labels parameters.epsilon)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : M.data.incidence.Definition73AtomLinearization) :
    ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        (∫⁻ initial in definition73PhysicalLabeledReductionTimeSet M.data parameters.epsilon
          parameters.tau labels (definition73RealAssociatedTimeDomain M.data.layers parameters.tau),
          initialSectorDensity parameters.epsilon f0 initial) ≤
      (grandCanonicalPartitionFunction d parameters.epsilon f0)⁻¹ *
        (ENNReal.ofReal (associatedIntegralEpsilonFactor d M.data parameters.epsilon) *
          ∫⁻ initial in definition73PhysicalLabeledReductionTimeSet M.data parameters.epsilon
            parameters.tau labels (definition73RealAssociatedTimeDomain M.data.layers parameters.tau),
            productDensity f0 initial) := by
  have original := firstLayer_initialSectorMass_le_fullRegularAssociatedLIntegral
    parameters hd two f0 finite M.wellFormed full lower upper noLinks labels links presentations schedule
  have scaled := mul_le_mul_right original (ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))))
  calc
    _ ≤ ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        ((grandCanonicalPartitionFunction d parameters.epsilon f0)⁻¹ *
          schedule.definition73FullRegularAssociatedLIntegral full M.wellFormed.linePathWellFormed
            presentations parameters.epsilon (fun input => ENNReal.ofReal
              (definition73RealTimeZeroExtension
                (definition73FullProofPlusMagnitudeInput full lower.symm.le labels parameters.tau
                  (actualMeasurableLayerApproximation parameters hd two f0 finite) links) input))) := scaled
    _ = (grandCanonicalPartitionFunction d parameters.epsilon f0)⁻¹ *
        (ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
          schedule.definition73FullRegularAssociatedLIntegral full M.wellFormed.linePathWellFormed
            presentations parameters.epsilon (fun input => ENNReal.ofReal
              (definition73RealTimeZeroExtension
                (definition73FullProofPlusMagnitudeInput full lower.symm.le labels parameters.tau
                  (actualMeasurableLayerApproximation parameters hd two f0 finite) links) input))) := by ac_rfl
    _ = _ := by
      rw [firstLayer_rootWeighted_fullRegularAssociatedLIntegral_eq_physicalSource
        parameters hd two f0 finite M s roots full lower upper noLinks labels links presentations schedule]

end
end Boltzmann.Estimates.Section6ActualFirstLayerTruncationMajorant
