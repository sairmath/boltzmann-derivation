module

public import Boltzmann.HardSphere.ModifiedFlowFiberTransportAECongruence
public import Boltzmann.HardSphere.ExactPenroseEquation529
public import Boltzmann.HardSphere.Proposition512SubsetConfigurationMeasure

/-!
# AE congruence on the actual retained physical subset

The retained chart uses the boundary's ACTUAL physical line labels followed
by `Identity.equivFin`, not a cardinality-based replacement of that labeling.
Both directions preserve product phase volume by finite-coordinate
reindexing. These are proved properties of the existing chart, not new
measure assumptions.

The existing raw-flow integral law then transfers normalized fiber-transport
AE congruence to the SAME `transportOnRetainedPhase`. Its all-density version
has one selected-output AE set before every density. The boundary's existing
universal raw summability supplies the two literal weighted fiber sums.

Integral preservation remains an explicit hypothesis on the very dynamics
stored in the associated transport. No such property is established here
for arbitrary prescribed dynamics. No complete ambient lift, arbitrary
frozen-complement section, PAPER/certified equality, or physical component
operator identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)

/-- The EXISTING retained physical-to-normalized chart preserves the exact
product phase volume using its own literal line-label equivalence. -/
theorem measurePreserving_retainedPhaseEquiv :
    MeasurePreserving realization.retainedPhaseEquiv := by
  let labels := realization.equation510Boundary.ambient.lineLabelEquiv.symm.trans
    Identity.equivFin
  have source := MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Fin realization.retained.molecule.data.incidence.lineCount =>
      Boltzmann.PhasePoint d) labels
  refine source.congr ?_ ?_
  · change Measurable (fun z : realization.RetainedPhase =>
      fun i => z (labels.symm i))
    fun_prop
  · filter_upwards [] with z
    funext i
    simp [retainedPhaseEquiv, finiteLabelConfigurationEquiv, labels,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- The inverse of the SAME retained chart preserves volume as well; no
new canonical relabeling or subset cardinality identification is introduced. -/
theorem measurePreserving_retainedPhaseEquiv_symm :
    MeasurePreserving realization.retainedPhaseEquiv.symm := by
  let labels := realization.equation510Boundary.ambient.lineLabelEquiv.symm.trans
    Identity.equivFin
  have source := MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Definition51SubsetLabel
        realization.equation510Boundary.ambient.particleSet => Boltzmann.PhasePoint d)
    labels.symm
  refine source.congr ?_ ?_
  · change Measurable
      (fun z : Boltzmann.Configuration d
          realization.retained.molecule.data.incidence.lineCount =>
        fun label => z (labels label))
    fun_prop
  · filter_upwards [] with z
    funext label
    simp [retainedPhaseEquiv, finiteLabelConfigurationEquiv, labels,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- Input AE equality on the original retained physical subset is preserved
by the SAME retained transport, conditional on its stored raw-flow integral law. -/
theorem transportOnRetainedPhase_ae_eq_of_preservesL1Integral
    (preservesIntegral : ModifiedFlowPreservesL1Integral
      realization.associated.flow.dynamics.realization)
    (first second : realization.RetainedPhase → ℝ)
    (equal : first =ᵐ[volume] second) :
    realization.transportOnRetainedPhase first =ᵐ[volume]
      realization.transportOnRetainedPhase second := by
  have normalizedEqual :
      (fun input => first (realization.retainedPhaseEquiv.symm input)) =ᵐ[volume]
        (fun input => second (realization.retainedPhaseEquiv.symm input)) :=
    realization.measurePreserving_retainedPhaseEquiv_symm.quasiMeasurePreserving.ae equal
  have normalizedGood := modifiedFlowOperator_ae_eq_of_preservesL1Integral
    realization.associated.flow.dynamics.realization preservesIntegral
    (associatedTransportTime realization.retained.molecule.data tau.1)
    (fun input => first (realization.retainedPhaseEquiv.symm input))
    (fun input => second (realization.retainedPhaseEquiv.symm input))
    (realization.associated.rawSummable _)
    (realization.associated.rawSummable _) normalizedEqual
  exact realization.measurePreserving_retainedPhaseEquiv.quasiMeasurePreserving.ae
    normalizedGood

/-- One ORIGINAL retained-output AE set works for ALL retained densities.
The same chart and raw transport are used on both sides, and existing
boundary summability supplies every actual weighted fiber sum. -/
theorem transportOnRetainedPhase_mul_ae_eq_forall_of_preservesL1Integral
    (preservesIntegral : ModifiedFlowPreservesL1Integral
      realization.associated.flow.dynamics.realization)
    (first second : realization.RetainedPhase → ℝ)
    (equal : first =ᵐ[volume] second) :
    ∀ᵐ output : realization.RetainedPhase ∂volume,
      ∀ density : realization.RetainedPhase → ℝ,
        realization.transportOnRetainedPhase
            (fun input => first input * density input) output =
          realization.transportOnRetainedPhase
            (fun input => second input * density input) output := by
  have normalizedEqual :
      (fun input => first (realization.retainedPhaseEquiv.symm input)) =ᵐ[volume]
        (fun input => second (realization.retainedPhaseEquiv.symm input)) :=
    realization.measurePreserving_retainedPhaseEquiv_symm.quasiMeasurePreserving.ae equal
  have normalizedGood := modifiedFlowOperator_mul_ae_eq_forall_of_preservesL1Integral
    realization.associated.flow.dynamics.realization preservesIntegral
    (associatedTransportTime realization.retained.molecule.data tau.1)
    (fun input => first (realization.retainedPhaseEquiv.symm input))
    (fun input => second (realization.retainedPhaseEquiv.symm input)) normalizedEqual
  filter_upwards
    [realization.measurePreserving_retainedPhaseEquiv.quasiMeasurePreserving.ae
      normalizedGood] with output good
  intro density
  exact good (fun input => density (realization.retainedPhaseEquiv.symm input))
    (realization.associated.rawSummable _)
    (realization.associated.rawSummable _)

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
