module

public import Boltzmann.HardSphere.Definition514ProjectedTopologicalReductionSplit
public import Boltzmann.HardSphere.Definition514LabeledAssociatedSupportFactorization

/-!
# Actual-flow labeled associated indicator factorization for Definition 5.14

the labeled associated-support factorization proves the exact pointwise decomposition of label-compatible associated
support on the literal projected component trajectories.  the projected topological-reduction split identifies
those projected trajectories with the genuine selected component prescribed
flows at the normalized component reads.  This file combines the two facts.

The ambient admissibility conjunct in the labeled associated-support factorization is discharged by the genuine
modified-dynamics certificate, including its derived global free-flight law.
Consequently the resulting semantic factorization has no additional
topological-reduction hypothesis.  Feeding it into the ambient reduction-indicator factorization gives the exact
finite product equality for the corresponding zero-one indicators.

The predicates here are the explicit label-compatible associated-reduction
predicates.  No converse from the bare associated support is asserted, and
no identification with equation (5.59), equation (5.60), or Proposition 5.16
is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (context : CMoleculePrescriptionContext d M.1.data epsilon layerWidth.1)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (ambientRealization : ModifiedDynamicsRealization epsilon
      (moleculePrescribedGoverningProperty context ambientLabels))
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : (part : Option (Definition514SingleRoot M Hprev)) →
      CMoleculePrescriptionContext d
        (definition514ComponentPart M Hprev part).data epsilon layerWidth.1)
    (hclosure : ∀ part z,
      Definition514ComponentReductionClosedUnderRestriction M Hprev context
        ambientLabels ambientRealization part (componentLabels part) z
          (localContext part))
    (hwellDefined : ∀ part localZ,
      ModifiedDynamicsWellDefinedAt epsilon
        (moleculePrescribedGoverningProperty (localContext part)
          (componentLabels part)) localZ)

include hwellDefined

/-- The genuine ambient prescribed flow has label-compatible associated
support exactly when all genuine selected component prescribed flows have the
corresponding support at their normalized component reads. -/
theorem definition514MoleculeLabeledAssociatedReductionFactorizesOverComponents :
    Definition514MoleculeReductionFactorizesOverComponents M Hprev context
      ambientLabels ambientRealization componentLabels base localContext
        (fun part => hclosure part base)
        (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
          epsilon layerWidth ambientLabels)
        (fun part =>
          reducesByLabeledAssociatedTopologicalReductionCertificate d
            (definition514ComponentPart M Hprev part).data epsilon layerWidth
              (componentLabels part)) := by
  intro z
  have hambientAdmissible :
      AdmissibleTrajectoryOn epsilon
        (ambientRealization.certificate z).trajectory
        (associatedReductionTimeWindow M.1.data layerWidth.1) :=
    admissibleTrajectoryOn_of_admissibleTrajectory
      (ambientRealization.certificate z).admissible
      (ambientRealization.certificate z).freeFlightTrajectory _
  constructor
  · intro hambient
    have hcomponents :=
      (definition514LabeledAssociatedSupport_iff_ambientAdmissible_and_componentSupports
        M Hprev layerWidth ambientLabels componentLabels
          (ambientRealization.certificate z).trajectory).mp hambient
    intro part
    rw [definition514ComponentCertifiedPrescribedFlow_trajectory_eq_projected
      M Hprev layerWidth context ambientLabels ambientRealization
        componentLabels base localContext hclosure hwellDefined z part]
    exact hcomponents.2 part
  · intro hcomponents
    apply
      (definition514LabeledAssociatedSupport_iff_ambientAdmissible_and_componentSupports
        M Hprev layerWidth ambientLabels componentLabels
          (ambientRealization.certificate z).trajectory).mpr
    refine ⟨hambientAdmissible, ?_⟩
    intro part
    rw [← definition514ComponentCertifiedPrescribedFlow_trajectory_eq_projected
      M Hprev layerWidth context ambientLabels ambientRealization
        componentLabels base localContext hclosure hwellDefined z part]
    exact hcomponents part

/-- Exact zero-one indicator product equality on the genuine ambient and
selected component prescribed flows, for the explicit label-compatible
associated-reduction predicates. -/
theorem definition514MoleculeLabeledAssociatedReductionIndicator_product_eq_ambient
    (z : Configuration d M.1.data.incidence.lineCount) :
    (∏ part,
      moleculeReductionIndicator
        (definition514ComponentCertifiedPrescribedFlow M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            (fun p => hclosure p base) part)
        (reducesByLabeledAssociatedTopologicalReductionCertificate d
          (definition514ComponentPart M Hprev part).data epsilon layerWidth
            (componentLabels part))
        (definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels
          part (componentLabels part) z)) =
      moleculeReductionIndicator
        (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
          ambientRealization)
        (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
          epsilon layerWidth ambientLabels) z := by
  exact definition514MoleculeReductionIndicator_product_eq_ambient M Hprev
    context ambientLabels ambientRealization componentLabels base localContext
      (fun part => hclosure part base)
      (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
        epsilon layerWidth ambientLabels)
      (fun part =>
        reducesByLabeledAssociatedTopologicalReductionCertificate d
          (definition514ComponentPart M Hprev part).data epsilon layerWidth
            (componentLabels part))
      (definition514MoleculeLabeledAssociatedReductionFactorizesOverComponents
        M Hprev layerWidth context ambientLabels ambientRealization
          componentLabels base localContext hclosure hwellDefined) z

end

end Boltzmann.HardSphere
