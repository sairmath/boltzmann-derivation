module

public import Boltzmann.HardSphere.Definition514AssociatedCollisionIncidenceTransport
public import Boltzmann.HardSphere.Definition514AssociatedOverlapIncidenceTransport

/-!
# Reverse gluing of Definition 5.14 labeled associated reductions

Genuine labeled associated reductions of the canonical residual component
and every single-root component glue to a labeled associated reduction of the
ambient Definition-5.7 F-molecule, provided the ambient trajectory is
admissible on the common associated time window.  This last premise is the
same ambient-admissibility field required by the target reduction itself; all
collision occurrence coverage is derived from the local reductions.

The construction preserves the literal source carriers, normalized particle
charts, shifted physical layer windows, the exact collision-time equivalence,
the overlap-occurrence embedding, side incidence, parent order, and same-line
particle ownership.  It applies
at arbitrary positive physical layers and retains nonempty O-atom carriers.
It is a pointwise support theorem, not equation (5.59), equation (5.60), or
Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

variable {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (ambientAdmissible : AdmissibleTrajectoryOn epsilon trajectory
      (associatedReductionTimeWindow M.1.data layerWidth.1))
    (componentReductions :
      (part : Option (Definition514SingleRoot M Hprev)) →
        LabeledAssociatedTopologicalReduction
          (definition514ComponentPart M Hprev part).data epsilon
          (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
            (componentLabels part) trajectory)
          layerWidth.1 (componentLabels part))

/-- Assemble the full ambient labeled associated reduction from its exact
Definition-5.14 component reductions. -/
def definition514GlueLabeledAssociatedReduction :
    LabeledAssociatedTopologicalReduction M.1.data epsilon trajectory
      layerWidth.1 ambientLabels where
  reduction :=
    { dimension_at_least_two :=
        (componentReductions none).reduction.dimension_at_least_two
      lowestLayerPositive := by
        have hbounds :=
          (definition514ActualComponentRestriction M Hprev none).bounds_eq
        rw [hbounds]
        exact (componentReductions none).reduction.lowestLayerPositive
      epsilon_pos := (componentReductions none).reduction.epsilon_pos
      tau_pos := (componentReductions none).reduction.tau_pos
      moleculeWellFormed := M.1.wellFormed
      trajectoryAdmissible := ambientAdmissible
      segmentPieceEquiv :=
        definition514GlueLabeledAssociatedReductionSegmentPieceEquiv M Hprev
          layerWidth ambientLabels componentLabels trajectory componentReductions
      events :=
        definition514GlueLabeledAssociatedAtomEventCorrespondence_of_componentReductions
          M Hprev layerWidth ambientLabels componentLabels trajectory
            componentReductions ambientAdmissible
      collision_incidence := by
        intro atom segment side hincidence
        exact definition514GlueLabeledAssociatedReduction_collision_incidence
          M Hprev layerWidth ambientLabels componentLabels trajectory
            componentReductions ambientAdmissible atom segment side hincidence
      overlap_incidence := by
        intro atom segment side hincidence
        exact definition514GlueLabeledAssociatedReduction_overlap_incidence
          M Hprev layerWidth ambientLabels componentLabels trajectory
            componentReductions ambientAdmissible atom segment side hincidence
      parent_time_order := by
        intro parent child hparent
        exact definition514GlueLabeledAssociatedEventTime_parent_order M Hprev
          layerWidth ambientLabels componentLabels trajectory componentReductions
            hparent
      sameLine_sameParticle := by
        intro first second hsame
        exact
          definition514GlueLabeledAssociatedReduction_sameLine_sameParticle
            M Hprev layerWidth ambientLabels componentLabels trajectory
              componentReductions first second hsame
      layer_time := by
        intro atom
        exact definition514GlueLabeledAssociatedEventTime_layer M Hprev
          layerWidth ambientLabels componentLabels trajectory componentReductions
            atom }
  matchesLabels :=
    definition514GlueLabeledAssociatedReductionSegmentPieceEquiv_matchesLabels
      M Hprev layerWidth ambientLabels componentLabels trajectory
        componentReductions

/-- Pointwise reverse support implication.  The family premise retains each
literal projected component trajectory and its independently supplied
normalized chart; no cardinality-only replacement is made. -/
theorem definition514LabeledAssociatedSupport_of_ambientAdmissible_and_componentSupports
    (ambientAdmissible : AdmissibleTrajectoryOn epsilon trajectory
      (associatedReductionTimeWindow M.1.data layerWidth.1))
    (componentSupport :
      ∀ part : Option (Definition514SingleRoot M Hprev),
        reducesByLabeledAssociatedTopologicalReductionCertificate d
          (definition514ComponentPart M Hprev part).data epsilon layerWidth
          (componentLabels part)
          (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
            (componentLabels part) trajectory)) :
    reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
      epsilon layerWidth ambientLabels trajectory := by
  let reductions :
      (part : Option (Definition514SingleRoot M Hprev)) →
        LabeledAssociatedTopologicalReduction
          (definition514ComponentPart M Hprev part).data epsilon
          (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
            (componentLabels part) trajectory)
          layerWidth.1 (componentLabels part) :=
    fun part => Classical.choice (componentSupport part)
  exact ⟨definition514GlueLabeledAssociatedReduction M Hprev layerWidth
    ambientLabels componentLabels trajectory ambientAdmissible reductions⟩

end

end Boltzmann.HardSphere
