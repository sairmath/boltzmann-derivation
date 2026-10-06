module

public import Boltzmann.HardSphere.Definition514AssociatedEventOrderGluing
public import Boltzmann.HardSphere.AssociatedReductionIsoAssembly

/-!
# Associated collision-incidence transport for Definition 5.14

This file transports side-sensitive collision incidence from one
literal projected component to the ambient associated trajectory.  The
selected particle and event time are preserved exactly.  Local collision
participation is lifted with only ambient admissibility on the event's time
window; no C-molecule prescription or empty overlap carrier is used.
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

/-- If a particle participates in a collision of its literal projected
trajectory, then its canonical ambient image participates at the same time.
Only ambient admissibility at that time is required. -/
theorem definition514ProjectedParticleParticipatesInCollisionAt_implies_ambient_of_admissibleOn
    {d : ℕ} {epsilon : ℝ} {times : Set ℝ≥0}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (admissible : AdmissibleTrajectoryOn epsilon trajectory times)
    (terminal : ℝ≥0) (hterminal : terminal ∈ times)
    (particle : Fin
      (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (hlocal : ParticleParticipatesInCollisionAt epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels trajectory) terminal particle) :
    ParticleParticipatesInCollisionAt epsilon trajectory terminal
      (definition514ComponentIndexEmbedding M Hprev ambientLabels part
        componentLabels particle) := by
  rcases hlocal with ⟨other, omega, hcollision⟩
  let embedding := definition514ComponentIndexEmbedding M Hprev ambientLabels
    part componentLabels
  have hparticle : VelocityDiscontinuousAt trajectory
      (embedding particle) terminal :=
    (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
      ambientLabels part componentLabels trajectory particle terminal).mp
        hcollision.discontinuities.first
  obtain ⟨ambientFirst, ambientSecond, ambientOmega, ambientCollision⟩ :=
    admissible.collisionLaw hterminal ⟨embedding particle, hparticle⟩
  rcases (ambientCollision.discontinuities.only
    (embedding particle)).mp hparticle with hfirst | hsecond
  · rw [hfirst]
    exact ⟨ambientSecond, ambientOmega, ambientCollision⟩
  · rw [hsecond]
    exact ⟨ambientFirst, -ambientOmega, ambientCollision.swap⟩

/-- Reindexing a maximal piece and collision occurrence along the same exact
horizon equality preserves and reflects side-sensitive touching. -/
theorem maximalPiece_collisionOccurrence_horizonCast_touchesCollisionOnSide_iff
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N}
    {sourceHorizon targetHorizon : ℝ≥0}
    (horizonEq : sourceHorizon = targetHorizon)
    (piece : MaximalTrajectoryLinearPiece trajectory sourceHorizon)
    (event : CollisionOccurrenceOn epsilon trajectory sourceHorizon)
    (side : Side) :
    ((maximalPieceHorizonCast horizonEq piece).1
      ).TouchesCollisionOnSide side
        (collisionOccurrenceHorizonCast horizonEq event) ↔
      piece.1.TouchesCollisionOnSide side event := by
  subst targetHorizon
  rfl

variable {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (componentReductions :
      (part : Option (Definition514SingleRoot M Hprev)) →
        LabeledAssociatedTopologicalReduction
          (definition514ComponentPart M Hprev part).data epsilon
          (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
            (componentLabels part) trajectory)
          layerWidth.1 (componentLabels part))

/-- The glued segment--piece equivalence retains the literal time carrier of
the component reduction's local maximal piece, across the exact associated
horizon cast and component trajectory projection. -/
@[simp]
theorem definition514GlueLabeledAssociatedReductionSegmentPieceEquiv_apply_times
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment) :
    (definition514GlueLabeledAssociatedReductionSegmentPieceEquiv M Hprev
      layerWidth ambientLabels componentLabels trajectory componentReductions
        (definition514ComponentMaximalSegmentFamilyEquiv M Hprev entry)
        ).1.times =
      ((componentReductions entry.1).reduction.segmentPieceEquiv entry.2
        ).1.times := by
  rcases entry with ⟨part, segment⟩
  simp only [definition514GlueLabeledAssociatedReductionSegmentPieceEquiv,
    Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply,
    definition514ProjectedMaximalPieceFamilyEquiv_apply_times,
    maximalPieceHorizonCast_times]

/-- Collision incidence from any one genuine component reduction transports
to the glued ambient segment and the glued ambient collision occurrence.
The conclusion uses C575's piece gluing and C579's cover-free collision-event
gluing literally. -/
theorem definition514GlueLabeledAssociatedReduction_component_collision_incidence
    (ambientAdmissible : AdmissibleTrajectoryOn epsilon trajectory
      (associatedReductionTimeWindow M.1.data layerWidth.1))
    (part : Option (Definition514SingleRoot M Hprev))
    (atom :
      (definition514ComponentPart M Hprev part).data.incidence.CollisionAtom)
    (segment :
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment)
    (side : Side)
    (hincidence : segment.IncidentAtOnSide atom.1 side) :
    (definition514GlueLabeledAssociatedReductionSegmentPieceEquiv M Hprev
      layerWidth ambientLabels componentLabels trajectory componentReductions
        (definition514ComponentMaximalSegmentFamilyEquiv M Hprev
          ⟨part, segment⟩)).1.TouchesCollisionOnSide side
      (definition514GlueLabeledAssociatedCollisionEquiv_of_componentReductions
        M Hprev layerWidth ambientLabels componentLabels trajectory
          componentReductions ambientAdmissible
            (definition514ComponentCollisionAtomFamilyEquiv M Hprev
              ⟨part, atom⟩)) := by
  let localPiece :=
    (componentReductions part).reduction.segmentPieceEquiv segment
  let localEvent :=
    (componentReductions part).reduction.events.collisionEquiv atom
  have hlocal := (componentReductions part).reduction.collision_incidence atom
    segment side hincidence
  have hpieceTimes :=
    definition514GlueLabeledAssociatedReductionSegmentPieceEquiv_apply_times
      M Hprev layerWidth ambientLabels componentLabels trajectory
        componentReductions ⟨part, segment⟩
  have hpieceParticle :=
    definition514GlueLabeledAssociatedReductionSegmentPieceEquiv_apply_particle
      M Hprev layerWidth ambientLabels componentLabels trajectory
        componentReductions ⟨part, segment⟩
  have heventTime :=
    definition514GlueLabeledAssociatedCollisionEquiv_of_componentReductions_apply_time
      M Hprev layerWidth ambientLabels componentLabels trajectory
        componentReductions ambientAdmissible ⟨part, atom⟩
  constructor
  · cases side <;>
      simpa only [TrajectoryLinearPiece.ApproachesTimeFromSide,
        hpieceTimes, heventTime] using hlocal.1
  · have hwindow : localEvent.time ∈
        associatedReductionTimeWindow M.1.data layerWidth.1 := by
      change localEvent.time ∈ Set.Icc 0
        (associatedTransportTime M.1.data layerWidth.1)
      rw [definition514Ambient_component_associatedTransportTime_eq M Hprev
        layerWidth.1 part]
      exact localEvent.time_mem_window
    have hparticipates :=
      definition514ProjectedParticleParticipatesInCollisionAt_implies_ambient_of_admissibleOn
        M Hprev ambientLabels part (componentLabels part) trajectory
          ambientAdmissible localEvent.time hwindow localPiece.1.particle hlocal.2
    rw [hpieceParticle, heventTime]
    exact hparticipates

/-- Ambient side-incidence forces the canonical C-atom and maximal-segment
preimages to lie in the same Definition-5.14 component slot. -/
theorem definition514CollisionIncidence_component_parts_eq
    (atomEntry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.CollisionAtom)
    (segmentEntry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment)
    (side : Side)
    (hincidence :
      (definition514ComponentMaximalSegmentFamilyEquiv M Hprev segmentEntry
        ).IncidentAtOnSide
      (definition514ComponentCollisionAtomFamilyEquiv M Hprev atomEntry).1
        side) :
    atomEntry.1 = segmentEntry.1 := by
  rcases atomEntry with ⟨atomPart, atom⟩
  rcases segmentEntry with ⟨segmentPart, segment⟩
  let ambientAtom :=
    definition514ComponentCollisionAtomFamilyEquiv M Hprev ⟨atomPart, atom⟩
  let ambientSegment :=
    definition514ComponentMaximalSegmentFamilyEquiv M Hprev
      ⟨segmentPart, segment⟩
  rcases hincidence with ⟨edge, hedgeSegment, hedgeAtom⟩
  have hatomOwner : definition514AmbientAtomOwnerComponent M ambientAtom.1 ∈
      definition514ActualComponentSet M Hprev atomPart := by
    simpa only [ambientAtom,
      definition514ComponentCollisionAtomFamilyEquiv_apply_val,
      definition514ComponentAtomFamilyEquiv_apply] using
        (definition514ComponentAtomEmbedding_owner_mem M Hprev atomPart atom.1)
  have hsegmentOwner : M.1.data.incidence.deletedClusterToMoleculeComponent
        (M.1.data.incidence.deletedClusterOfCSkeletonEdge ambientSegment) ∈
      definition514ActualComponentSet M Hprev segmentPart := by
    change M.1.data.incidence.deletedClusterToMoleculeComponent
        (M.1.data.incidence.deletedClusterOfCSkeletonEdge
          (definition514ComponentMaximalSegmentFamilyEquiv M Hprev
            ⟨segmentPart, segment⟩)) ∈
      definition514ActualComponentSet M Hprev segmentPart
    rw [definition514ComponentMaximalSegmentFamilyEquiv_apply]
    exact ((definition514ActualComponentRestriction M Hprev segmentPart
      ).cSkeletonEdgeEquivSelectedSource segment).2
  have hownerEq : definition514AmbientAtomOwnerComponent M ambientAtom.1 =
      M.1.data.incidence.deletedClusterToMoleculeComponent
        (M.1.data.incidence.deletedClusterOfCSkeletonEdge ambientSegment) := by
    calc
      definition514AmbientAtomOwnerComponent M ambientAtom.1 =
          M.1.data.incidence.moleculeComponentOfEdge edge :=
        (M.1.data.incidence
          |>.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
            M.1.wellFormed.atomsHaveTwoBottomPorts ambientAtom.1 side edge
              hedgeAtom).symm
      _ = M.1.data.incidence.deletedClusterToMoleculeComponent
          (M.1.data.incidence.deletedClusterOfEdge edge) := by rfl
      _ = M.1.data.incidence.deletedClusterToMoleculeComponent
          (M.1.data.incidence.deletedClusterOfCSkeletonEdge ambientSegment) :=
        congrArg M.1.data.incidence.deletedClusterToMoleculeComponent
          (M.1.data.incidence
            |>.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
              ambientSegment hedgeSegment)
  apply definition514ActualComponentSet_owner_unique M Hprev hatomOwner
  rw [hownerEq]
  exact hsegmentOwner

/-- Complete ambient collision incidence for the glued associated reduction.
Canonical carrier inverses identify the unique local component, the exact
restriction reflects incidence there, and the component transport theorem
supplies the physical side-touch conclusion. -/
theorem definition514GlueLabeledAssociatedReduction_collision_incidence
    (ambientAdmissible : AdmissibleTrajectoryOn epsilon trajectory
      (associatedReductionTimeWindow M.1.data layerWidth.1))
    (atom : M.1.data.incidence.CollisionAtom)
    (segment : M.1.data.incidence.MaximalOvSegment)
    (side : Side)
    (hincidence : segment.IncidentAtOnSide atom.1 side) :
    (definition514GlueLabeledAssociatedReductionSegmentPieceEquiv M Hprev
      layerWidth ambientLabels componentLabels trajectory componentReductions
        segment).1.TouchesCollisionOnSide side
      (definition514GlueLabeledAssociatedCollisionEquiv_of_componentReductions
        M Hprev layerWidth ambientLabels componentLabels trajectory
          componentReductions ambientAdmissible atom) := by
  generalize hatomEntry :
    (definition514ComponentCollisionAtomFamilyEquiv M Hprev).symm atom =
      atomEntry
  generalize hsegmentEntry :
    (definition514ComponentMaximalSegmentFamilyEquiv M Hprev).symm segment =
      segmentEntry
  have hatomRecover :
      definition514ComponentCollisionAtomFamilyEquiv M Hprev atomEntry = atom := by
    rw [← hatomEntry]
    exact (definition514ComponentCollisionAtomFamilyEquiv M Hprev
      ).apply_symm_apply atom
  have hsegmentRecover :
      definition514ComponentMaximalSegmentFamilyEquiv M Hprev segmentEntry =
        segment := by
    rw [← hsegmentEntry]
    exact (definition514ComponentMaximalSegmentFamilyEquiv M Hprev
      ).apply_symm_apply segment
  rw [← hatomRecover, ← hsegmentRecover] at hincidence ⊢
  have hparts := definition514CollisionIncidence_component_parts_eq M Hprev
    atomEntry segmentEntry side hincidence
  rcases atomEntry with ⟨atomPart, localAtom⟩
  rcases segmentEntry with ⟨segmentPart, localSegment⟩
  dsimp only at hparts
  subst segmentPart
  have hlocalIncidence : localSegment.IncidentAtOnSide localAtom.1 side := by
    let restriction := definition514ActualComponentRestriction M Hprev atomPart
    have hatomSource :
        (restriction.cAtomEquivSelectedSource localAtom).1.1 =
          definition514ComponentAtomEmbedding M Hprev atomPart localAtom.1 := by
      exact definition514ActualComponentRestriction_atom_source M Hprev
        atomPart localAtom.1
    apply (restriction.cSkeletonEdgeIncidentAtOnSide_iff localSegment localAtom
      side).mp
    unfold RawIncidence.CSkeletonEdgeIncidentAtOnSide
    rw [hatomSource]
    unfold RawIncidence.MaximalOvSegment.IncidentAtOnSide at hincidence
    simpa only [restriction,
      definition514ComponentMaximalSegmentFamilyEquiv_apply,
      definition514ComponentCollisionAtomFamilyEquiv_apply_val,
      definition514ComponentAtomFamilyEquiv_apply] using hincidence
  exact
    definition514GlueLabeledAssociatedReduction_component_collision_incidence
      M Hprev layerWidth ambientLabels componentLabels trajectory
        componentReductions ambientAdmissible atomPart localAtom localSegment
          side hlocalIncidence

end

end Boltzmann.HardSphere
