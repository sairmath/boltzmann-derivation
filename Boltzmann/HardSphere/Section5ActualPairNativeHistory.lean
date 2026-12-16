module

public import Boltzmann.HardSphere.Section5ActualAEComposedAdmissibility
public import Boltzmann.HardSphere.Section5TopologicalClusterAdmissibility
public import Boltzmann.HardSphere.Section5TopologicalInteractions
public import Boltzmann.HardSphere.Section5ActualAERawGateRelabel

/-!
# The actual composed pair in the two original molecule coordinates

The original disjoint subset charts give the exact native append, before
any event witness is chosen. Actual subset certificates provide global
regularity. On BODY support, the already proved original atom-time
separation gives disjoint velocity events on the entire closed window.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Native complete molecule particle blocks identify with the actual union. -/
def actualPairNativeParticleEquiv {N ell : ℕ} (molecules : Definition53DisjointMoleculePair N ell) :
    Fin (molecules.first.data.incidence.lineCount + molecules.second.data.incidence.lineCount) ≃
      Fin (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Identity.equivFin.symm.trans molecules.first.lineLabelEquiv)
      (Identity.equivFin.symm.trans molecules.second.lineLabelEquiv)).trans
      ((Equiv.Finset.union molecules.first.particleSet molecules.second.particleSet
        molecules.particleSets_disjoint).trans molecules.unionLabelEquivFin))

/-- The first original particle block keeps its actual union label. -/
theorem actualPairNativeParticleEquiv_first {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell)
    (index : Fin molecules.first.data.incidence.lineCount)
  : actualPairNativeParticleEquiv molecules (Fin.castAdd _ index) =
      molecules.unionLabelEquivFin (molecules.firstLabelInUnion
        (molecules.first.lineLabelEquiv (Identity.equivFin.symm index))) := by
    simp only [actualPairNativeParticleEquiv, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl]
    apply congrArg molecules.unionLabelEquivFin
    apply Subtype.ext
    exact congrArg Subtype.val (Equiv.Finset.union_inl molecules.particleSets_disjoint _)

/-- The second original particle block keeps its actual union label. -/
theorem actualPairNativeParticleEquiv_second {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell)
    (index : Fin molecules.second.data.incidence.lineCount)
  : actualPairNativeParticleEquiv molecules (Fin.natAdd _ index) =
      molecules.unionLabelEquivFin (molecules.secondLabelInUnion
        (molecules.second.lineLabelEquiv (Identity.equivFin.symm index))) := by
    simp only [actualPairNativeParticleEquiv, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr]
    apply congrArg molecules.unionLabelEquivFin
    apply Subtype.ext
    exact congrArg Subtype.val (Equiv.Finset.union_inr molecules.particleSets_disjoint _)

/-- The composed physical path is precisely the native append under the
original particle chart, at all times and for all inputs. -/
theorem actualPairNative_conjugate
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (molecules : Definition53DisjointMoleculePair N ell)
    (initial : Definition51FullConfiguration d N) :
    TrajectoryConjugate
      (toyAppendTrajectory (moleculePartialTrajectory hd positive Lambda Gamma molecules.first initial)
        (moleculePartialTrajectory hd positive Lambda Gamma molecules.second initial))
      (composedUnionTrajectory hd positive Lambda Gamma molecules initial)
      (actualPairNativeParticleEquiv molecules) := by
  intro time particle
  refine Fin.addCases (fun index => ?_) (fun index => ?_) particle
  · have indexMap := actualPairNativeParticleEquiv_first molecules index
    rw [toyAppendTrajectory_castAdd, indexMap,
      composedTrajectory_firstLabel hd positive Lambda Gamma molecules initial time]
    rfl
  · have indexMap := actualPairNativeParticleEquiv_second molecules index
    rw [toyAppendTrajectory_natAdd, indexMap,
      composedTrajectory_secondLabel hd positive Lambda Gamma molecules initial time]
    rfl

/-- Actual molecule representatives are regular at every query on one
ambient conull set, uniformly over all molecule descriptions. -/
theorem ae_moleculePartialTrajectory_regular_allMolecules
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ) (M : Definition53OneLayerCMolecule N ell) (query : ℝ≥0),
        RegularTrajectoryOn epsilon (moleculePartialTrajectory hd positive Lambda Gamma M initial) query := by
  filter_upwards [ae_allSubset_certificates (N := N) hd positive Lambda Gamma] with initial certificates
  intro ell M query
  obtain ⟨certificate, same, regular⟩ := certificates M.particleSet
  have native : RegularTrajectoryOn epsilon
      (subsetRawTrajectory hd positive Lambda Gamma M.particleSet
        (definition51RestrictConfiguration M.particleSet initial)) query := by
    simpa only [same] using regular query
  have conjugate : TrajectoryConjugate
      (moleculePartialTrajectory hd positive Lambda Gamma M initial)
      (subsetRawTrajectory hd positive Lambda Gamma M.particleSet
        (definition51RestrictConfiguration M.particleSet initial)) M.lineToSubsetIndexEquiv := by
    intro time particle
    rfl
  exact conjugate.symm.section5_regularTrajectoryOn_map native

/-- On original BODY witnesses, original atom-time separation excludes
simultaneous actual velocity events throughout the closed pair window. -/
theorem ae_actualPairNative_disjoint_closedEvents
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (molecules : Definition53DisjointMoleculePair N ell) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (_context : EdgeContext hd positive Lambda Gamma tau molecules initial),
        Disjoint
          (velocityDiscontinuityTimes (moleculePartialTrajectory hd positive Lambda Gamma molecules.first initial) ∩ Set.Icc 0 tau)
          (velocityDiscontinuityTimes (moleculePartialTrajectory hd positive Lambda Gamma molecules.second initial) ∩ Set.Icc 0 tau) := by
  filter_upwards [ae_disjointWitnesses_atom_times_ne hd positive
    (tau := tau) (Lambda := Lambda) (Gamma := Gamma) molecules] with initial separate
  intro context
  apply Set.disjoint_left.mpr
  intro time firstJump secondJump
  have firstWindow : time ∈ associatedReductionTimeWindow molecules.first.data tau := by
    simpa only [associatedReductionTimeWindow, molecules.first.associatedTransportTime_eq] using firstJump.2
  have secondWindow : time ∈ associatedReductionTimeWindow molecules.second.data tau := by
    simpa only [associatedReductionTimeWindow, molecules.second.associatedTransportTime_eq] using secondJump.2
  let firstEvent : CollisionOccurrenceOn epsilon
      (moleculePartialTrajectory hd positive Lambda Gamma molecules.first initial)
      (associatedTransportTime molecules.first.data tau) :=
    ⟨time, firstWindow, context.firstReduction.reduction.trajectoryAdmissible.collisionLaw firstWindow firstJump.1⟩
  let secondEvent : CollisionOccurrenceOn epsilon
      (moleculePartialTrajectory hd positive Lambda Gamma molecules.second initial)
      (associatedTransportTime molecules.second.data tau) :=
    ⟨time, secondWindow, context.secondReduction.reduction.trajectoryAdmissible.collisionLaw secondWindow secondJump.1⟩
  obtain ⟨firstAtom, firstSame⟩ := context.firstReduction.reduction.events.collisionEquiv.surjective firstEvent
  obtain ⟨secondAtom, secondSame⟩ := context.secondReduction.reduction.events.collisionEquiv.surjective secondEvent
  apply separate context.firstReduction context.secondReduction firstAtom.1 secondAtom.1
  rw [context.firstReduction.reduction.events.collision_time firstAtom,
    context.secondReduction.reduction.events.collision_time secondAtom, firstSame, secondSame]
  rfl

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
