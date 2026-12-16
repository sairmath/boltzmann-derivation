module

public import Boltzmann.HardSphere.Section5ActualAECanonicalReduction
public import Boltzmann.Molecule.ComponentRestrictionAssociatedHistory
public import Boltzmann.Molecule.AssociatedReductionTrajectoryRecovery
public import Boltzmann.Molecule.AssociatedReductionResidualContact

/-!
# Genuine component histories of actual one-layer body reductions

Fixed-time collision nullity excludes only the two original endpoints on
one full-input conull set before ALL molecules and their witnesses. The
actual C-event clocks therefore belong to the original strict time domain.
Existing complete component restriction and associated-history assembly
then construct each genuine local reduction and identify its original
closed history with the retained particles of the actual ambient path.
There is no local reduction, regularity or history-agreement premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)

include positive in
private theorem admissible_shiftedRestriction
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (ordered : ∀ parent child, source.incidence.Parent parent child → state.2 child < state.2 parent)
    (distinct : Function.Injective state.2) (origin : ℝ) :
    let pulled := restriction.pullbackAllEdgeRealAssociatedState state
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm pulled
    AdmissibleTrajectory epsilon
      (restriction.targetWellFormed.linePathWellFormed.definition73AssembledTrajectory
        Identity.equivFin shifted.1 shifted.2) := by
  let pulled := restriction.pullbackAllEdgeRealAssociatedState state
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm pulled
  let localPresentations := restriction.targetWellFormed.definition73AtomBranchPresentationFamily
  have localRegular : ∀ atom, shifted ∈
      (localPresentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    apply ((localPresentations atom).definition73RegularContactStateSet_clockOrigin_iff
      epsilon origin shifted).mp
    rw [MeasurableEquiv.apply_symm_apply]
    exact (restriction.definition73RegularContactStateSet_pullback_iff
      (localPresentations atom) (presentations (restriction.atomEquiv.symm atom).1)
      state epsilon).mpr (regular _)
  apply restriction.targetWellFormed.linePathWellFormed.admissibleTrajectory_definition73AssembledTrajectory_of_allRegular
    Identity.equivFin localPresentations positive shifted localRegular
  · intro parent child related
    change state.2 (restriction.atomEquiv.symm child).1 - origin <
      state.2 (restriction.atomEquiv.symm parent).1 - origin
    apply sub_lt_sub_right
    exact ordered _ _ ((restriction.parent_iff (restriction.atomEquiv.symm parent)
      (restriction.atomEquiv.symm child)).mp (by simpa only [Equiv.apply_symm_apply] using related))
  · intro first second equal
    apply restriction.atomEquiv.symm.injective
    apply Subtype.ext
    apply distinct
    change state.2 (restriction.atomEquiv.symm first).1 - origin =
      state.2 (restriction.atomEquiv.symm second).1 - origin at equal
    linarith

/-- One original full-input conull set gives strict absolute event clocks
for every actual one-layer C-body witness. The original observation window
remains closed; fixed endpoint collisions are excluded by their proved
nullity, without changing a molecule's layer intervals. -/
theorem ae_allTopologicalMolecules_strictTimeDomain :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ) (M : Definition53OneLayerCMolecule N ell)
        (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau.1 M
          (moleculePartialTrajectory hd positive Lambda Gamma M initial)),
        witness.reduction.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain M.data.layers tau := by
  filter_upwards [ae_allSubset_noCollisionAt (N := N) hd positive Lambda Gamma 0,
    ae_allSubset_noCollisionAt (N := N) hd positive Lambda Gamma tau.1] with initial noZero noEnd
  intro ell M witness
  let raw := subsetRawTrajectory hd positive Lambda Gamma M.particleSet
    (definition51RestrictConfiguration M.particleSet initial)
  have paths : TrajectoryConjugate
      (moleculePartialTrajectory hd positive Lambda Gamma M initial) raw M.lineToSubsetIndexEquiv := by
    intro time particle
    rfl
  refine ⟨?_, fun _ _ related => witness.reduction.absoluteClockAtomTimes_lt_of_parent related⟩
  intro atom
  let event := witness.reduction.events.collisionEquiv ⟨atom, M.isCMolecule atom⟩
  have actual : CollisionAt epsilon raw event.time :=
    (paths.collisionAt_iff epsilon event.time).mp event.collisionAt
  have inWindow : event.time ≤ tau.1 := by
    simpa only [M.associatedTransportTime_eq] using event.time_mem_window.2
  have later : 0 < event.time := lt_of_le_of_ne zero_le (by
    intro equal
    exact noZero M.particleSet (equal.symm ▸ actual))
  have earlier : event.time < tau.1 := lt_of_le_of_ne inWindow (by
    intro equal
    exact noEnd M.particleSet (equal ▸ actual))
  have eventTime : witness.reduction.events.eventTime atom = event.time :=
    witness.reduction.events.collision_time ⟨atom, M.isCMolecule atom⟩
  have layer : (M.data.layers.atomLayer atom).1 = ell := by
    have bounds := Finset.mem_Icc.mp (M.data.layers.atomLayer atom).2
    have lower := M.lowestLayer_eq
    have upper := M.highestLayer_eq
    omega
  have laterReal : (0 : ℝ) < (event.time : ℝ) := by exact_mod_cast later
  have earlierReal : (event.time : ℝ) < (tau.1 : ℝ) := by exact_mod_cast earlier
  change (((M.data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) <
      witness.reduction.absoluteClockAtomTimes atom ∧
    witness.reduction.absoluteClockAtomTimes atom < ((M.data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
  simp only [AssociatedTopologicalReduction.absoluteClockAtomTimes,
    AssociatedTopologicalReduction.realClockOrigin, eventTime, layer, M.lowestLayer_eq]
  constructor <;> nlinarith

/-- Every complete component restriction of an actual body molecule has a
constructed associated reduction with its original particle names, and its
closed history is precisely the actual ambient history on retained lines.
All restrictions and all witnesses are quantified AFTER one initial AE set.
This constructs the restricted history; identification with the independently
selected truncated subsystem is a separate dynamical comparison. -/
theorem ae_allTopologicalMolecules_componentHistory :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ) (M : Definition53OneLayerCMolecule N ell)
        (_witness : TopologicalMoleculeWitness (epsilon := epsilon) tau.1 M
          (moleculePartialTrajectory hd positive Lambda Gamma M initial))
        (target : MoleculeData) (components : Finset M.data.incidence.MoleculeComponent)
        (restriction : ComponentRestrictionRealization M.data target components),
        ∃ (gamma : RawTrajectory d target.incidence.lineCount)
          (actual : AssociatedTopologicalReduction target epsilon gamma tau.1),
          AdmissibleTrajectory epsilon gamma ∧
          actual.lineParticleEquiv = Identity.equivFin ∧
          actual.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
          ∀ query ≤ tau.1, ∀ line : target.incidence.Line,
            gamma query (Identity.equivFin line) =
              moleculePartialTrajectory hd positive Lambda Gamma M initial query
                (Identity.equivFin (restriction.lineEquiv.symm line).1) := by
  filter_upwards [ae_allTopologicalMolecules_strictTimeDomain (N := N)
    hd positive Lambda Gamma tau] with initial strict
  intro ell M witness target components restriction
  let r := witness.reduction
  let state := (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)
  let presentations := M.wellFormed.definition73AtomBranchPresentationFamily
  have lowest : 1 ≤ M.data.layers.bounds.ellLo := by
    rw [M.lowestLayer_eq]
    exact M.layer_positive
  obtain ⟨actual, named, _phases, times, reads⟩ :=
    restriction.exists_pullbackAllEdgeRealAssociatedState_associatedHistory hd positive tau lowest
      state presentations (r.absoluteClock_regularContact_of_isCMolecule presentations M.isCMolecule)
      (strict ell M witness) (r.absoluteClockAtomTimes_injective_of_isCMolecule M.isCMolecule)
      r.lineParticleEquiv Identity.equivFin
  refine ⟨_, actual, ?_, named, ?_, ?_⟩
  · exact admissible_shiftedRestriction positive restriction state presentations
      (r.absoluteClock_regularContact_of_isCMolecule presentations M.isCMolecule)
      (strict ell M witness).2 (r.absoluteClockAtomTimes_injective_of_isCMolecule M.isCMolecule) _
  · rw [times]
    exact restriction.pullbackRealAtomTimes_mem_realAssociatedTimeDomain tau state.2 (strict ell M witness)
  intro query bounded line
  have inWindow : query ∈ associatedReductionTimeWindow M.data tau.1 := by
    simpa only [associatedReductionTimeWindow, M.associatedTransportTime_eq] using
      (show query ∈ Set.Icc 0 tau.1 from ⟨zero_le, bounded⟩)
  have origin : (((((M.data.layers.bounds.ellLo - 1 : ℕ) : ℝ≥0) * tau.1) : ℝ≥0) : ℝ) =
      r.realClockOrigin := by
    simp only [NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub lowest, Nat.cast_one,
      AssociatedTopologicalReduction.realClockOrigin]
  have recovered := congrFun (r.eqOn_definition73AssembledTrajectory_absoluteClock_symm inWindow)
    (r.lineParticleEquiv (restriction.lineEquiv.symm line).1)
  have read := reads query line
  rw [origin] at read
  have same := read.trans recovered.symm
  rw [witness.lineParticleEquiv_eq] at same
  simpa only [origin] using same

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
