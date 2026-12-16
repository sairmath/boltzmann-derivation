module

public import Boltzmann.Molecule.CompletedCandidateGridParticleReadback

/-!
# A candidate's own strict time domain inside mixed original geometry

Each actual C event of the incoming-history candidate is matched through
its physical collision occurrence to an original whole collision atom.
The original whole strict D places that actual event strictly inside one
local physical layer. The candidate's own closed prescribed window must
have the same index, including its partial last layer. Thus its OWN clocks
satisfy the complete strict associated domain.

The original whole molecule may contain both C and O atoms. No relative
incidence, alias identity, completed-atom bijection, candidate-domain
premise or additional genericity set is used. Parent order is already part
of the actual candidate geometry. Grid extension and count normalization
then retain this proved domain through their unchanged clock readers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem strict_band_index
    {j k : ℕ} {width time : ℝ} (positive : 0 < width)
    (actual : ((j : ℝ) - 1) * width < time ∧ time < (j : ℝ) * width)
    (candidate : ((k : ℝ) - 1) * width ≤ time ∧ time ≤ (k : ℝ) * width) : j = k := by
  have lower : k ≤ j := by
    by_contra denied
    have bound : (j : ℝ) ≤ (k : ℝ) - 1 := by
      have cast : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show j + 1 ≤ k by omega)
      linarith
    have multiplied := mul_le_mul_of_nonneg_right bound positive.le
    exact (not_lt_of_ge (candidate.1.trans' multiplied)) actual.2
  have upper : j ≤ k := by
    by_contra denied
    have bound : (k : ℝ) ≤ (j : ℝ) - 1 := by
      have cast : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show k + 1 ≤ j by omega)
      linarith
    have multiplied := mul_le_mul_of_nonneg_right bound positive.le
    exact (not_lt_of_ge (candidate.2.trans multiplied)) actual.1
  omega

private theorem local_strict_band
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (atom : ambient.incidence.Atom) :
    ((((ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo + 1 : ℕ) : ℝ) - 1) * (tau.1 : ℝ) <
        (whole.events.eventTime atom : ℝ) ∧
      (whole.events.eventTime atom : ℝ) <
        (((ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo + 1 : ℕ) : ℝ) * (tau.1 : ℝ) := by
  have raw := domain.1 atom
  change (((ambient.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) <
      (whole.events.eventTime atom : ℝ) + ((ambient.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) ∧
    (whole.events.eventTime atom : ℝ) + ((ambient.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) <
      ((ambient.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) at raw
  rw [Nat.cast_add, Nat.cast_sub (ambient.layers.atomLayer atom).lower_le, Nat.cast_one]
  constructor <;> nlinarith [raw.1, raw.2]


/-- The actual original collision geometry and its strict whole D imply
the candidate's own strict domain, without requiring the whole to be C-only. -/
theorem CompletedPrescribedCMoleculeReductionCandidate.eventTimes_mem_realAssociatedTimeDomain_of_actualReduction
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau) :
    (fun atom => (candidate.reduction.events.eventTime atom : ℝ)) ∈
      definition73RealAssociatedTimeDomain candidate.data.layers tau := by
  refine ⟨?_, ?_⟩
  · intro atom
    let collisionAtom : candidate.data.incidence.CollisionAtom := ⟨atom, candidate.isCMolecule atom⟩
    let event := candidate.reduction.events.collisionEquiv collisionAtom
    have past := (collisionAt_historyFreeContinuation_iff admissible query event.time).mp event.collisionAt
    let original : CollisionOccurrenceOn epsilon gamma (associatedTransportTime ambient tau.1) :=
      ⟨event.time, ⟨zero_le, past.1.le.trans bounded⟩, past.2⟩
    let actual := whole.events.collisionEquiv.symm original
    have same : whole.events.eventTime actual.1 = candidate.reduction.events.eventTime atom := by
      calc
        whole.events.eventTime actual.1 = (whole.events.collisionEquiv actual).time :=
          whole.events.collision_time actual
        _ = original.time := congrArg (fun occurrence :
            CollisionOccurrenceOn epsilon gamma (associatedTransportTime ambient tau.1) => occurrence.time)
          (whole.events.collisionEquiv.apply_symm_apply original)
        _ = candidate.reduction.events.eventTime atom :=
          (candidate.reduction.events.collision_time collisionAtom).symm
    have strict := local_strict_band whole domain actual.1
    rw [same] at strict
    have windows := candidate.reduction.layer_time atom
    have closed : (((((candidate.data.layers.atomLayer atom).1 - 1 : ℕ) : ℝ≥0) * tau.1) ≤
        candidate.reduction.events.eventTime atom) ∧
        candidate.reduction.events.eventTime atom ≤
          (((candidate.data.layers.atomLayer atom).1 : ℝ≥0) * tau.1) := by
      by_cases early : (candidate.data.layers.atomLayer atom).1 < candidate.data.layers.bounds.ellHi
      · simpa only [prescribedLayerTimeWindow, ite_eq_left early, layerTimeWindow, Set.mem_Icc] using windows
      · have last : (candidate.data.layers.atomLayer atom).1 = candidate.data.layers.bounds.ellHi :=
          le_antisymm (candidate.data.layers.atomLayer atom).le_upper (le_of_not_gt early)
        simp only [prescribedLayerTimeWindow, ite_eq_right early, Set.mem_Icc] at windows
        constructor
        · simpa only [last] using windows.1
        · simpa only [last] using windows.2.trans candidate.reduction.terminal_in_band.2.2
    have positiveIndex : 1 ≤ (candidate.data.layers.atomLayer atom).1 :=
      candidate.reduction.firstLayer_eq_one ▸ (candidate.data.layers.atomLayer atom).lower_le
    have closedReal : (((candidate.data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) ≤
        (candidate.reduction.events.eventTime atom : ℝ) ∧
        (candidate.reduction.events.eventTime atom : ℝ) ≤
          ((candidate.data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) := by
      have lower : ((((candidate.data.layers.atomLayer atom).1 - 1 : ℕ) : ℝ) * (tau.1 : ℝ)) ≤
          (candidate.reduction.events.eventTime atom : ℝ) := by exact_mod_cast closed.1
      rw [Nat.cast_sub positiveIndex, Nat.cast_one] at lower
      exact ⟨lower, by exact_mod_cast closed.2⟩
    have sameLayer := strict_band_index (show (0 : ℝ) < tau.1 by exact_mod_cast tau.2) strict closedReal
    rw [sameLayer] at strict
    exact strict
  · intro parent child related
    exact_mod_cast candidate.reduction.parent_time_order related

/-- The same candidate extended on its own free tail to the grid has the
proved strict domain, even when the original whole geometry is mixed C/O. -/
theorem CompletedPrescribedCandidateLineRealization.freeTailAssociatedAtGrid_timeDomain_of_actualReduction
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query}
    (lines : CompletedPrescribedCandidateLineRealization labels candidate)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau) :
    (lines.freeTailAssociatedAtGrid admissible).absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain candidate.data.layers tau := by
  rw [lines.freeTailAssociatedAtGrid_absoluteClockAtomTimes admissible]
  exact CompletedPrescribedCMoleculeReductionCandidate.eventTimes_mem_realAssociatedTimeDomain_of_actualReduction
    admissible candidate whole bounded domain

/-- Derived particle-count normalization preserves the same strict
candidate clocks; no normalized-domain premise is introduced. -/
theorem CompletedPrescribedCandidateLineRealization.normalizedFreeTailAssociatedAtGrid_timeDomain_of_actualReduction
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query}
    (lines : CompletedPrescribedCandidateLineRealization labels candidate)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau) :
    (lines.normalizedFreeTailAssociatedAtGrid admissible).absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain candidate.data.layers tau := by
  rw [CompletedPrescribedCandidateLineRealization.normalizedFreeTailAssociatedAtGrid,
    AssociatedTopologicalReduction.castParticleCount_absoluteClockAtomTimes]
  exact lines.freeTailAssociatedAtGrid_timeDomain_of_actualReduction admissible whole bounded domain

end
end Boltzmann.Molecule
