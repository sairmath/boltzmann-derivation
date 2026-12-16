module

public import Boltzmann.Molecule.Definition317RelativeActualPrefixEvents
public import Boltzmann.Molecule.Definition73PhysicalInitialActualReductionGenericity

/-!
# Early-layer readback for arbitrary relative geometric prefix events

Actual strict layer times and the candidate's genuine event windows
force the exact original local layer to agree before the final candidate
layer. Exact inherited layers and the corrected query endpoint also give
equality in the final layer. Its time window remains the original partial
window; the arbitrary event bijection need not fix ambient atom identities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativePrefixLayerReadback
open Classical Boltzmann.HardSphere Definition317RelativeActualPrefixEvents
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

private theorem clipped_band_index
    {j k last : ℕ} {width time : ℝ} (positive : 0 < width)
    (actual : ((j : ℝ) - 1) * width < time ∧ time < (j : ℝ) * width)
    (candidate : if min last k < last then
        ((min last k : ℕ) : ℝ) * width - width ≤ time ∧ time ≤ ((min last k : ℕ) : ℝ) * width
      else ((last : ℝ) - 1) * width ≤ time) :
    (j < last ↔ k < last) ∧ (k < last → j = k) := by
  have early (before : k < last) : j = k := by
    have clipped : min last k = k := Nat.min_eq_right before.le
    rw [clipped, ite_eq_left before] at candidate
    apply strict_band_index positive actual
    constructor
    · nlinarith [candidate.1]
    · exact candidate.2
  refine ⟨⟨?_, fun before => (early before).symm ▸ before⟩, early⟩
  intro before
  by_contra denied
  have clipped : min last k = last := Nat.min_eq_left (by omega)
  rw [clipped, ite_eq_right (lt_irrefl last)] at candidate
  have bound : (j : ℝ) ≤ (last : ℝ) - 1 := by
    have cast : (j : ℝ) + 1 ≤ (last : ℝ) := by exact_mod_cast (show j + 1 ≤ last by omega)
    linarith
  have multiplied := mul_le_mul_of_nonneg_right bound positive.le
  exact (not_lt_of_ge (multiplied.trans candidate)) actual.2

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

/-- The arbitrary relative-to-actual event bijection preserves whether an
atom lies STRICTLY below the candidate's final local layer and preserves
its exact original local layer there. The original strict physical time
domain is explicit; no descendant closure or atom-identity premise occurs. -/
theorem atomEquivActualCompleted_earlyLayer
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (atom : RetainedSubmoleculeAtom ambient completed) :
    let matched := atomEquivActualCompleted admissible relative whole onlyC bounded atom
    let sourceLayer := (ambient.layers.atomLayer atom.1).1 - ambient.layers.bounds.ellLo + 1
    let actualLayer := (ambient.layers.atomLayer matched.1).1 - ambient.layers.bounds.ellLo + 1
    (actualLayer < candidate.data.layers.bounds.ellHi ↔ sourceLayer < candidate.data.layers.bounds.ellHi) ∧
      (sourceLayer < candidate.data.layers.bounds.ellHi → actualLayer = sourceLayer) := by
  dsimp only
  let matched := atomEquivActualCompleted admissible relative whole onlyC bounded atom
  let sourceLayer := (ambient.layers.atomLayer atom.1).1 - ambient.layers.bounds.ellLo + 1
  let last := candidate.data.layers.bounds.ellHi
  have positive : (0 : ℝ) < tau.1 := by exact_mod_cast tau.2
  have actual := local_strict_band whole domain matched.1
  have same := atomEquivActualCompleted_time admissible relative whole onlyC bounded atom
  have windows := candidate.reduction.layer_time (relative.submoleculeRealization.atomEquiv atom)
  have layerName := relative.atomLayer_map_clipped atom
  have lastPositive : 1 ≤ last := by
    have lower := candidate.data.layers.bounds.nonempty
    rw [candidate.reduction.firstLayer_eq_one] at lower
    exact lower
  have indexPositive : 1 ≤ min last sourceLayer := by
    have lower := (ambient.layers.atomLayer atom.1).lower_le
    omega
  have candidateWindow : if min last sourceLayer < last then
      ((min last sourceLayer : ℕ) : ℝ) * (tau.1 : ℝ) - (tau.1 : ℝ) ≤
          (whole.events.eventTime matched.1 : ℝ) ∧
        (whole.events.eventTime matched.1 : ℝ) ≤ ((min last sourceLayer : ℕ) : ℝ) * (tau.1 : ℝ)
      else ((last : ℝ) - 1) * (tau.1 : ℝ) ≤ (whole.events.eventTime matched.1 : ℝ) := by
    unfold prescribedLayerTimeWindow layerTimeWindow at windows
    rw [layerName] at windows
    change (if min last sourceLayer < last then
      Set.Icc (((min last sourceLayer - 1 : ℕ) : ℝ≥0) * tau.1)
        (((min last sourceLayer : ℕ) : ℝ≥0) * tau.1)
      else Set.Icc (((last - 1 : ℕ) : ℝ≥0) * tau.1) query)
        (candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv atom)) at windows
    rw [← same] at windows
    split_ifs at windows ⊢ with before
    · have lower : (((min last sourceLayer - 1 : ℕ) : ℝ) * (tau.1 : ℝ)) ≤
          (whole.events.eventTime matched.1 : ℝ) := by exact_mod_cast windows.1
      have upper : (whole.events.eventTime matched.1 : ℝ) ≤
          ((min last sourceLayer : ℕ) : ℝ) * (tau.1 : ℝ) := by exact_mod_cast windows.2
      rw [Nat.cast_sub indexPositive, Nat.cast_one] at lower
      exact ⟨by nlinarith [lower], upper⟩
    · have lower : (((last - 1 : ℕ) : ℝ) * (tau.1 : ℝ)) ≤
          (whole.events.eventTime matched.1 : ℝ) := by exact_mod_cast windows.1
      simpa only [Nat.cast_sub lastPositive, Nat.cast_one] using lower
  exact clipped_band_index positive actual candidateWindow

/-- Exact relative inheritance and the query's actual upper grid endpoint
extend layer readback to the final layer. This compares the alias with its
matched actual atom; it does not identify the two ambient atoms. -/
theorem atomEquivActualCompleted_localLayer
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (atom : RetainedSubmoleculeAtom ambient completed) :
    let matched := atomEquivActualCompleted admissible relative whole onlyC bounded atom
    (ambient.layers.atomLayer matched.1).1 - ambient.layers.bounds.ellLo + 1 =
      (ambient.layers.atomLayer atom.1).1 - ambient.layers.bounds.ellLo + 1 := by
  dsimp only
  let matched := atomEquivActualCompleted admissible relative whole onlyC bounded atom
  have early := atomEquivActualCompleted_earlyLayer admissible relative whole onlyC bounded domain atom
  have sourceBound := relative.retained_localLayer_le atom
  have actualBound : (ambient.layers.atomLayer matched.1).1 - ambient.layers.bounds.ellLo + 1 ≤
      candidate.data.layers.bounds.ellHi := by
    by_contra outside
    have index : candidate.data.layers.bounds.ellHi ≤
        (ambient.layers.atomLayer matched.1).1 - ambient.layers.bounds.ellLo := by omega
    have past : whole.events.eventTime matched.1 < query := by
      simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
        Finset.mem_univ, true_and] using matched.2
    have scaled : (candidate.data.layers.bounds.ellHi : ℝ≥0) * tau.1 ≤
        (((ambient.layers.atomLayer matched.1).1 - ambient.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast index) zero_le
    exact (not_lt_of_ge (scaled.trans (whole.layer_time matched.1).1))
      (past.trans_le candidate.reduction.terminal_in_band.2.2)
  by_cases before : (ambient.layers.atomLayer atom.1).1 - ambient.layers.bounds.ellLo + 1 <
      candidate.data.layers.bounds.ellHi
  · exact early.2 before
  · have notEarly := mt early.1.mp before
    change ¬ (ambient.layers.atomLayer matched.1).1 - ambient.layers.bounds.ellLo + 1 <
      candidate.data.layers.bounds.ellHi at notEarly
    exact (Nat.le_antisymm actualBound (Nat.le_of_not_gt notEarly)).trans
      (Nat.le_antisymm sourceBound (Nat.le_of_not_gt before)).symm

/-- The candidate's own event times satisfy the original strict associated
time domain, including the final layer. Each time is read from its matched
actual event, whose layer has just been proved equal; no original-atom
identity or strict-domain premise on the arbitrary candidate is assumed. -/
theorem candidate_eventTimes_mem_timeDomain
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau) :
    (fun atom => (candidate.reduction.events.eventTime atom : ℝ)) ∈
      definition73RealAssociatedTimeDomain candidate.data.layers tau := by
  refine ⟨?_, ?_⟩
  · intro atom
    let retained := relative.submoleculeRealization.atomEquiv.symm atom
    let matched := atomEquivActualCompleted admissible relative whole onlyC bounded retained
    have actual := local_strict_band whole domain matched.1
    have layer : (ambient.layers.atomLayer matched.1).1 - ambient.layers.bounds.ellLo + 1 =
        (candidate.data.layers.atomLayer atom).1 := by
      have inherited := (atomEquivActualCompleted_localLayer admissible relative whole onlyC
        bounded domain retained).trans (relative.atomLayer_map retained).symm
      simpa only [retained, Equiv.apply_symm_apply] using inherited
    have time : whole.events.eventTime matched.1 = candidate.reduction.events.eventTime atom := by
      simpa only [retained, Equiv.apply_symm_apply] using
        atomEquivActualCompleted_time admissible relative whole onlyC bounded retained
    simpa only [layer, time] using actual
  · intro parent child relation
    exact_mod_cast candidate.reduction.parent_time_order relation

end
end Boltzmann.Molecule.Definition317RelativePrefixLayerReadback
