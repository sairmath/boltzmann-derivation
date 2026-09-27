import Boltzmann.HardSphere.CanonicalPositiveBandPrescribedReduction
import Boltzmann.Molecule.CompletedPrescribedReduction
import Boltzmann.HardSphere.Definition317ActualGeometricDynamics

/-!
# Actual C-reduction existence on every positive history window

For every genuine modified-dynamics certificate with a regular history,
the SAME canonical chronological physical collision word admits a complete
geometric C-reduction of the incoming continuation. All printed positive
bands use the existing construction. The authorized partial first layer
is obtained from its genuine closed word reduction, with unchanged event
clocks, maximal pieces and side incidences at the original width.

The terminal is never rounded to a grid. A floor is used privately only
to exhibit an allowed positive band when the query exceeds the first
width; no tie-breaking condition is imposed on the geometric predicate.
No ambient molecule embedding, replay acceptance or molecule-data
uniqueness is assumed or concluded. The zero query is the separate empty
strict-history branch of Definition317GeometricPrefix.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon}
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (tau : PositiveLayerWidth) (queryPos : 0 < query) (beforeGrid : query ≤ tau.1)

/-- A regular actual history in the partial first band has its complete
canonical C-reduction, at the original physical width and exact query. -/
def strictPastCollisionWordFirstBandCompletedReduction :
    CompletedPrescribedTopologicalReduction
      (regular.strictPastCollisionWordPrescribedMoleculeData 1 (by omega) tau) epsilon
      (historyFreeContinuation (restrictTrajectory certificate.trajectory query)) tau.1 query := by
  let auxiliary : PositiveLayerWidth := ⟨query, queryPos⟩
  have bounded : query ≤ ((1 : ℕ) : ℝ≥0) * auxiliary.1 := by norm_num [auxiliary]
  let reduction := certificate.strictPastCollisionWordClosedReduction regular 1 (by omega)
    auxiliary bounded
  let target := regular.strictPastCollisionWordPrescribedMoleculeData 1 (by omega) tau
  have horizon : associatedTransportTime
      (regular.strictPastCollisionWordMoleculeData 1 (by omega) auxiliary bounded) auxiliary.1 = query := by
    rw [regular.strictPastCollisionWordMoleculeData_associatedTransportTime]
    norm_num [auxiliary]
  refine reduction.toCompletedPrescribedWithLayers target.layers target.links tau.1 query rfl tau.2
    horizon (regular.strictPastCollisionWordPrescribedMoleculeData_wellFormed 1 (by omega) tau)
    (Or.inr ⟨rfl, queryPos, beforeGrid⟩) ?_
  intro atom
  rw [certificate.strictPastCollisionWordClosedReduction_eventTime]
  exact regular.strictPastCollisionWordPrescribedMoleculeData_layer_time 1 (by omega) tau atom

/-- The first-band certificate retains the SAME actual event clock at
each original word atom. No time scaling enters the resulting reduction. -/
theorem strictPastCollisionWordFirstBandCompletedReduction_eventTime
    (atom : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Atom) :
    (certificate.strictPastCollisionWordFirstBandCompletedReduction regular tau queryPos beforeGrid
      ).events.eventTime atom = regular.strictPastCollisionWordAtomTime atom := by
  unfold strictPastCollisionWordFirstBandCompletedReduction
  rw [AssociatedTopologicalReduction.toCompletedPrescribedWithLayers_eventTime]
  exact certificate.strictPastCollisionWordClosedReduction_eventTime regular 1 (by omega) _ _ atom

include queryPos in
/-- Every positive regular actual history has genuine complete canonical
C-geometry on an allowed band, with its original event clocks. Fullness
or a lowest-layer constraint on any ambient molecule is not a premise. -/
theorem exists_strictPastCollisionWordCompletedReduction :
    ∃ (ell : ℕ) (positive : 1 ≤ ell)
      (reduction : CompletedPrescribedTopologicalReduction
        (regular.strictPastCollisionWordPrescribedMoleculeData ell positive tau) epsilon
        (historyFreeContinuation (restrictTrajectory certificate.trajectory query)) tau.1 query),
      ∀ atom, reduction.events.eventTime atom = regular.strictPastCollisionWordAtomTime atom := by
  by_cases first : query ≤ tau.1
  · exact ⟨1, by omega,
      certificate.strictPastCollisionWordFirstBandCompletedReduction regular tau queryPos first,
      certificate.strictPastCollisionWordFirstBandCompletedReduction_eventTime regular tau queryPos first⟩
  · let ell := Nat.floor (query / tau.1)
    have oneLe : (1 : ℝ≥0) ≤ query / tau.1 :=
      (le_div_iff₀ tau.2).mpr (by simpa only [one_mul] using (le_of_not_ge first))
    have positive : 1 ≤ ell := Nat.le_floor (by simpa only [Nat.cast_one] using oneLe)
    have band : InPrescribedLayerBand ell tau.1 query := by
      constructor
      · exact (le_div_iff₀ tau.2).mp (Nat.floor_le (bot_le : 0 ≤ query / tau.1))
      · have upper := (div_lt_iff₀ tau.2).mp (Nat.lt_floor_add_one (query / tau.1))
        simpa only [Nat.cast_add, Nat.cast_one] using upper.le
    exact ⟨ell, positive,
      (certificate.strictPastCollisionWordPositiveBandReduction regular ell positive tau band).toCompleted,
      certificate.strictPastCollisionWordPositiveBandReduction_eventTime regular ell positive tau band⟩

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate

namespace Boltzmann.HardSphere.Definition317ActualGeometricDynamics

open Boltzmann.Molecule MeasureTheory
open scoped NNReal

noncomputable section

/-- Every positive history of the constructed geometric dynamics has a
genuine full C-reduction, on ONE initial conull set before ALL widths and
queries. This is standalone C-geometry; it may lie outside the prescribed
ambient molecule. No ambient fullness or first-layer-one premise occurs. -/
theorem ae_geometricTrajectory_exists_historyCReduction
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (tau : PositiveLayerWidth) (query : ℝ≥0), 0 < query →
        ∃ candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
            (historyFreeContinuation (restrictTrajectory
              (geometricTrajectory deleted labels hd positive tau initial) query)) tau.1 query,
          candidate.data.IsFull ∧ candidate.data.incidence.lineCount = data.incidence.lineCount := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (volume_alexanderDynamicalExceptionalSet (d := d)
      (N := data.incidence.lineCount) positive)] with initial outside
  intro tau query queryPos
  let realization := geometricRealization deleted labels hd positive tau
  have good : initial ∉ realization.exceptional := outside
  have actual : geometricTrajectory deleted labels hd positive tau initial =
      (realization.certificate initial good).trajectory :=
    realization.extendTrajectory_eq_certificate (fun state _ => state) good
  rw [actual]
  let regular := (realization.certificate initial good).regularTrajectoryOn_of_notMem_exceptional
    outside query
  obtain ⟨ell, ellPositive, reduction, _clock⟩ :=
    (realization.certificate initial good).exists_strictPastCollisionWordCompletedReduction
      regular tau queryPos
  exact ⟨{
    data := regular.strictPastCollisionWordPrescribedMoleculeData ell ellPositive tau
    isCMolecule := physicalCollisionWordRawIncidence_isCMolecule regular.strictPastCollisionOrderedPairs
    reduction := reduction },
    physicalCollisionWordRawIncidence_isFull regular.strictPastCollisionOrderedPairs, rfl⟩

end
end Boltzmann.HardSphere.Definition317ActualGeometricDynamics
