import Boltzmann.Molecule.Definition317GeometricPrescription
import Boltzmann.Molecule.Definition317ActualPositiveBandPrefix
import Boltzmann.Molecule.Definition317FirstBandPrefixGeometry

/-!
# Actual reductions supply the corrected geometric relative prefix

The existing actual positive-band construction has precisely the clipped
atom layers required by the geometric prescription. The partial first
layer uses the existing first-band reduction with the existing induced
atom/edge/port realization. All physical lines, including untouched ones,
are retained. This strengthens the atom-only first-band reader to a full
relative incidence witness when the original molecule is full.

One ordinary initial-volume conull set precedes every actual reduction,
query and band. Fullness and original lowest layer one are explicit in
these construction theorems. They do not assert uniqueness of arbitrary
relative embeddings, the converse gate implication, or equality of the
geometric and replay dynamics.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Actual positive-band geometry satisfies the corrected relative
predicate, including its exact original clipped layer at each atom. -/
theorem ae_actualReduction_positiveBand_geometricPrefix
    {data : MoleculeData} {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization)
    (wellFormed : data.WellFormed) (onlyC : data.IsCMolecule) (full : data.IsFull)
    (firstLayer : data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ (query : ℝ≥0) (ell : ℕ), 1 ≤ ell →
          InPrescribedLayerBand ell tau.1 query →
          query ≤ associatedTransportTime data tau.1 →
          Definition317GeometricPrefix (epsilon := epsilon) tau.1 labels
            (restrictTrajectory gamma query) (r.completedBefore query) := by
  filter_upwards [schedule.ae_actualReduction_positiveBand_prefixGeometry
    wellFormed onlyC full firstLayer labels presentations hd he tau] with initial geometry
  intro gamma r initialized named query ell positive band bounded
  obtain ⟨candidate, highest, lines, atoms, layers, owners⟩ :=
    geometry gamma r initialized named query ell positive band bounded
  refine Or.inr ⟨candidate.toCompleted, ⟨{
    lineRealization := lines.toCompleted
    submoleculeRealization := atoms
    ambientLowestLayerPositive := by omega
    atomLayer_map := ?_
    atomIncidentLine_map := owners }⟩⟩
  intro atom
  have originalPositive : 1 ≤ (data.layers.atomLayer atom.1).1 := by
    simpa only [firstLayer] using (data.layers.atomLayer atom.1).lower_le
  have offset : (data.layers.atomLayer atom.1).1 - data.layers.bounds.ellLo + 1 =
      (data.layers.atomLayer atom.1).1 := by omega
  exact (layers atom).trans (congrArg₂ min highest.symm offset.symm)

/-- The partial first band also has the COMPLETE induced atom/edge/port
geometry on the same physical history. Only the old positive-band lower
bound is replaced by the authorized partial-first-layer convention. -/
theorem ae_actualReduction_firstBand_geometricPrefix
    {data : MoleculeData} {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization)
    (wellFormed : data.WellFormed) (onlyC : data.IsCMolecule) (full : data.IsFull)
    (firstLayer : data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ (query : ℝ≥0), 0 < query → query ≤ tau.1 →
          query ≤ associatedTransportTime data tau.1 →
          Definition317GeometricPrefix (epsilon := epsilon) tau.1 labels
            (restrictTrajectory gamma query) (r.completedBefore query) := by
  filter_upwards
    [schedule.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      wellFormed.linePathWellFormed presentations hd he tau] with initial generic
  intro gamma r initialized labelEq query queryPos beforeGrid queryBound
  obtain ⟨regular, domain, injective⟩ := generic gamma r initialized
  let state := (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)
  let assembly := wellFormed.linePathWellFormed.definition73AssembledTrajectory
    labels state.1 state.2
  have originZero : r.realClockOrigin = 0 := by
    simp only [AssociatedTopologicalReduction.realClockOrigin, firstLayer,
      Nat.cast_one, sub_self, zero_mul]
  have phases : r.absoluteClockEdgePhase = r.localClockEdgePhase := by
    funext edge
    simp only [AssociatedTopologicalReduction.absoluteClockEdgePhase,
      originZero, neg_zero, Kinetic.freeTransport_zero]
  have times : r.absoluteClockAtomTimes = fun atom => (r.events.eventTime atom : ℝ) := by
    funext atom
    simp only [AssociatedTopologicalReduction.absoluteClockAtomTimes, originZero, add_zero]
  have historyEq : restrictTrajectory assembly query = restrictTrajectory gamma query := by
    funext time
    have actual := r.eqOn_definition73AssembledTrajectory_localClock
      ⟨time.property.1, time.property.2.trans queryBound⟩
    rw [labelEq, ← phases, ← times] at actual
    exact actual.symm
  have completed : Finset.univ.filter (fun atom : data.incidence.Atom =>
      state.2 atom < (query : ℝ)) = r.completedBefore query := by
    simp only [state, times, AssociatedTopologicalReduction.completedBefore, NNReal.coe_lt_coe]
  rw [← historyEq, ← completed]
  let candidate := wellFormed.firstBandOriginalTargetPrefixCandidate
    onlyC firstLayer labels presentations tau he state regular domain injective query
      r.dimension_at_least_two queryPos beforeGrid
  let atoms := wellFormed.definition73OriginalTargetPrefixSubmoleculeRealization
    onlyC firstLayer labels presentations tau he state regular domain injective query
      full 1 (by omega)
  refine Or.inr ⟨candidate, ⟨{
    lineRealization := wellFormed.firstBandOriginalTargetPrefixCandidate_lineRealization
      onlyC firstLayer labels presentations tau he state regular domain injective query
        r.dimension_at_least_two queryPos beforeGrid
    submoleculeRealization := atoms
    ambientLowestLayerPositive := by omega
    atomLayer_map := ?_
    atomIncidentLine_map := by intro line; rfl }⟩⟩
  intro atom
  have originalPositive : 1 ≤ (data.layers.atomLayer atom.1).1 := by
    simpa only [firstLayer] using (data.layers.atomLayer atom.1).lower_le
  have targetOne : (candidate.data.layers.atomLayer (atoms.atomEquiv atom)).1 = 1 :=
    Nat.le_antisymm (candidate.data.layers.atomLayer (atoms.atomEquiv atom)).le_upper
      (candidate.data.layers.atomLayer (atoms.atomEquiv atom)).lower_le
  have localPositive : 1 ≤
      (data.layers.atomLayer atom.1).1 - data.layers.bounds.ellLo + 1 := by omega
  exact targetOne.trans (min_eq_left localPositive).symm

end
end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
