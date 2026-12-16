module

public import Boltzmann.Molecule.Definition317GeometricPrescription
public import Boltzmann.Molecule.Definition317ActualPositiveBandPrefix
public import Boltzmann.Molecule.Definition317FirstBandPrefixGeometry

/-!
# Actual reductions supply the corrected geometric relative prefix

The existing actual positive-band construction preserves the original atom
layers: every retained original event is strictly before the query, which
is at most the final grid endpoint. Its auxiliary layer clamp is therefore
inactive. The partial first layer specializes this same construction.
All physical lines, including untouched ones, and the existing induced
atom/edge/port realization are retained.

One ordinary initial-volume conull set precedes every actual reduction,
query and band. Fullness and original lowest layer one are explicit in
these construction theorems. They do not assert uniqueness of arbitrary
relative embeddings, the converse gate implication, or equality of the
geometric and replay dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Actual positive-band geometry satisfies exact original layer
inheritance, derived from the same retained original atoms' event times. -/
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
  obtain ⟨candidate, _, lines, atoms, layers, owners⟩ :=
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
  have bound : (data.layers.atomLayer atom.1).1 ≤ ell := by
    by_contra outside
    have index : ell ≤ (data.layers.atomLayer atom.1).1 - data.layers.bounds.ellLo := by
      omega
    have past : r.events.eventTime atom.1 < query := by
      simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
        Finset.mem_univ, true_and] using atom.2
    have lower := (r.layer_time atom.1).1
    have scaled : (ell : ℝ≥0) * tau.1 ≤
        (((data.layers.atomLayer atom.1).1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast index) zero_le
    exact (not_lt_of_ge (scaled.trans lower)) (past.trans_le band.upper)
  exact (layers atom).trans ((min_eq_right bound).trans offset.symm)

/-- The partial first band specializes the same complete geometric
construction, with the same original incidence and physical history. -/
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
  filter_upwards [schedule.ae_actualReduction_positiveBand_geometricPrefix
    wellFormed onlyC full firstLayer labels presentations hd he tau] with initial geometry
  intro gamma r initialized named query positive bounded horizon
  exact geometry gamma r initialized named query 1 (by omega)
    (InPrescribedLayerBand.of_first positive bounded) horizon

end
end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
