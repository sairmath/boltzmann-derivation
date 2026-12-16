module

public import Boltzmann.Estimates.ActualIncidentEndGaussian
public import Boltzmann.Estimates.ActualCrossLayerGaussianAbsorption

/-!
# The original two-case multilayer boundary Gaussian

Locked arXiv:2408.07818v3, printed94, equations (9.104)--(9.108).
The inherited original incident ends consume delta/2 of the bottom-energy
Gaussian. The two actual copies of each DISTINCT original crossing bond
consume delta/(2*nLayers) per layer. The physical-layer carrier is nonempty
because it contains the original lower layer, even if there are no atoms.
Thus the two Gaussian exponents sum to exactly delta times the original
bottom energy. The explicit prefactors retain the original atom count and
crossing-bond count separately. No recollision-count estimate is asserted.

The actual two-copy equality is applied as an equality of real weighted
sums, without rewriting dependent copy carriers. Parallel bonds, fixed
ends and original labels are preserved. Isolated empty ends remain in the
final bottom energy but do not contribute to either incident prefactor.
Only local energy conservation is used: no momentum or speed cutoff.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMultilayerBoundaryGaussian

open Classical
open ActualLayerBoundaryCopyCount
open scoped BigOperators

noncomputable section

/-- The exact original case-1 plus two-copy case-2 boundary exponential,
with explicit coefficients and a single original bottom-energy Gaussian. -/
theorem exp_original_boundary_fourThird_le_bottom_gaussian
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (localEnergy : ∀ atom : data.incidence.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    {A delta : ℝ} (coefficientNonnegative : 0 ≤ A) (deltaPositive : 0 < delta) :
    let nLayers := (Fintype.card (AtomLayer data.layers.bounds) : ℝ)
    Real.exp (A *
      ((∑ edge ∈ data.incidence.bottomEndEdges.filter (fun edge =>
          ∃ atom : data.incidence.Atom, data.incidence.EdgeAtAtomOnSide atom .bottom edge),
          ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
        (∑ edge ∈ data.incidence.topEndEdges.filter (fun edge =>
          ∃ atom : data.incidence.Atom, data.incidence.EdgeAtAtomOnSide atom .top edge),
          ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
        2 * ∑ edge : CrossLayerBond data, ‖velocity edge.1‖ ^ (4 / 3 : ℝ))) ≤
      (Real.exp (16 * A ^ 3 / (delta / 2) ^ 2)) ^ data.incidence.atomCount *
        (Real.exp ((2 * A) ^ 3 / (delta / (2 * nLayers)) ^ 2)) ^
          Fintype.card (CrossLayerBond data) *
        Real.exp (delta * ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2) := by
  let nLayers := (Fintype.card (AtomLayer data.layers.bounds) : ℝ)
  let small := delta / (2 * nLayers)
  let ends :=
    (∑ edge ∈ data.incidence.bottomEndEdges.filter (fun edge =>
      ∃ atom : data.incidence.Atom, data.incidence.EdgeAtAtomOnSide atom .bottom edge),
      ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
    (∑ edge ∈ data.incidence.topEndEdges.filter (fun edge =>
      ∃ atom : data.incidence.Atom, data.incidence.EdgeAtAtomOnSide atom .top edge),
      ‖velocity edge‖ ^ (4 / 3 : ℝ))
  let bonds := ∑ edge : CrossLayerBond data, ‖velocity edge.1‖ ^ (4 / 3 : ℝ)
  let energy := ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2
  let base := (Real.exp (16 * A ^ 3 / (delta / 2) ^ 2)) ^ data.incidence.atomCount
  let cross := (Real.exp ((2 * A) ^ 3 / small ^ 2)) ^ Fintype.card (CrossLayerBond data)
  have layerCountPositive : 0 < Fintype.card (AtomLayer data.layers.bounds) :=
    Fintype.card_pos_iff.mpr ⟨data.layers.bounds.bottom⟩
  have nLayersPositive : 0 < nLayers := by
    change (0 : ℝ) < (Fintype.card (AtomLayer data.layers.bounds) : ℝ)
    exact_mod_cast layerCountPositive
  have halfPositive : 0 < delta / 2 := half_pos deltaPositive
  have smallPositive : 0 < small :=
    div_pos deltaPositive (mul_pos (by norm_num) nLayersPositive)
  have smallTimesLayers : small * nLayers = delta / 2 := by
    dsimp only [small]
    rw [← div_div, div_mul_cancel₀ _ (ne_of_gt nLayersPositive)]
  have inherited := ActualIncidentEndGaussian.exp_incident_end_fourThird_le_bottom_gaussian
    data wellFormed presentations velocity localEnergy coefficientNonnegative halfPositive
  change Real.exp (A * ends) ≤ base * Real.exp ((delta / 2) * energy) at inherited
  have copied := ActualCrossLayerGaussianAbsorption.exp_both_layer_copy_fourThird_le_original_bottom_gaussian
    data wellFormed presentations velocity localEnergy coefficientNonnegative smallPositive
  change Real.exp (A *
      ((∑ copy : IncidentBondEndCopy data wellFormed .bottom,
          ‖velocity copy.2.1.1‖ ^ (4 / 3 : ℝ)) +
        (∑ copy : IncidentBondEndCopy data wellFormed .top,
          ‖velocity copy.2.1.1‖ ^ (4 / 3 : ℝ)))) ≤
      cross * Real.exp (small * (nLayers * energy)) at copied
  have copySum := sum_both_incident_bond_end_copies data wellFormed
    (fun edge => ‖velocity edge‖ ^ (4 / 3 : ℝ))
  have crossing : Real.exp (A * (2 * bonds)) ≤
      cross * Real.exp (small * (nLayers * energy)) :=
    (congrArg (fun value : ℝ => Real.exp (A * value)) copySum).symm.le.trans copied
  have gaussian : Real.exp ((delta / 2) * energy) *
      Real.exp (small * (nLayers * energy)) = Real.exp (delta * energy) := by
    rw [← Real.exp_add, ← mul_assoc, smallTimesLayers]
    congr 1
    ring
  change Real.exp (A * (ends + 2 * bonds)) ≤ base * cross * Real.exp (delta * energy)
  calc
    _ = Real.exp (A * ends) * Real.exp (A * (2 * bonds)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ (base * Real.exp ((delta / 2) * energy)) *
        (cross * Real.exp (small * (nLayers * energy))) :=
      mul_le_mul inherited crossing (Real.exp_pos _).le
        (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (Real.exp_pos _).le)
    _ = base * cross * (Real.exp ((delta / 2) * energy) *
        Real.exp (small * (nLayers * energy))) := by ring
    _ = _ := by rw [gaussian]

end

end Boltzmann.Molecule.ActualMultilayerBoundaryGaussian
