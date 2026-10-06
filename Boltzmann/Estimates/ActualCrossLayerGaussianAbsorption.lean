module

public import Boltzmann.Estimates.ActualLayerBoundaryCopyCount
public import Boltzmann.Estimates.FourThirdGaussianAbsorption

/-!
# Actual cross-layer bond energy and two-copy Gaussian absorption

Locked arXiv:2408.07818v3, printed94, (9.106)--(9.108).
Group the DISTINCT original cross-layer bonds by the layer of their
canonical original parent. The group for layer k lies in the actual
original energy frontier at k-1, so its squared-speed sum has coefficient
one against the original bottom-end energy. Summation over the finite
original AtomLayer carrier gives the explicit number-of-layers factor.

The proved two-sided copy identity then changes the fourth-third
coefficient from A to 2*A. Existing scalar Gaussian absorption yields
the exact prefactor exp((2*A)^3/delta^2) per ORIGINAL crossing bond.
No further factor two is inserted into that scalar constant.

The original edge carrier retains parallel bonds. Synthetic empty-line
copies never enter the incident bond carrier. The crossing-bond count
remains literal: no paper r/s counting bound, source identity, momentum,
forest, or supplied boundary-energy inequality is assumed here.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCrossLayerGaussianAbsorption

open Classical
open ActualLayerBoundaryCopyCount
open scoped BigOperators

noncomputable section

/-- Each original cross-layer bond is charged to its unique parent layer.
There is one coefficient-one frontier bound for each actual layer. -/
theorem sum_crossLayerBond_energy_le_layers_mul_bottom
    {d : ℕ} (data : MoleculeData) (h : data.WellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (localEnergy : ∀ atom : data.incidence.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) :
    (∑ edge : CrossLayerBond data, ‖velocity edge.1‖ ^ 2) ≤
      (Fintype.card (AtomLayer data.layers.bounds) : ℝ) *
        ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2 := by
  classical
  have bondForm (edge : CrossLayerBond data) : data.incidence.edgeForm edge.1 = .bond := by
    obtain ⟨parent, child, via, _⟩ := edge.2
    exact via.1
  let owner : CrossLayerBond data → AtomLayer data.layers.bounds := fun edge =>
    data.layers.atomLayer (h.bondOrientation.parentAtom ⟨edge.1, bondForm edge⟩)
  have owner_eq (edge : CrossLayerBond data) (parent child : data.incidence.Atom)
      (via : data.incidence.ParentVia edge.1 parent child) :
      owner edge = data.layers.atomLayer parent := by
    exact congrArg data.layers.atomLayer
      (h.bondOrientation.eq_parentAtom_of_parentVia via).symm
  have perLayer (layer : AtomLayer data.layers.bounds) :
      (∑ edge ∈ (Finset.univ : Finset (CrossLayerBond data)).filter
          (fun edge => owner edge = layer), ‖velocity edge.1‖ ^ 2) ≤
        ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2 := by
    let fiber := (Finset.univ : Finset (CrossLayerBond data)).filter
      (fun edge => owner edge = layer)
    let frontier := data.incidence.bondEdges.filter fun edge =>
      ∃ parent child : data.incidence.Atom, data.incidence.ParentVia edge parent child ∧
        layer.1 - 1 < (data.layers.atomLayer parent).1 ∧
          (data.layers.atomLayer child).1 ≤ layer.1 - 1
    have contained : fiber.image Subtype.val ⊆ frontier := by
      intro original member
      obtain ⟨edge, included, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨parent, child, via, below⟩ := edge.2
      have parentLayer : data.layers.atomLayer parent = layer :=
        (owner_eq edge parent child via).symm.trans (Finset.mem_filter.mp included).2
      have childBelow : (data.layers.atomLayer child).1 < layer.1 := by
        simpa only [parentLayer] using below
      have layerPositive : 0 < layer.1 := lt_of_le_of_lt (Nat.zero_le _) childBelow
      have parentAbove : layer.1 - 1 < (data.layers.atomLayer parent).1 := by
        rw [parentLayer]
        omega
      have childBelowThreshold : (data.layers.atomLayer child).1 ≤ layer.1 - 1 := by omega
      exact Finset.mem_filter.mpr ⟨(data.incidence.mem_bondEdges _).mpr via.1,
        parent, child, via, parentAbove, childBelowThreshold⟩
    calc
      _ = ∑ edge ∈ fiber.image Subtype.val, ‖velocity edge‖ ^ 2 :=
        (Finset.sum_image (s := fiber)
          (g := fun edge : CrossLayerBond data => edge.1)
          (f := fun edge : data.incidence.Edge => ‖velocity edge‖ ^ 2)
          Subtype.val_injective.injOn).symm
      _ ≤ ∑ edge ∈ frontier, ‖velocity edge‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg contained (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := ActualLayerEnergyFrontier.crossing_layer_bond_energy_le_bottom
        data h presentations velocity localEnergy (layer.1 - 1)
  calc
    _ = ∑ layer : AtomLayer data.layers.bounds,
        ∑ edge ∈ (Finset.univ : Finset (CrossLayerBond data)).filter
          (fun edge => owner edge = layer), ‖velocity edge.1‖ ^ 2 :=
      (Finset.sum_fiberwise (Finset.univ : Finset (CrossLayerBond data)) owner
        (fun edge => ‖velocity edge.1‖ ^ 2)).symm
    _ ≤ ∑ _layer : AtomLayer data.layers.bounds,
        ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2 :=
      Finset.sum_le_sum (fun layer _ => perLayer layer)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Gaussian absorption for BOTH real endpoint copies, with the literal
number of distinct original crossing bonds and the exact scalar coefficient. -/
theorem exp_both_layer_copy_fourThird_le_original_bottom_gaussian
    {d : ℕ} (data : MoleculeData) (h : data.WellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (localEnergy : ∀ atom : data.incidence.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    {A delta : ℝ} (coefficientNonnegative : 0 ≤ A) (deltaPositive : 0 < delta) :
    Real.exp (A *
      ((∑ copy : IncidentBondEndCopy data h .bottom, ‖velocity copy.2.1.1‖ ^ (4 / 3 : ℝ)) +
        (∑ copy : IncidentBondEndCopy data h .top, ‖velocity copy.2.1.1‖ ^ (4 / 3 : ℝ)))) ≤
      (Real.exp ((2 * A) ^ 3 / delta ^ 2)) ^ Fintype.card (CrossLayerBond data) *
        Real.exp (delta * ((Fintype.card (AtomLayer data.layers.bounds) : ℝ) *
          ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2)) := by
  have doubledNonnegative : 0 ≤ 2 * A := mul_nonneg (by norm_num) coefficientNonnegative
  have absorption := Estimates.FourThirdGaussianAbsorption.exp_fourThird_sum_le_gaussian
    (Finset.univ : Finset (CrossLayerBond data)) (fun edge => ‖velocity edge.1‖)
    doubledNonnegative deltaPositive (fun _ _ => norm_nonneg _)
  have prefactor :
      Real.exp (((2 * A) ^ 3 / delta ^ 2) *
        ((Finset.univ : Finset (CrossLayerBond data)).card : ℝ)) =
      (Real.exp ((2 * A) ^ 3 / delta ^ 2)) ^ Fintype.card (CrossLayerBond data) := by
    rw [Finset.card_univ, mul_comm]
    exact Real.exp_nat_mul _ _
  rw [prefactor] at absorption
  have energy := sum_crossLayerBond_energy_le_layers_mul_bottom
    data h presentations velocity localEnergy
  have gaussian := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left energy deltaPositive.le)
  calc
    _ = Real.exp ((2 * A) * ∑ edge : CrossLayerBond data,
        ‖velocity edge.1‖ ^ (4 / 3 : ℝ)) := by
      have copies := sum_both_incident_bond_end_copies data h
        (fun edge => ‖velocity edge‖ ^ (4 / 3 : ℝ))
      exact (congrArg (fun x : ℝ => Real.exp (A * x)) copies).trans
        (congrArg Real.exp (by ring))
    _ ≤ (Real.exp ((2 * A) ^ 3 / delta ^ 2)) ^ Fintype.card (CrossLayerBond data) *
        Real.exp (delta * ∑ edge : CrossLayerBond data, ‖velocity edge.1‖ ^ 2) := absorption
    _ ≤ _ := mul_le_mul_of_nonneg_left gaussian
      (pow_nonneg (Real.exp_pos _).le _)

end

end Boltzmann.Molecule.ActualCrossLayerGaussianAbsorption
