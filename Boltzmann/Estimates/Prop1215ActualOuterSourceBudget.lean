module

public import Boltzmann.Estimates.Prop1213ActualRootNumeric
public import Boltzmann.Molecule.Cutting.Prop1215ActualBandComposition

/-!
# Numerical cost of the actual complementary outer branch

The original outer construction charges the upper tail and complete full
components contained in its complement. The latter form a literal subset
of all current whole atom components. The SAME actual first two root-ascent
bounds therefore give a 20 C5^-1 rhoThird source charge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- The two literal counts paying the outer complementary construction
sum to at most 20 C5^-1 rhoThird, on the SAME actual N/view/selector. -/
theorem q1215_actual_selected_outer_cost_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (K : LayerSelectionConstants)
    (reduction : LayerSelectionReduction M.data.layers M.wellFormed.bondOrientation K)
    (sel : Definition1212 N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (constants : b1213ConstantRelations K sel.upper.layerBelow.val sel.upper.thinIndex
      (b1213Exponent sel) parameters.recollisionCap)
    (S : Finset N.data.incidence.Atom) :
    (N.data.incidence.bondComponentNumber (R.atomsThinIoi sel.upper.zetaU) : ℝ) +
      ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
        (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
          N.data.incidence.degreeIn Finset.univ atom = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card : ℝ) ≤
      20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  classical
  obtain ⟨whole, upper, _⟩ := q1213_actual_selected_root_component_bounds M N member trace chosen budget R
    empty cap parent closed positive K reduction sel constants
  have survivors : R.survivors = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro atom
    rw [R.mem_survivors, empty]
    exact Finset.notMem_empty _
  rw [survivors] at whole
  have subsetCount : (Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
      (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
        N.data.incidence.degreeIn Finset.univ atom = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card ≤
      N.data.incidence.bondComponentNumber Finset.univ := by
    rw [N.data.incidence.b1213BondComponentNumber_eq, Nat.card_eq_fintype_card]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_univ)
  have castCount : ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
      (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
        N.data.incidence.degreeIn Finset.univ atom = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card : ℝ) ≤
      (N.data.incidence.bondComponentNumber Finset.univ : ℝ) := by exact_mod_cast subsetCount
  linarith

end Boltzmann.HardSphere
