module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnConnectionCounts

/-!
# MAINTRDN original base-component deletion budget

Source: arXiv:2408.07818v3, dual proof of (15.9), page 185.
Original bond deletion and exact rank monotonicity bound the surviving
base components using the same executed selected union. These are bond
components of the base, not native output good/bad component counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  (A : Finset data.incidence.Atom) (noTwo : data.incidence.NoTwoOvSegments)
  (extraMarks : Finset data.incidence.Atom)

/-- The printed intermediate component estimate for the exact saved
original base, after the genuine componentwise physical cuts. -/
theorem section15MaintrDnConnectionCounts_components
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected) :
    let chosen := section15MaintrComponentSelectedUnion wf.linePathWellFormed allC
      (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).entries
    (data.incidence.bondComponentNumber
      ((data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining ∩ A) : ℤ) ≤
      1 + 4 * (((data.incidence.section15XMinusZero orientation A).card : ℤ) +
        (data.incidence.section15MaintrDnPreprocessZ0 orientation A).card + chosen.card) := by
  dsimp only
  let M := data.incidence
  let chosen := section15MaintrComponentSelectedUnion wf.linePathWellFormed allC
    (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).entries
  let removed := (M.section15XMinusZero orientation A ∪ M.section15MaintrDnPreprocessZ0 orientation A) ∪ chosen
  have state : (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining ∩ A =
      A \ removed := by
    rw [data.section15MaintrDnComponentStage_remaining, M.section15MaintrDnPreprocess_remaining]
    ext n
    simp only [removed, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_univ, true_and]
    tauto
  rw [state]
  have bound := M.section15Maintr_component_loss orientation wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts A removed
  rw [M.toy_bondComponentNumber_eq_one nonempty connected] at bound
  have first := Finset.card_union_le
    (M.section15XMinusZero orientation A ∪ M.section15MaintrDnPreprocessZ0 orientation A) chosen
  have second := Finset.card_union_le (M.section15XMinusZero orientation A) (M.section15MaintrDnPreprocessZ0 orientation A)
  dsimp only [removed, chosen, M] at bound first second ⊢
  omega

/-- A stronger intermediate component bound, retaining room for the
source connection-loss estimate before the final `10^5` relaxation. -/
theorem section15MaintrDnConnectionCounts_components_thousand
    (full : data.incidence.IsFull) (w : data.incidence.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (lower : (data.incidence.section15XMinus orientation A).Nonempty) :
    (data.incidence.bondComponentNumber
      ((data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining ∩ A) : ℤ) ≤
      1000 * (data.incidence.recollisionNumber orientation A + (extraMarks.card : ℤ) +
        (data.incidence.section15XMinusZero orientation A).card) := by
  have exactBound := data.section15MaintrDnConnectionCounts_components wf allC orientation A noTwo extraMarks nonempty connected
  have selected := data.section15MaintrDnComponentCounts_selected_le_two_hundred wf allC orientation A noTwo extraMarks full w
  have cleanup := data.incidence.section15MaintrDnPreprocessZ0_card_le orientation A wf.linePathWellFormed
    wf.parentAcyclic allC full wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts w
  have reverseLower : (data.incidence.toyReverse.section15XPlus
      (data.incidence.toyReverse_bondOrientation orientation) A).Nonempty := by
    rw [data.incidence.section15MaintrDn_reverse_XPlus orientation A]
    exact lower
  have seed := data.incidence.toyReverse.section15XPlusZero_nonempty_of_XPlus_nonempty
    (data.incidence.toyReverse_bondOrientation orientation) reverseLower
  rw [data.incidence.section15Reverse_XPlusZero orientation A] at seed
  have positive := Finset.card_pos.mpr seed
  have rank := data.incidence.recollisionNumber_nonneg orientation A
  norm_num at selected
  omega

end
end Boltzmann.Molecule.MoleculeData
