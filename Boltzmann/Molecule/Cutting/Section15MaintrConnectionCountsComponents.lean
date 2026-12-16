module

public import Boltzmann.Molecule.Cutting.Section15MaintrConnectionCounts
public import Boltzmann.Molecule.Cutting.ToyComponentCount

/-!
# Original base-component budget after actual MAINTR preprocessing

Locked source: arXiv:2408.07818v3, Proposition 15.10 proof, page 185.
Removing an atom can lose at most four original bonds. Literal circuit-rank
monotonicity and the original component formula bound the new component
number. This uses the actual selected union and current source carrier.
The stronger intermediate `1000` bound leaves the original `10^5`
relaxation intact and supplies room when combining the connection losses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- At most four original internal bond identities are lost per removed
atom. A bond cut at both endpoints still occupies only one identity. -/
theorem section15Maintr_internal_bond_loss
    (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (A C : Finset M.Atom) :
    M.bondNumberWithin orientation A ≤ M.bondNumberWithin orientation (A \ C) + 4 * C.card := by
  let F := M.bondsWithin orientation A \ M.bondsWithin orientation (A \ C)
  let P := F.filter (fun e => orientation.parentAtom e ∈ C)
  let Q := F.filter (fun e => orientation.childAtom e ∈ C)
  have cover : F ⊆ P ∪ Q := by
    intro e member
    obtain ⟨initial, notFinal⟩ := Finset.mem_sdiff.mp member
    obtain ⟨parent, child⟩ := (M.mem_bondsWithin orientation A e).mp initial
    have lost : orientation.parentAtom e ∈ C ∨ orientation.childAtom e ∈ C := by
      by_contra missing
      push Not at missing
      exact notFinal ((M.mem_bondsWithin orientation (A \ C) e).mpr
        ⟨Finset.mem_sdiff.mpr ⟨parent, missing.1⟩, Finset.mem_sdiff.mpr ⟨child, missing.2⟩⟩)
    rcases lost with parent | child
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨member, parent⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨member, child⟩)
  have parentBound := M.section15Maintr_bond_side_capacity orientation .bottom bottom P C
    (fun _ member => (Finset.mem_filter.mp member).2)
  have childBound := M.section15Maintr_bond_side_capacity orientation .top top Q C
    (fun _ member => (Finset.mem_filter.mp member).2)
  have lossBound := (Finset.card_le_card cover).trans (Finset.card_union_le P Q)
  have inside : M.bondsWithin orientation (A \ C) ⊆ M.bondsWithin orientation A := by
    intro e member
    obtain ⟨parent, child⟩ := (M.mem_bondsWithin orientation (A \ C) e).mp member
    exact (M.mem_bondsWithin orientation A e).mpr
      ⟨(Finset.mem_sdiff.mp parent).1, (Finset.mem_sdiff.mp child).1⟩
  have count := Finset.card_sdiff_add_card_eq_card inside
  change F.card + M.bondNumberWithin orientation (A \ C) = M.bondNumberWithin orientation A at count
  omega

/-- Literal rank monotonicity turns the original-bond deletion count into
an original component count. No component bound is supplied as an input. -/
theorem section15Maintr_component_loss
    (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (A C : Finset M.Atom) :
    M.bondComponentNumber (A \ C) ≤ M.bondComponentNumber A + 4 * C.card := by
  have rank := M.section15RecollisionNumber_mono orientation (Finset.sdiff_subset : A \ C ⊆ A)
  have bonds := M.section15Maintr_internal_bond_loss orientation top bottom A C
  have atoms := Finset.card_le_card (Finset.sdiff_subset : A \ C ⊆ A)
  unfold recollisionNumber at rank
  omega

end
end Boltzmann.Molecule.RawIncidence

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
theorem section15MaintrConnectionCounts_components
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected) :
    let chosen := section15MaintrComponentSelectedUnion wf.linePathWellFormed allC
      (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).entries
    (data.incidence.bondComponentNumber
      ((data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining ∩ A) : ℤ) ≤
      1 + 4 * (((data.incidence.section15XPlusZero orientation A).card : ℤ) +
        (data.incidence.section15MaintrPreprocessZ0 orientation A).card + chosen.card) := by
  dsimp only
  let M := data.incidence
  let chosen := section15MaintrComponentSelectedUnion wf.linePathWellFormed allC
    (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).entries
  let removed := (M.section15XPlusZero orientation A ∪ M.section15MaintrPreprocessZ0 orientation A) ∪ chosen
  have state : (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining ∩ A =
      A \ removed := by
    rw [data.section15MaintrComponentStage_remaining, M.section15MaintrPreprocess_remaining]
    ext n
    simp only [removed, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_univ, true_and]
    tauto
  rw [state]
  have bound := M.section15Maintr_component_loss orientation wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts A removed
  rw [M.toy_bondComponentNumber_eq_one nonempty connected] at bound
  have first := Finset.card_union_le
    (M.section15XPlusZero orientation A ∪ M.section15MaintrPreprocessZ0 orientation A) chosen
  have second := Finset.card_union_le (M.section15XPlusZero orientation A) (M.section15MaintrPreprocessZ0 orientation A)
  dsimp only [removed, chosen, M] at bound first second ⊢
  omega

/-- A stronger intermediate component bound, retaining room for the
source connection-loss estimate before the final `10^5` relaxation. -/
theorem section15MaintrConnectionCounts_components_thousand
    (full : data.incidence.IsFull) (w : data.incidence.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (upper : (data.incidence.section15XPlus orientation A).Nonempty) :
    (data.incidence.bondComponentNumber
      ((data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining ∩ A) : ℤ) ≤
      1000 * (data.incidence.recollisionNumber orientation A + (extraMarks.card : ℤ) +
        (data.incidence.section15XPlusZero orientation A).card) := by
  have exactBound := data.section15MaintrConnectionCounts_components wf allC orientation A noTwo extraMarks nonempty connected
  have selected := data.section15MaintrComponentCounts_selected_le_two_hundred wf allC orientation A noTwo extraMarks full w
  have cleanup := data.incidence.section15MaintrPreprocessZ0_card_le wf.linePathWellFormed
    wf.parentAcyclic allC full wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation w
  have positive := Finset.card_pos.mpr (data.incidence.section15XPlusZero_nonempty_of_XPlus_nonempty orientation upper)
  have rank := data.incidence.recollisionNumber_nonneg orientation A
  norm_num at selected
  omega

/-- The original displayed `10^5` component estimate, with unchanged
source carrier and constants. -/
theorem section15MaintrConnectionCounts_components_hundred_thousand
    (full : data.incidence.IsFull) (w : data.incidence.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (upper : (data.incidence.section15XPlus orientation A).Nonempty) :
    (data.incidence.bondComponentNumber
      ((data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining ∩ A) : ℤ) ≤
      10 ^ 5 * (data.incidence.recollisionNumber orientation A + (extraMarks.card : ℤ) +
        (data.incidence.section15XPlusZero orientation A).card) := by
  have bound := data.section15MaintrConnectionCounts_components_thousand wf allC orientation A noTwo extraMarks
    full w nonempty connected upper
  have rank := data.incidence.recollisionNumber_nonneg orientation A
  norm_num
  omega

end
end Boltzmann.Molecule.MoleculeData
