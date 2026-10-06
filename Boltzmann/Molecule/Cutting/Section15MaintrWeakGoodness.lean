module

public import Boltzmann.Molecule.Cutting.Section15MaintrWeakGoodnessLocalization
public import Boltzmann.Molecule.Cutting.Section15WeakGoodness

/-!
# Physical weak-cell goodness at the actual MAINTRUP core positions

Source: arXiv:2408.07818v3, Proposition 15.10(2), pages 184--185.
The marks are now the original finite weak-test profile's derived Y1.
The source algorithm removes those marks, and its actual chronological
B refinements are good on that same profile cell. The support is not a
product of independently chosen output supports. These statements retain
the original source coordinates and exact state-relative piece carriers;
transport to complete actual output readers is a separate statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- On the unmarked base the same original bond-time test also makes
an A-subtype pair good, using its actual fixed ends. Thus this local
statement does not require an assumed global all-pairs-good condition. -/
theorem section15MaintrWeak_goodThirtyThree
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S B : Finset M.Atom}
    (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
    (profile : M.Section15WeakTest orientation A → Bool)
    (shape : M.PieceIsThirtyThree S B)
    (inside : B ⊆ A \ M.section15WeakMarks orientation profile) :
    M.ToyGoodThirtyThree layers d epsilon (M.section15WeakCell orientation d epsilon profile) S B := by
  by_cases shapeA : M.PieceIsThirtyThreeA S B
  · left
    obtain ⟨m, n, different, carrier, bond, dm, dn⟩ := shape
    obtain ⟨p, hp⟩ := M.toy_fixed_piece_port_of_degree_three top bottom dm
    obtain ⟨q, hq⟩ := M.toy_fixed_piece_port_of_degree_three top bottom dn
    have hm := Finset.mem_sdiff.mp (inside (show m ∈ B by simp [carrier]))
    have hn := Finset.mem_sdiff.mp (inside (show n ∈ B by simp [carrier]))
    refine ⟨shapeA, m, n, different, carrier, p, q, hp, hq,
      Or.inr (Or.inr (Or.inl ?_))⟩
    intro z member
    exact (M.section15WeakCell_unmarked_time orientation hm.1 hn.1 hm.2
      (M.section15_pieceBondBetween_bondAdjacent path allC bond) member).le
  · exact Or.inr (M.section15WeakCell_goodThirtyThreeB orientation path allC acyclic top
      d epsilon profile ⟨shape, shapeA⟩ inside)

/-- Goodness on the actual profile cell for every original B refinement
of the same core run. No all-thirty-three-good premise is used. -/
theorem Section15MaintrCoreRun.weak_goodThirtyThreeB
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrUpCoreRun orientation A S steps T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A))
    (d : ℕ) (epsilon : ℝ) (profile : M.Section15WeakTest orientation A → Bool)
    (unmarked : S ∩ A ⊆ A \ M.section15WeakMarks orientation profile) :
    ∀ entry ∈ section15MaintrCoreRefinements steps,
      M.PieceIsThirtyThreeB entry.1.remaining entry.2 →
        M.ToyGoodThirtyThreeB d epsilon (M.section15WeakCell orientation d epsilon profile)
          entry.1.remaining entry.2 := by
  intro entry member shape
  exact M.section15WeakCell_goodThirtyThreeB orientation path allC acyclic top d epsilon
    profile shape (run.thirtyThreeB_unmarked path acyclic allC noTwo top bottom
      orientation w seedGone noTop unmarked entry member shape)

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Instantiate the actual componentwise SELECT2 algorithm with the
derived physical weak marks, then prove goodness at its exact chosen
core's original refinement entries throughout the same profile cell. -/
theorem section15MaintrUpCore_weak_goodThirtyThreeB
    (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (d : ℕ) (epsilon : ℝ)
    (profile : data.incidence.Section15WeakTest orientation A → Bool) :
    let marks := data.incidence.section15WeakMarks orientation profile
    let state := (data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState
    ∀ entry ∈ section15MaintrCoreRefinements
      (data.incidence.section15MaintrCoreExecution A (data.incidence.section15XPlus orientation A)
        state.remaining).1,
      data.incidence.PieceIsThirtyThreeB entry.1.remaining entry.2 →
        data.incidence.ToyGoodThirtyThreeB d epsilon
          (data.incidence.section15WeakCell orientation d epsilon profile)
          entry.1.remaining entry.2 := by
  intro marks state entry member shape
  exact data.incidence.section15WeakCell_goodThirtyThreeB orientation wf.linePathWellFormed
    allC wf.parentAcyclic wf.atomsHaveTwoTopPorts d epsilon profile shape
      (data.section15MaintrUpCore_thirtyThreeB_unmarked wf allC orientation w full noTwo
        marks entry member shape)

end
end Boltzmann.Molecule.MoleculeData
