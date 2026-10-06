module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveDnSpineShapes
public import Boltzmann.Molecule.Cutting.Section15RepairedATraceShapes

/-!
# The unchanged DN spine retains the original Four budget

Source: the MAINTRDN dual of Proposition 15.10(2), the original
estimate (15.8). Counts use original-incidence leaves and original readers.
The actual core contributes exactly zero Four outputs, so removing it
leaves the Four count unchanged. The original complete tree permutation
is used only for counting, then all reader fields are forgotten by their
proved exact identities. The resulting integer lower bound is the
original seed/mark/recollision budget with unchanged constants.
No output count or original proposition conclusion is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (lower : (data.incidence.section15XMinus orientation A).Nonempty)
  (marks : Finset data.incidence.Atom) (d : ℕ)

/-- The literal raw spine's Four multiplicity equals that of the original
complete retained executor, because its omitted actual core has no Four. -/
theorem section15MaintrDnSelectiveSpine_four_eq_original :
    section15RepairedFourCount
      (data.section15MaintrDnSelectiveSpine wf allC orientation w full noTwo connected lower marks d) =
    let actual := data.section15MaintrDnOptionTwoExecution wf allC orientation w full noTwo connected lower marks
    section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
      (actual.outputs ++ actual.sweepRemainders ++ [actual.remainder]) := by
  let read := data.section15MaintrDnOptionTwoReadResult wf allC orientation w full noTwo connected lower marks d
  let actual := data.section15MaintrDnOptionTwoExecution wf allC orientation w full noTwo connected lower marks
  have coreZero := (data.section15MaintrDnCore_actual_elementary_four_count wf allC orientation
    w full noTwo connected lower marks).2
  rw [← data.section15MaintrDnCoreReadOutputs_forget wf allC orientation w full noTwo
    connected lower marks d] at coreZero
  simp only [section15ActualOutputCount, List.filter_map, List.length_map] at coreZero
  change section15RepairedFourCount
    (data.section15MaintrDnCoreReadOutputs wf allC orientation noTwo marks d (A := A)) = 0 at coreZero
  have fullCount : section15RepairedFourCount
      (data.section15MaintrDnSelectiveSpine wf allC orientation w full noTwo connected lower marks d) =
      section15RepairedFourCount
        (data.section15MaintrDnOptionTwoNativeTree wf allC orientation noTwo marks d w full connected lower).leaves := by
    rw [section15MaintrDnSelectiveSpine, section15MaintrDnOptionTwoNativeTree_leaves]
    simp only [section15RepairedFourCount_append, coreZero, Nat.zero_add]
  have perm := data.section15MaintrDnOptionTwoNativeTree_retained_perm wf allC orientation noTwo marks d
    w full connected lower
  have permCount := (perm.filter (fun output => decide
    (output.1.incidence.PieceIsFour Finset.univ Finset.univ))).length_eq
  change section15RepairedFourCount
      (data.section15MaintrDnOptionTwoNativeTree wf allC orientation noTwo marks d w full connected lower).leaves =
    section15RepairedFourCount (read.outputs ++ read.sweepRemainders ++ [read.remainder]) at permCount
  have fields := data.section15MaintrDnOptionTwoReadResult_forget wf allC orientation w full noTwo connected lower marks d
  have outputEq := congrArg Prod.fst fields
  have residualEq := congrArg (fun fields => fields.2.1) fields
  have finalEq := congrArg (fun fields => fields.2.2) fields
  change read.outputs.map Sigma.fst = actual.outputs at outputEq
  change read.sweepRemainders.map Sigma.fst = actual.sweepRemainders at residualEq
  change read.remainder.1 = actual.remainder at finalEq
  have forget : (read.outputs ++ read.sweepRemainders ++ [read.remainder]).map Sigma.fst =
      actual.outputs ++ actual.sweepRemainders ++ [actual.remainder] := by
    simp only [List.map_append, List.map_cons, List.map_nil, outputEq, residualEq, finalEq]
  rw [fullCount, permCount]
  change section15RepairedFourCount (read.outputs ++ read.sweepRemainders ++ [read.remainder]) =
    section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
      (actual.outputs ++ actual.sweepRemainders ++ [actual.remainder])
  rw [← forget]
  simp only [section15RepairedFourCount, section15ActualOutputCount, List.filter_map,
    List.length_map, Function.comp_def]

/-- The original integer Four budget on the exact unchanged spine. All
source connectedness/attachment requirements remain explicit, and the
supplied marks are the exact marks used in the actual prefix. -/
theorem section15MaintrDnSelectiveSpine_four_le
    (native : Subsingleton data.incidence.MoleculeComponent) (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.minus, ∃ b : data.incidence.AtomIn w.minus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.minus a b ∧ data.incidence.Parent c b.1) :
    (section15RepairedFourCount
      (data.section15MaintrDnSelectiveSpine wf allC orientation w full noTwo connected lower marks d) : ℤ) ≤
      (data.incidence.section15XMinusZero orientation A).card + marks.card +
        data.incidence.recollisionNumber orientation A := by
  rw [section15MaintrDnSelectiveSpine_four_eq_original]
  exact (data.section15MaintrDnOptionTwo_retained_structural_counts_of_noTwo wf allC orientation
    w full noTwo connected lower marks (data.section15OptionOne_native_bond_preconnected wf allC native)
    nonempty attached).2

end
end Boltzmann.Molecule.MoleculeData
