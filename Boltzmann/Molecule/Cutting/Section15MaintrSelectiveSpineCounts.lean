module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveSpineShapes
public import Boltzmann.Molecule.Cutting.Section15RepairedATraceShapes

/-!
# The unchanged UP spine retains the original Four budget

Source: Proposition 15.10(2), the original estimate (15.8).
The actual core contributes exactly zero Four outputs, so removing it
leaves the Four count unchanged. The original complete tree permutation
is used only for counting, then all reader fields are forgotten by their
proved exact identities. The resulting integer upper bound is the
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
  (upper : (data.incidence.section15XPlus orientation A).Nonempty)
  (marks : Finset data.incidence.Atom) (d : ℕ)

/-- The literal raw spine's Four multiplicity equals that of the original
complete retained executor, because its omitted actual core has no Four. -/
theorem section15MaintrUpSelectiveSpine_four_eq_original :
    section15RepairedFourCount
      (data.section15MaintrUpSelectiveSpine wf allC orientation w full noTwo connected upper marks d) =
    let actual := data.section15MaintrUpOptionTwoExecution wf allC orientation w full noTwo connected upper marks
    section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
      (actual.outputs ++ actual.sweepRemainders ++ [actual.remainder]) := by
  let read := data.section15MaintrUpOptionTwoReadResult wf allC orientation w full noTwo connected upper marks d
  let actual := data.section15MaintrUpOptionTwoExecution wf allC orientation w full noTwo connected upper marks
  have coreZero := (data.section15MaintrUpCore_actual_elementary_four_count wf allC orientation
    w full noTwo marks connected upper).2
  rw [← data.section15MaintrUpCoreReadOutputs_forget wf allC orientation w full noTwo
    connected upper marks d] at coreZero
  simp only [section15ActualOutputCount, List.filter_map, List.length_map] at coreZero
  change section15RepairedFourCount
    (data.section15MaintrUpCoreReadOutputs wf allC orientation noTwo marks d (A := A)) = 0 at coreZero
  have fullCount : section15RepairedFourCount
      (data.section15MaintrUpSelectiveSpine wf allC orientation w full noTwo connected upper marks d) =
      section15RepairedFourCount
        (data.section15MaintrUpOptionTwoNativeTree wf allC orientation noTwo marks d w full connected upper).leaves := by
    rw [section15MaintrUpSelectiveSpine, section15MaintrUpOptionTwoNativeTree_leaves]
    simp only [section15RepairedFourCount_append, coreZero, Nat.zero_add]
  have perm := data.section15MaintrUpOptionTwoNativeTree_retained_perm wf allC orientation noTwo marks d
    w full connected upper
  have permCount := (perm.filter (fun output => decide
    (output.1.incidence.PieceIsFour Finset.univ Finset.univ))).length_eq
  change section15RepairedFourCount
      (data.section15MaintrUpOptionTwoNativeTree wf allC orientation noTwo marks d w full connected upper).leaves =
    section15RepairedFourCount (read.outputs ++ read.sweepRemainders ++ [read.remainder]) at permCount
  have fields := data.section15MaintrUpOptionTwoReadResult_forget wf allC orientation w full noTwo connected upper marks d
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
theorem section15MaintrUpSelectiveSpine_four_le
    (native : Subsingleton data.incidence.MoleculeComponent) (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.plus, ∃ b : data.incidence.AtomIn w.plus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.plus a b ∧ data.incidence.Parent b.1 c) :
    (section15RepairedFourCount
      (data.section15MaintrUpSelectiveSpine wf allC orientation w full noTwo connected upper marks d) : ℤ) ≤
      (data.incidence.section15XPlusZero orientation A).card + marks.card +
        data.incidence.recollisionNumber orientation A := by
  rw [section15MaintrUpSelectiveSpine_four_eq_original]
  exact (data.section15MaintrUpOptionTwo_retained_structural_counts_of_noTwo wf allC orientation
    w full noTwo connected upper marks (data.section15OptionOne_native_bond_preconnected wf allC native)
    nonempty attached).2

end
end Boltzmann.Molecule.MoleculeData
