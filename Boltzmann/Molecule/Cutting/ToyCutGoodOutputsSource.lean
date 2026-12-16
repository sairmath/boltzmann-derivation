module

public import Boltzmann.Molecule.Cutting.ToyCutUpGoodOutputs
public import Boltzmann.Molecule.Cutting.ToyCutDownGoodOutputs
public import Boltzmann.Molecule.Cutting.ToyCutMainReaderCompose

/-!
# UP and DOWN goodness on a common original source

An actual algorithm input may itself be an output of earlier cuts. The
input support is the image of the original support under its actual reader.
Reader composition transports the same run's pointwise goodness and exact
good-thirty-three count to the common original source domain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

private theorem precompose_outputs (source origin : RawIncidence) (d : ℕ)
    (epsilon : ℝ)
    (reader : Definition73AllEdgeRealAssociatedVariables d origin →
      Definition73AllEdgeRealAssociatedVariables d source)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d origin))
    (outputs : List (ToyCutReadOutput source d)) (n : ℕ)
    (hgood : (∀ output ∈ outputs,
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' (reader '' support)) Finset.univ Finset.univ) ∧
      (outputs.filter fun output => decide
        (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' (reader '' support)) Finset.univ Finset.univ)).length = n) :
    let mapped := outputs.map (fun output =>
      (⟨output.1, output.2 ∘ reader⟩ : ToyCutReadOutput origin d))
    (∀ output ∈ mapped,
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ) ∧
      (mapped.filter fun output => decide
        (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ)).length = n := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro output member shape
    obtain ⟨original, ho, rfl⟩ := List.mem_map.mp member
    simpa only [Set.image_image, Function.comp_def] using hgood.1 original ho shape
  · simpa only [List.filter_map, List.length_map, Set.image_image,
      Function.comp_def] using hgood.2

/-- The supplied actual UP run is good on the common original support,
with the same original thirty-three counter and literal composed readers. -/
theorem toyCutUp_actual_good_outputs_source (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (source : RawIncidence) (d : ℕ) (epsilon : ℝ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon (reader '' support))
    {fin : RawIncidence.UpState data.incidence}
    {steps : List (RawIncidence.UpState data.incidence × Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyUpRun data.incidence.initialUpState steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops) :
    let outputs := (data.incidence.toyCutMainActionsReaders hC Finset.univ
      data hdata data.incidence.toyCutInitialStateMap ops source d reader).1
    (∀ output ∈ outputs,
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ) ∧
    (outputs.filter fun output => decide
      (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ)).length =
      data.incidence.toyUpCount data.incidence.PieceIsThirtyThree steps := by
  have hg := data.toyCutUp_actual_good_outputs hdata hC d epsilon
    (reader '' support) hgood run paired
  have hc := data.incidence.toyCutMainActionsReaders_comp hC Finset.univ data hdata
    data.incidence.toyCutInitialStateMap ops data.incidence source d id reader
  change (data.incidence.toyCutMainActionsReaders hC Finset.univ data hdata
    data.incidence.toyCutInitialStateMap ops source d reader) = _ at hc
  dsimp only
  rw [hc]
  exact precompose_outputs data.incidence source d epsilon reader support _ _ hg

/-- The supplied actual DOWN run uses the same common source support and
retains the exact original-direction thirty-three counter. -/
theorem toyCutDown_actual_good_outputs_source (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (source : RawIncidence) (d : ℕ) (epsilon : ℝ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon (reader '' support))
    {fin : RawIncidence.UpState data.incidence.toyReverse}
    {steps : List (RawIncidence.UpState data.incidence.toyReverse × Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyDownRun data.incidence.toyReverse.initialUpState steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops) :
    let outputs := (data.incidence.toyCutMainActionsReaders hC Finset.univ
      data hdata data.incidence.toyCutInitialStateMap ops source d reader).1
    (∀ output ∈ outputs,
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ) ∧
    (outputs.filter fun output => decide
      (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ)).length =
      data.incidence.toyReverse.toyUpCount data.incidence.PieceIsThirtyThree steps := by
  have hg := data.toyCutDown_actual_good_outputs hdata hC d epsilon
    (reader '' support) hgood run paired
  have hc := data.incidence.toyCutMainActionsReaders_comp hC Finset.univ data hdata
    data.incidence.toyCutInitialStateMap ops data.incidence source d id reader
  change (data.incidence.toyCutMainActionsReaders hC Finset.univ data hdata
    data.incidence.toyCutInitialStateMap ops source d reader) = _ at hc
  dsimp only
  rw [hc]
  exact precompose_outputs data.incidence source d epsilon reader support _ _ hg

end Boltzmann.Molecule.MoleculeData
