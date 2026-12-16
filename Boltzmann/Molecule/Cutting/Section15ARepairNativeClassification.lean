module

public import Boltzmann.Molecule.Cutting.Section15ARepairNativeTree
public import Boltzmann.Molecule.Cutting.Section15CombinedARepairBlock
public import Boltzmann.Molecule.Cutting.Section15MaintrCoreShapes
public import Boltzmann.Molecule.Cutting.ToyCutWholeComponent

/-!
# Native classification of the constructed optional A-repair outputs

Source: Lemma 12.6 and Definition 9.4. The existing exact reader-block
certificate is transported to its literal native outputs. A good A stays
one native Good; the actual binary repair is native GoodThree followed by
native NormalTwo. The FIRST good test uses the complete supplied native
prior list, not the empty list. Input invariants exclude hidden empty-end
components, and NoTwo is retained in the native qualification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

/-- The constructed reader block has elementary, non-Four actual outputs.
This structural projection needs no native qualification or empty-end
assumption, and is suitable for original-trace shape-budget induction. -/
theorem RawIncidence.Section15ARepairBlockGood.elementary_noFour
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior outputs : List (ToyCutReadOutput M d)}
    (block : M.Section15ARepairBlockGood d epsilon support prior outputs) :
    ∀ output ∈ outputs,
      output.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.1.incidence.PieceIsFour Finset.univ Finset.univ := by
  rcases block with ⟨first, rfl, good⟩ | ⟨first, second, rfl, weak, two⟩
  · intro output member
    have same := List.mem_singleton.mp member
    subst output
    exact first.1.incidence.section15MaintrCore_shapes_noFour (Or.inr (Or.inr good.1.1))
  · intro output member
    rcases List.mem_cons.mp member with same | member
    · subst output
      exact first.1.incidence.section15MaintrCore_shapes_noFour (Or.inr (Or.inl weak.1))
    · have same := List.mem_singleton.mp member
      subst output
      exact second.1.incidence.section15MaintrCore_shapes_noFour (Or.inl two)

/-- Exact native output alternatives, together with per-leaf elementary
qualification and independent exclusion of Bad. This is a proved result
predicate, not an external input to the source construction. -/
def Section15ARepairNativeClassified {source : MoleculeData} {d : ℕ}
    (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (prior outputs : List (Section15NativeOutput source d)) : Prop :=
  ((∃ first, outputs = [first] ∧ Section15NativeOutput.Good epsilon support prior first) ∨
    (∃ first second, outputs = [first, second] ∧
      Section15NativeOutput.Good epsilon support prior first ∧
      second.1.1.incidence.PieceIsTwo Finset.univ Finset.univ ∧
      Section15NativeOutput.Normal epsilon support (prior ++ [first]) second)) ∧
  ∀ output ∈ outputs, Section15NativeCComponent output.1.1 ∧
    output.1.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧ ¬ Section15NativeOutput.Bad output

theorem Section15ARepairNativeClassified.length {source : MoleculeData} {d : ℕ}
    {epsilon : ℝ} {support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
    {prior outputs : List (Section15NativeOutput source d)}
    (classified : Section15ARepairNativeClassified epsilon support prior outputs) :
    outputs.length = 1 ∨ outputs.length = 2 := by
  rcases classified.1 with ⟨first, rfl, _⟩ | ⟨first, second, rfl, _⟩ <;> simp

private theorem native_of_invariants {source : MoleculeData} {d : ℕ}
    (output : Section15NativeOutput source d)
    (invariants : output.1.1.WellFormed ∧ output.1.1.IsCMolecule ∧
      output.1.1.incidence.NoTwoOvSegments ∧ output.1.1.incidence.emptyEndEdges = ∅)
    (shape : output.1.1.incidence.PieceIsElementary Finset.univ Finset.univ)
    (noFour : ¬ output.1.1.incidence.PieceIsFour Finset.univ Finset.univ) :
    Section15NativeCComponent output.1.1 ∧
      output.1.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧ ¬ Section15NativeOutput.Bad output := by
  refine ⟨⟨invariants.1, invariants.2.1, invariants.2.2.1,
    output.1.1.toy_wholeElementary_moleculeComponent_card invariants.1 invariants.2.1
      invariants.2.2.2 shape⟩, shape, ?_⟩
  rintro ⟨_, four | ⟨edge, _, form⟩⟩
  · exact noFour four
  · have impossible := (output.1.1.incidence.mem_emptyEndEdges edge).mpr form
    rw [invariants.2.2.2] at impossible
    exact Finset.notMem_empty edge impossible

private theorem classify_block {source : MoleculeData} {d : ℕ}
    (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (prior outputs : List (Section15NativeOutput source d))
    (invariants : ∀ output ∈ outputs, output.1.1.WellFormed ∧ output.1.1.IsCMolecule ∧
      output.1.1.incidence.NoTwoOvSegments ∧ output.1.1.incidence.emptyEndEdges = ∅)
    (block : source.incidence.Section15ARepairBlockGood d epsilon support
      (prior.map Sigma.fst) (outputs.map Sigma.fst)) :
    Section15ARepairNativeClassified epsilon support prior outputs := by
  rcases block with ⟨raw, equal, good⟩ | ⟨rawFirst, rawSecond, equal, weak, two⟩
  · obtain ⟨first, outputEq, readerEq⟩ := List.map_eq_singleton_iff.mp equal
    have goodFirst : first.1.1.incidence.ToyGoodThirtyThreeA first.1.1.layers d epsilon
        (first.1.2 '' support) Finset.univ Finset.univ := readerEq ▸ good
    have shapes := first.1.1.incidence.section15MaintrCore_shapes_noFour (Or.inr (Or.inr goodFirst.1.1))
    have native := native_of_invariants first (invariants first (by rw [outputEq]; simp)) shapes.1 shapes.2
    refine ⟨Or.inl ⟨first, outputEq, native.1, Or.inr (Or.inl goodFirst)⟩, ?_⟩
    intro output member
    have same : output = first := by simpa only [outputEq, List.mem_singleton] using member
    exact same ▸ native
  · obtain ⟨first, rest, outputEq, firstEq, restEq⟩ := List.map_eq_cons_iff.mp equal
    obtain ⟨second, tailEq, secondEq⟩ := List.map_eq_singleton_iff.mp restEq
    have fullEq : outputs = [first, second] := by rw [outputEq, tailEq]
    have weakFirst : source.incidence.Section15NativeWeakGoodThree d epsilon support
        (prior.map Sigma.fst) first.1 := firstEq ▸ weak
    have twoSecond : second.1.1.incidence.PieceIsTwo Finset.univ Finset.univ := secondEq ▸ two
    have firstShapes := first.1.1.incidence.section15MaintrCore_shapes_noFour (Or.inr (Or.inl weakFirst.1))
    have secondShapes := second.1.1.incidence.section15MaintrCore_shapes_noFour (Or.inl twoSecond)
    have firstNative := native_of_invariants first (invariants first (by rw [fullEq]; simp))
      firstShapes.1 firstShapes.2
    have secondNative := native_of_invariants second (invariants second (by rw [fullEq]; simp))
      secondShapes.1 secondShapes.2
    refine ⟨Or.inr ⟨first, second, fullEq,
      Section15NativeOutput.good_of_weak epsilon support prior first firstNative.1 weakFirst,
      twoSecond, secondNative.1, Or.inl twoSecond⟩, ?_⟩
    intro output member
    rw [fullEq] at member
    rcases List.mem_cons.mp member with same | member
    · exact same ▸ firstNative
    · exact List.mem_singleton.mp member ▸ secondNative

namespace MoleculeData

/-- Transport the EXISTING constructed reader-block certificate on these
exact actual macro outputs. The source endpoint derives that certificate
from the combined cell; no new final-output goodness hypothesis is added. -/
theorem section15ARepairNativeOutputs_classified (current : MoleculeData) (wf : current.WellFormed)
    (allC : current.IsCMolecule) (noTwo : current.incidence.NoTwoOvSegments)
    (noEmpty : current.incidence.emptyEndEdges = ∅)
    (A : Finset current.incidence.Atom) (internalCuts : List (Finset current.incidence.Atom))
    (source : MoleculeData) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d current.incidence)
    (origin : Section15NativeReadOrigin source d ⟨current, reader⟩)
    (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (prior : List (Section15NativeOutput source d))
    (block : source.incidence.Section15ARepairBlockGood d epsilon support (prior.map Sigma.fst)
      (current.toyCutMacroExecutionReaders wf A internalCuts source.incidence d reader).1) :
    Section15ARepairNativeClassified epsilon support prior
      (current.section15ARepairNativeOutputs wf A internalCuts source d reader origin) := by
  apply classify_block epsilon support prior _
    (current.section15ARepairNativeOutputs_invariants wf allC noTwo noEmpty A internalCuts source d reader origin)
  rw [current.section15ARepairNativeOutputs_forget wf A internalCuts source d reader origin]
  exact block

end MoleculeData
end
end Boltzmann.Molecule
