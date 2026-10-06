module

public import Boltzmann.Molecule.Cutting.Section15WeakCountMonotonicity
public import Boltzmann.Molecule.Cutting.ToyGoodness

/-!
# Raw same-reader candidates for selective MAINTR counting

Source: Definition 9.4 and Proposition 15.10's local-to-global counting
bookkeeping. A candidate is a proved actual good A/B or the established
sufficient weak-good-three criterion, with its literal earlier list.
This is a list/classification interface, not a construction of selective
repair, an assumed global gain, or closure of an original proposition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

/-- A local sufficient good candidate on its actual common-source reader
and actual earlier prefix. A/B goodness is independent of the prior list. -/
def Section15SelectiveRawGood (M : RawIncidence) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (prior : List (ToyCutReadOutput M d)) (output : ToyCutReadOutput M d) : Prop :=
  output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
      (output.2 '' support) Finset.univ Finset.univ ∨
    M.Section15NativeWeakGoodThree d epsilon support prior output

variable {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
  {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
  {prior : List (ToyCutReadOutput M d)} {output : ToyCutReadOutput M d}

/-- Every candidate has a genuine port, so a qualified component-empty
leaf cannot be used as a Good witness. -/
theorem Section15SelectiveRawGood.hasPort
    (good : M.Section15SelectiveRawGood d epsilon support prior output) :
    Nonempty output.1.incidence.Port := by
  rcases good with (goodA | goodB) | weak
  · obtain ⟨_, _, _, _, ⟨p, _, _⟩, _⟩ := goodA.1.1
    exact ⟨p⟩
  · obtain ⟨_, _, _, _, ⟨p, _, _⟩, _⟩ := goodB.1.1
    exact ⟨p⟩
  · obtain ⟨_, _, _, _, ⟨p, _, _⟩, _⟩ := weak
    exact ⟨p⟩

/-- Restrict the one original support and preserve actual earlier
witness membership without altering the output data or its reader. -/
theorem Section15SelectiveRawGood.mono
    (good : M.Section15SelectiveRawGood d epsilon support prior output)
    {smaller : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {extended : List (ToyCutReadOutput M d)}
    (restriction : smaller ⊆ support)
    (earlier : ∀ previous ∈ prior, previous ∈ extended) :
    M.Section15SelectiveRawGood d epsilon smaller extended output := by
  rcases good with pair | weak
  · exact Or.inl (pair.restrict (Set.image_mono restriction))
  · exact Or.inr (weak.mono restriction earlier)

/-- A concrete before/output/after local witness determines its literal
index in the block. Equal output values at other indices are irrelevant. -/
theorem section15SelectiveRawGood_block_position
    {block : List (ToyCutReadOutput M d)}
    (witness : ∃ before output after, block = before ++ output :: after ∧
      M.Section15SelectiveRawGood d epsilon support (prior ++ before) output) :
    ∃ j : Fin block.length,
      M.Section15SelectiveRawGood d epsilon support
        (prior ++ block.take j.val) (block.get j) := by
  obtain ⟨before, output, after, equal, good⟩ := witness
  let j : Fin block.length := ⟨before.length, by simp [equal]⟩
  refine ⟨j, ?_⟩
  simpa [j, equal, List.get_eq_getElem] using good

end
end Boltzmann.Molecule.RawIncidence
