module

public import Boltzmann.Molecule.Cutting.Section15OptionOneDownMacroTransfer
public import Boltzmann.Molecule.Cutting.Section15OptionOneDownWeakCounts

/-!
# Original DOWN weak gain on the same free-macro cut positions

Source: Proposition 15.10(1), (15.7). The exact original decoder is
injective and preserves singleton cuts and chronological indices. Thus
the already proved original gain passes to the whole working macro's
actual-reader image cell. The image retains all prior coordinates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (A : Finset data.incidence.Atom)

set_option quotPrecheck false in
local notation "M" => data.incidence
set_option quotPrecheck false in
local notation "N" => ((M).section15Select2Macro Finset.univ (M).toyCutInitialStateMap wf A).incidence
set_option quotPrecheck false in
local notation "decoder" => (M).section15Select2MacroAtomEquiv Finset.univ
  (M).toyCutInitialStateMap wf.linePathWellFormed allC wf A (Finset.subset_univ A)

include allC full noTwo

theorem section15OptionOneDownWeakGood_macro_card_le
    {fin : UpState (N).toyReverse} {steps : List (UpState (N).toyReverse × Finset (N).Atom)}
    (run : (N).ToyDownRun (N).toyReverse.initialUpState steps fin)
    (d : ℕ) (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d M)) :
    ((M).section15OptionOneWeakGoodIndices d epsilon support
      (section15OptionOneDecodedRecords («N» := (N).toyReverse) decoder steps)).card ≤
    ((N).section15OptionOneWeakGoodIndices d epsilon
      ((data.section15OptionOneMacroRead wf A d).2 '' support)
      ((N).toyReverse.section15OptionOneRecords steps)).card := by
  let originals := section15OptionOneDecodedRecords («N» := (N).toyReverse) decoder steps
  let macroRecords := (N).toyReverse.section15OptionOneRecords steps
  let originalGood := (M).section15OptionOneWeakGoodIndices d epsilon support originals
  let macroGood := (N).section15OptionOneWeakGoodIndices d epsilon
    ((data.section15OptionOneMacroRead wf A d).2 '' support) macroRecords
  have originalLength : originals.length = steps.length := List.length_map _
  have macroLength : macroRecords.length = steps.length := List.length_map _
  let assign (i : Fin originals.length) : Fin macroRecords.length :=
    ⟨i.val, macroLength.symm ▸ (originalLength ▸ i.isLt)⟩
  have selected (i : Fin originals.length) (member : i ∈ originalGood) : assign i ∈ macroGood := by
    let source : Fin steps.length := ⟨i.val, originalLength ▸ i.isLt⟩
    obtain ⟨a, singleton, good⟩ := (Finset.mem_filter.mp member).2
    have singleton' : section15OptionOneDecodeSet decoder (steps.get source).2 = {a} := by
      simpa only [originals, section15OptionOneDecodedRecords, List.get_eq_getElem,
        List.getElem_map, source, section15OptionOneDecodeSet] using singleton
    have ain : a ∈ section15OptionOneDecodeSet decoder (steps.get source).2 :=
      singleton'.symm ▸ Finset.mem_singleton_self a
    obtain ⟨b, bMember, decodedB⟩ := Finset.mem_image.mp ain
    have cutSingleton : (steps.get source).2 = {b} := by
      ext x
      rw [Finset.mem_singleton]
      constructor
      · intro member
        have decoded : (decoder x).val ∈ section15OptionOneDecodeSet decoder (steps.get source).2 :=
          Finset.mem_image.mpr ⟨x, member, rfl⟩
        rw [singleton'] at decoded
        exact section15OptionOneDecode_injective decoder
          ((Finset.mem_singleton.mp decoded).trans decodedB.symm)
      · rintro rfl
        exact bMember
    have sourceMember := List.get_mem steps source
    have live := run.section15_entry_cut_subset (N).toyReverse.toyUp_initial_invariant
      (steps.get source) sourceMember bMember
    have good' : (M).Section15WeakGoodThree d epsilon support
        (section15OptionOneDecodedRecords («N» := (N).toyReverse) decoder (steps.take i.val))
        (section15OptionOneDecodeState decoder (steps.get source).1.remaining) (decoder b).val := by
      rw [decodedB]
      simpa only [originals, section15OptionOneDecodedRecords, ← List.map_take,
        List.get_eq_getElem, List.getElem_map, source, section15OptionOneDecodeState,
        section15OptionOneDecodeSet] using good
    have macroGood' := data.section15OptionOneDownWeakGood_macro_transfer wf allC full noTwo A run
      d epsilon support i.val (steps.get source).1.remaining b live good'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, b, ?_, ?_⟩
    · simpa only [macroRecords, section15OptionOneRecords, List.get_eq_getElem,
        List.getElem_map, source, assign] using cutSingleton
    · simpa only [macroRecords, section15OptionOneRecords, ← List.map_take,
        List.get_eq_getElem, List.getElem_map, source, assign] using macroGood'
  have injective : Function.Injective assign := by
    intro i j same
    have sameVal : (assign i).val = (assign j).val := congrArg Fin.val same
    exact Fin.ext sameVal
  calc
    originalGood.card = (originalGood.image assign).card := (Finset.card_image_of_injective _ injective).symm
    _ ≤ macroGood.card := Finset.card_le_card (by
      intro i member
      obtain ⟨j, inGood, rfl⟩ := Finset.mem_image.mp member
      exact selected j inGood)

/-- The printed gain now holds on the exact working-macro positions,
with its real initial reader and a fixed uniform original cell. -/
theorem section15OptionOneDownWeakGood_macro_source_gain
    (orientation : (M).BondOrientationWellFormed)
    (connected : ((M).bondSimpleGraph A).Preconnected) (nonempty : A.Nonempty)
    {fin : UpState (N).toyReverse} {steps : List (UpState (N).toyReverse × Finset (N).Atom)}
    (run : (N).ToyDownRun (N).toyReverse.initialUpState steps fin) (done : fin.remaining = ∅)
    (d : ℕ) (epsilon : ℝ) (profile : (M).Section15WeakTest orientation A → Bool) :
    (((M).section15WeakMarks orientation profile).card : ℝ) / 10 -
        (M).recollisionNumber orientation A - 1 ≤
    (((N).section15OptionOneWeakGoodIndices d epsilon
      ((data.section15OptionOneMacroRead wf A d).2 '' (M).section15WeakCell orientation d epsilon profile)
      ((N).toyReverse.section15OptionOneRecords steps)).card : ℝ) := by
  have sourceGain := data.section15OptionOneDownWeakGood_source_gain wf allC full noTwo orientation A
    connected nonempty run done d epsilon profile
  have macroCount := data.section15OptionOneDownWeakGood_macro_card_le wf allC full noTwo A run
    d epsilon ((M).section15WeakCell orientation d epsilon profile)
  exact sourceGain.trans (Nat.cast_le.mpr macroCount)

end
end Boltzmann.Molecule.MoleculeData
