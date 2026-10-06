module

public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakGoodTarget

/-!
# Option 1: the original weak-three numerical gain

Locked source: arXiv:2408.07818v3, Proposition 15.10(1), equation (15.7).
Good indices below are actual original cut positions with the fixed-cell
weak-three criterion and exact prior prefix. Distinct charged ordinary
atoms inject into distinct singleton positions. This proves the printed
`|Y1| / 10 - rho(A) - 1` constant without assuming any good count. These
original-piece counts are not yet a complete-output native reader theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

def section15OptionOneWeakGoodIndices (M : RawIncidence) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (records : List (Finset M.Atom × Finset M.Atom)) : Finset (Fin records.length) :=
  Finset.univ.filter fun i => ∃ a : M.Atom, (records.get i).2 = {a} ∧
    M.Section15WeakGoodThree d epsilon support (records.take i.val) (records.get i).1 a

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (orientation : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)

set_option quotPrecheck false in
local notation "M" => data.incidence
set_option quotPrecheck false in
local notation "N" => ((M).section15Select2Macro Finset.univ (M).toyCutInitialStateMap wf A).incidence
set_option quotPrecheck false in
local notation "decoder" => (M).section15Select2MacroAtomEquiv Finset.univ
  (M).toyCutInitialStateMap wf.linePathWellFormed allC wf A (Finset.subset_univ A)

include full noTwo

/-- Different ordinary charged original atoms yield different genuinely
good singleton positions, even if other outputs have repeated shapes. -/
theorem section15OptionOneWeakGood_ordinary_card_le
    {fin : UpState N} {steps : List (UpState N × Finset (N).Atom)}
    (run : (N).ToyUpRun (N).initialUpState steps fin) (done : fin.remaining = ∅)
    (d : ℕ) (epsilon : ℝ) (profile : (M).Section15WeakTest orientation A → Bool) :
    let records := section15OptionOneDecodedRecords decoder steps
    (((M).section15WeakChargeTargets orientation ((M).section15OptionOneCutRank records) profile) \
      section15OptionOneDecodeSet decoder ((N).section15OptionOneExceptionalAtoms steps)).card ≤
      ((M).section15OptionOneWeakGoodIndices d epsilon
        ((M).section15WeakCell orientation d epsilon profile) records).card := by
  let records := section15OptionOneDecodedRecords decoder steps
  let targets := (M).section15WeakChargeTargets orientation ((M).section15OptionOneCutRank records) profile
  let exceptions := section15OptionOneDecodeSet decoder ((N).section15OptionOneExceptionalAtoms steps)
  let ordinary := targets \ exceptions
  let good := (M).section15OptionOneWeakGoodIndices d epsilon
    ((M).section15WeakCell orientation d epsilon profile) records
  have existsIndex (a : {a : (M).Atom // a ∈ ordinary}) :
      ∃ i : Fin records.length, (records.get i).2 = {a.val} ∧
        (M).Section15WeakGoodThree d epsilon ((M).section15WeakCell orientation d epsilon profile)
          (records.take i.val) (records.get i).1 a.val :=
    data.section15OptionOneWeakGood_target wf allC full noTwo orientation A run done d epsilon profile
      (Finset.mem_sdiff.mp a.property).1 (Finset.mem_sdiff.mp a.property).2
  let assign (a : {a : (M).Atom // a ∈ ordinary}) : Fin records.length := Classical.choose (existsIndex a)
  have selected (a : {a : (M).Atom // a ∈ ordinary}) : assign a ∈ good :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.val, Classical.choose_spec (existsIndex a)⟩
  have injective : Function.Injective assign := by
    intro a b equal
    apply Subtype.ext
    apply Finset.singleton_injective
    exact (Classical.choose_spec (existsIndex a)).1.symm.trans
      ((congrArg (fun i => (records.get i).2) equal).trans (Classical.choose_spec (existsIndex b)).1)
  calc
    ordinary.card = ordinary.attach.card := Finset.card_attach.symm
    _ = (ordinary.attach.image assign).card := (Finset.card_image_of_injective _ injective).symm
    _ ≤ good.card := Finset.card_le_card (by
      intro i member
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp member
      exact selected a)

/-- A slightly stronger integer estimate implies the printed factor ten.
Its exceptions are the actual original decoded exceptional atoms. -/
theorem section15OptionOneWeakGood_five_bound
    (connected : ((M).bondSimpleGraph A).Preconnected) (nonempty : A.Nonempty)
    {fin : UpState N} {steps : List (UpState N × Finset (N).Atom)}
    (run : (N).ToyUpRun (N).initialUpState steps fin) (done : fin.remaining = ∅)
    (d : ℕ) (epsilon : ℝ) (profile : (M).Section15WeakTest orientation A → Bool) :
    let records := section15OptionOneDecodedRecords decoder steps
    (((M).section15WeakMarks orientation profile).card : ℤ) ≤
      5 * (((M).section15OptionOneWeakGoodIndices d epsilon
        ((M).section15WeakCell orientation d epsilon profile) records).card : ℤ) +
        10 * (M).recollisionNumber orientation A + 5 := by
  let records := section15OptionOneDecodedRecords decoder steps
  let targets := (M).section15WeakChargeTargets orientation ((M).section15OptionOneCutRank records) profile
  let exceptions := section15OptionOneDecodeSet decoder ((N).section15OptionOneExceptionalAtoms steps)
  have charged := (M).section15WeakMarks_card_le_five_targets orientation wf.linePathWellFormed
    wf.parentAcyclic allC wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
    ((M).section15OptionOneCutRank records) profile
  have covered : targets.card ≤ (targets \ exceptions).card + exceptions.card :=
    Finset.card_le_card_sdiff_add_card
  have ordinary := data.section15OptionOneWeakGood_ordinary_card_le wf allC full noTwo orientation A
    run done d epsilon profile
  have exceptional := data.section15OptionOne_macro_original_exceptional_card wf allC full noTwo
    orientation A connected nonempty fin steps run done
  dsimp only [records, targets, exceptions] at charged covered
  dsimp only at ordinary exceptional ⊢
  omega

/-- The original constant of (15.7), on actual original weak-good cut
positions; no rounding or modified recollision parameter is used. -/
theorem section15OptionOneWeakGood_source_gain
    (connected : ((M).bondSimpleGraph A).Preconnected) (nonempty : A.Nonempty)
    {fin : UpState N} {steps : List (UpState N × Finset (N).Atom)}
    (run : (N).ToyUpRun (N).initialUpState steps fin) (done : fin.remaining = ∅)
    (d : ℕ) (epsilon : ℝ) (profile : (M).Section15WeakTest orientation A → Bool) :
    let records := section15OptionOneDecodedRecords decoder steps
    (((M).section15WeakMarks orientation profile).card : ℝ) / 10 -
        (M).recollisionNumber orientation A - 1 ≤
      (((M).section15OptionOneWeakGoodIndices d epsilon
        ((M).section15WeakCell orientation d epsilon profile) records).card : ℝ) := by
  have bound := data.section15OptionOneWeakGood_five_bound wf allC full noTwo orientation A
    connected nonempty run done d epsilon profile
  dsimp only at bound ⊢
  have castBound := (Int.cast_le (R := ℝ)).mpr bound
  push_cast at castBound
  have nonneg : 0 ≤ (((M).section15OptionOneWeakGoodIndices d epsilon
      ((M).section15WeakCell orientation d epsilon profile)
      (section15OptionOneDecodedRecords decoder steps)).card : ℝ) := Nat.cast_nonneg _
  linarith

end
end Boltzmann.Molecule.MoleculeData
