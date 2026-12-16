module

public import Boltzmann.Estimates.Prop97PerLeafCoreAdapter
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBBlocksOutput
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordStatement
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordAlgebra
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBBlocksCaseThree
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBOutput
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBRestriction
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBLowerNoWeakExport
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBLowerNoWeak

/-!
# Core companions of the `{33B}` per-leaf chain

Locked arXiv:2408.07818v3, Proposition 9.7 (printed p. 79) and the case of
`Err^1` in the proof of Proposition 6.2, Part 6 (p. 90). Each copied
statement keeps the references of its original: Definition 9.4 (p. 76),
Proposition 9.3(2) with its Case 3 and the lower gaps (9.23) (pp. 78–82),
(9.64)–(9.66) (pp. 87–88), Proposition 12.18, Stage 6 (p. 169) and
Proposition 8.18 with (8.9) (p. 74).

The Section 9.2 per-leaf chain reads a Proposition 9.7 Output only through
its estimate-free core `Proposition97Qualified.PerLeafCore constants input`
(`Prop97PerLeafCoreAdapter`: the word, the legality of its leaves, the leaf
count, the classification and the once-gain ledger); it never reads the
(9.51) estimate. The qualified Output reaches the core through
`Output.toPerLeafCore`, the normalized `F^err` Output through
`Proposition97NormalizedError.Output.toPerLeafCore`, whose estimate keeps the
loss `cStar · rootCard` and so is not a qualified Output.

Every companion below is a literal copy of a main declaration of the `{33B}`
chain, with `(output : Output constants input)` replaced by
`(output : PerLeafCore constants input)`, the same statement, the same proof
(the main lemmas it calls replaced by their companions), in the namespace of
the original, and named by appending `Core`:

* `MixedFixedRootCompositionBlocksOutput` (called by the proofs below):
  `output_elementaryCore`, `output_thirtyThreeB_bothCCore` (these read
  `classified`);
* `MixedFixedRootCompositionThirtyThreeBBlocksOutput`: `output_shapesBCore`,
  `output_target_noTwoCore`, `outputCoSpineBCore`;
* `MixedFixedRootCompositionReorderWordStatement`: `Reorder.Word.targetFullCore`,
  `Reorder.Word.allEdgeCellCore`;
* `MixedFixedRootCompositionReorderWordAlgebra`:
  `Reorder.Word.measurableSet_allEdgeCellCore`,
  `Reorder.Word.allEdgeCell_indicator_const_mulCore`;
* `MixedFixedRootCompositionReorderWord` and
  `MixedFixedRootCompositionReorderWordGraph` (read by the graph-form `{33B}`
  reorder `MixedFixedRootCompositionReorderWordGraphB`):
  `Reorder.Word.leafTest_eqCore`, `Reorder.Word.sourceIntegral_eq_sum_restoredCore`;
* `MixedFixedRootCompositionThirtyThreeBBlocksCaseThree`:
  `case3Pairs_outputCoSpineBCore`;
* `MixedFixedRootCompositionThirtyThreeBOutput`: `output_eq_sum_coSpineBCore`,
  `output_eq_sum_coSpineB_of_thresholdCore`, `ThirtyThreeBSeparatedOnCellCore`,
  `output_eq_sum_coSpineB_of_thirtyThreeBCore`;
* `MixedFixedRootCompositionThirtyThreeBRestriction`:
  `output_thirtyThreeB_pieceShapeCore`, `mem_restriction_of_wordCellTest_ne_zeroCore`,
  `ThirtyThreeBSeparatedOnRestrictionCore`,
  `thirtyThreeBSeparatedOnCell_of_restrictionCore`,
  `output_plus_eq_sum_coSpineB_of_restrictionCore`;
* `MixedFixedRootCompositionThirtyThreeBLowerNoWeakExport`: `LowerNoWeakExportCore`;
* `MixedFixedRootCompositionThirtyThreeBLowerNoWeak`:
  `thirtyThreeBSeparatedOnRestriction_of_lowerNoWeakCore`.

For every copied definition `X`, the bridge `X_eq_core` states
`X output = XCore output.toPerLeafCore` for a qualified Output, by `rfl`
(`outputCoSpineB_eq_core`, `Reorder.Word.allEdgeCell_eq_core`,
`thirtyThreeBSeparatedOnCell_eq_core`, `thirtyThreeBSeparatedOnRestriction_eq_core`,
`lowerNoWeakExport_eq_core`); `lowerNoWeakExport_core` carries
`LowerNoWeakExport output` to `LowerNoWeakExportCore output.toPerLeafCore`.

## Nonclaims

No new mathematics: every statement is its original one with only the type of
`output` changed, and only the fields `word`, `legal` and `classified` of the
core are read. No estimate (9.51), no new hypothesis, no `F^err` assumption
and no signed statement. `ThirtyThreeBSeparatedOnCellCore`,
`ThirtyThreeBSeparatedOnRestrictionCore` and `LowerNoWeakExportCore` are
definitions, not produced here; the bridge from the normalized export to
`LowerNoWeakExportCore` is not in this file.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

noncomputable section

/-! ## Classified components of a core (from `MixedFixedRootCompositionBlocksOutput`) -/

section ClassifiedCore

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818 NonfullFixedCoordinateTransfer
open ActualODeletionPrefixClockBlock
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OperationTree.P818
open scoped ENNReal

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Core companion of `output_elementary`: every component of a classified leaf
output is elementary. -/
theorem output_elementaryCore (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    ∀ X ∈ outputMolecule output.word leaf, X.IsElementary := by
  intro X hX
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hX
  exact elementary_of_classified _ _ (output.classified leaf i X hi)

/-- Core companion of `output_thirtyThreeB_bothC`: every `{33B}` component of a
classified leaf output is C–C. -/
theorem output_thirtyThreeB_bothCCore (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (hX : X ∈ outputMolecule output.word leaf) (hB : X.IsThirtyThreeB) :
    ∃ m n, m ≠ n ∧ X.atoms = {m, n} ∧
      (output.word.target leaf.1).incidence.atomKind m = .C ∧
      (output.word.target leaf.1).incidence.atomKind n = .C := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hX
  exact thirtyThreeB_bothC _ _ (output.classified leaf i X hi) hB

end ClassifiedCore

/-! ## Extended refined co-spines of a core (from `...ThirtyThreeBBlocksOutput`) -/

section CoSpineCore

open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OperationTree.P818
open ThirtyThreeB (CoSpineB)

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Core companion of `output_shapesB`: **the shapes needed by the extended
refinement**, for every leaf of a classified core. -/
theorem output_shapesBCore (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    ∀ X ∈ (leaf.2.run ⟨initialMolecule (output.word.target leaf.1), Set.univ⟩).molecule,
      X.IsElementary ∧ (X.IsThirtyThreeB →
        ∀ a ∈ X.atoms, (output.word.target leaf.1).incidence.atomKind a = .C) := by
  intro X hX
  refine ⟨output_elementaryCore output leaf X hX, fun hB a ha => ?_⟩
  obtain ⟨m, n, _, hatoms, hm, hn⟩ := output_thirtyThreeB_bothCCore output leaf hX hB
  rw [hatoms, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact hm
  · exact hn

/-- Core companion of `output_target_noTwo`. -/
theorem output_target_noTwoCore (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    (output.word.target leaf.1).incidence.NoTwoOvSegments :=
  HardSphere.q1218_actual_prefix_noTwo (output.word.trace leaf.1) noTwo

/-- Core companion of `outputCoSpineB`: **the extended refined co-spine of a
word leaf**, on the target of the leaf's own deletion prefix, built from the
leaf's own run output. -/
def outputCoSpineBCore (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    Σ tree : CutTree (output.word.target leaf.1) (output.word.trace leaf.1).target_wellFormed,
      CoSpineB tree :=
  runCoSpineB (output.word.trace leaf.1).target_wellFormed
    ((output.word.trace leaf.1).target_isFull input.full)
    (output_target_noTwoCore output leaf noTwo) select leaf.2 Set.univ
    (output.legal leaf) (output_shapesBCore output leaf)

/-- `outputCoSpineB` of a qualified Output is the core companion of its core. -/
theorem outputCoSpineB_eq_core (output : Output constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    outputCoSpineB output leaf select noTwo =
      outputCoSpineBCore output.toPerLeafCore leaf select noTwo := rfl

end CoSpineCore

/-! ## Case 3 pairs (from `...ThirtyThreeBBlocksCaseThree`) -/

section CaseThreeCore

open MoleculeData.GeneralCutComponents ActualGeneralFreeFullness ActualProfileCutTree
open ActualProfileCutTree.P818 ActualNativeFreeSpine
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OperationTree.P818
open ThirtyThreeB (CoSpineB TwoSidedLeaf case3Pairs outputAtomPair)
open HardSphere.Proposition97Qualified

attribute [local instance] Classical.propDecidable

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Core companion of `case3Pairs_outputCoSpineB`: every Case 3 pair of the
extended refined co-spine of a word leaf is the atom pair of a `{33B}`
component of the leaf's output molecule. -/
theorem case3Pairs_outputCoSpineBCore (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∀ pair ∈ case3Pairs (outputCoSpineBCore output leaf select noTwo).2,
      ∃ X ∈ outputMolecule output.word leaf, X.IsThirtyThreeB ∧ X.atoms = {pair.1, pair.2} :=
  case3Pairs_runCoSpineB _ _ _ select leaf.2 Set.univ (output.legal leaf)
    (output_shapesBCore output leaf)

end CaseThreeCore

/-! ## The original integral as a sum of co-spine integrals (from `...ThirtyThreeBOutput`) -/

section OutputCore

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818 NonfullFixedCoordinateTransfer
open ActualODeletionPrefixClockBlock ActualNativeFreeSpine
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OperationTree.P818
open ThirtyThreeB
open scoped ENNReal

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Core companion of `output_eq_sum_coSpineB`. -/
theorem output_eq_sum_coSpineBCore (output : PerLeafCore constants input)
    (select : Leaf output.word → ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∃ geometry : ∀ β b, ChoicesB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2,
      (∀ β b, ∃ orientations : OrientationsB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩)
          noTwo).2,
        IncomingWitnessB _ (geometry β b) orientations) ∧
      (0 < epsilon →
      (∀ β b, SmallB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2 d epsilon) →
      ∀ (Q : Definition73RealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞),
        Measurable Q →
      ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (sourcePresentations :
          source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d source.molecule.data.incidence)),
        MeasurableSet event →
        (∀ β b, ∀ state,
          (∀ atom, state ∈ (canonicalFamily (output.word.trace β).target_wellFormed
            atom).definition73RegularContactStateSet epsilon) →
          wordCellTest output.word input.full sourceSchedule sourcePresentations epsilon Q event
            β b state ≠ 0 →
          ∀ pair ∈ case3Pairs (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2,
            SeparatedAt (output.word.target β).incidence d epsilon pair.1 pair.2 state) →
        sourceSchedule.definition73FullRegularAssociatedLIntegral input.full
            source.molecule.wellFormed.linePathWellFormed sourcePresentations epsilon
            (event.indicator Q) =
          ∑ β : Branch output.word.preSplit, ∑ b : Branch (output.word.tree β),
            ∫⁻ theta, coSpineIntegralB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩)
                  noTwo).2 (geometry β b)
                ((output.word.trace β).target_isFull input.full) d epsilon theta
                (wordCellTest output.word input.full sourceSchedule sourcePresentations epsilon Q
                  event β b)
              ∂selectedAngleMeasureB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩)
                noTwo).2 d) := by
  obtain ⟨geometry, incoming, law⟩ := fullRegular_indicator_eq_sum_coSpineB_of_separated
    output.word input.full source.molecule.wellFormed
    (fun β b => outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩) noTwo)
  refine ⟨geometry, incoming, fun hepsilon small => ?_⟩
  exact law input.dimension hepsilon small

/-- Core companion of `output_eq_sum_coSpineB_of_threshold`. -/
theorem output_eq_sum_coSpineB_of_thresholdCore (output : PerLeafCore constants input)
    (select : Leaf output.word → ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∃ geometry : ∀ β b, ChoicesB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2,
      (∀ β b, ∃ orientations : OrientationsB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩)
          noTwo).2,
        IncomingWitnessB _ (geometry β b) orientations) ∧
      (0 < epsilon → epsilon ≤ nonserialThreshold d →
      ∀ (Q : Definition73RealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞),
        Measurable Q →
      ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (sourcePresentations :
          source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d source.molecule.data.incidence)),
        MeasurableSet event →
        (∀ β b, ∀ state,
          (∀ atom, state ∈ (canonicalFamily (output.word.trace β).target_wellFormed
            atom).definition73RegularContactStateSet epsilon) →
          wordCellTest output.word input.full sourceSchedule sourcePresentations epsilon Q event
            β b state ≠ 0 →
          ∀ pair ∈ case3Pairs (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2,
            SeparatedAt (output.word.target β).incidence d epsilon pair.1 pair.2 state) →
        sourceSchedule.definition73FullRegularAssociatedLIntegral input.full
            source.molecule.wellFormed.linePathWellFormed sourcePresentations epsilon
            (event.indicator Q) =
          ∑ β : Branch output.word.preSplit, ∑ b : Branch (output.word.tree β),
            ∫⁻ theta, coSpineIntegralB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩)
                  noTwo).2 (geometry β b)
                ((output.word.trace β).target_isFull input.full) d epsilon theta
                (wordCellTest output.word input.full sourceSchedule sourcePresentations epsilon Q
                  event β b)
              ∂selectedAngleMeasureB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩)
                noTwo).2 d) := by
  obtain ⟨geometry, incoming, law⟩ := output_eq_sum_coSpineBCore output select noTwo
  exact ⟨geometry, incoming, fun hepsilon small =>
    law hepsilon fun β b => smallB_of_le_threshold _ small⟩

/-- Core companion of `ThirtyThreeBSeparatedOnCell`: **(9.23) on the leaf cell
for the `{33B}` components of the word**. -/
def ThirtyThreeBSeparatedOnCellCore (output : PerLeafCore constants input)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (Q : Definition73RealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (event : Set (Definition73RealAssociatedVariables d source.molecule.data.incidence)) : Prop :=
  ∀ (β : Branch output.word.preSplit) (b : Branch (output.word.tree β)) state,
    (∀ atom, state ∈ (canonicalFamily (output.word.trace β).target_wellFormed
      atom).definition73RegularContactStateSet epsilon) →
    wordCellTest output.word input.full sourceSchedule sourcePresentations epsilon Q event
      β b state ≠ 0 →
    ∀ X ∈ outputMolecule output.word ⟨β, b⟩, X.IsThirtyThreeB →
      ∀ x y, X.atoms = {x, y} → SeparatedAt (output.word.target β).incidence d epsilon x y state

/-- `ThirtyThreeBSeparatedOnCell` of a qualified Output is the core companion
of its core. -/
theorem thirtyThreeBSeparatedOnCell_eq_core (output : Output constants input)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (Q : Definition73RealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (event : Set (Definition73RealAssociatedVariables d source.molecule.data.incidence)) :
    ThirtyThreeBSeparatedOnCell output sourceSchedule sourcePresentations Q event =
      ThirtyThreeBSeparatedOnCellCore output.toPerLeafCore sourceSchedule sourcePresentations Q
        event := rfl

/-- Core companion of `output_eq_sum_coSpineB_of_thirtyThreeB`: **the original
integral as a sum of extended refined co-spine integrals, under (9.23) on the
leaf cell for the `{33B}` components of the word.** -/
theorem output_eq_sum_coSpineB_of_thirtyThreeBCore (output : PerLeafCore constants input)
    (select : Leaf output.word → ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∃ geometry : ∀ β b, ChoicesB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2,
      (∀ β b, ∃ orientations : OrientationsB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩)
          noTwo).2,
        IncomingWitnessB _ (geometry β b) orientations) ∧
      (0 < epsilon → epsilon ≤ nonserialThreshold d →
      ∀ (Q : Definition73RealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞),
        Measurable Q →
      ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (sourcePresentations :
          source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d source.molecule.data.incidence)),
        MeasurableSet event →
        ThirtyThreeBSeparatedOnCellCore output sourceSchedule sourcePresentations Q event →
        sourceSchedule.definition73FullRegularAssociatedLIntegral input.full
            source.molecule.wellFormed.linePathWellFormed sourcePresentations epsilon
            (event.indicator Q) =
          ∑ β : Branch output.word.preSplit, ∑ b : Branch (output.word.tree β),
            ∫⁻ theta, coSpineIntegralB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩)
                  noTwo).2 (geometry β b)
                ((output.word.trace β).target_isFull input.full) d epsilon theta
                (wordCellTest output.word input.full sourceSchedule sourcePresentations epsilon Q
                  event β b)
              ∂selectedAngleMeasureB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩)
                noTwo).2 d) := by
  obtain ⟨geometry, incoming, law⟩ := output_eq_sum_coSpineB_of_thresholdCore output select noTwo
  refine ⟨geometry, incoming, fun hepsilon small Q hQ sourceSchedule sourcePresentations event
    hevent separated => law hepsilon small Q hQ sourceSchedule sourcePresentations event hevent ?_⟩
  intro β b state regular nonzero pair member
  obtain ⟨X, hX, hB, atoms⟩ := case3Pairs_outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩) noTwo
    pair member
  exact separated β b state regular nonzero X hX hB pair.1 pair.2 atoms

end OutputCore

/-! ## (9.23) on GAIN's goodness restriction (from `...ThirtyThreeBRestriction`) -/

section RestrictionCore

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818 ActualNativeFreeSpine
open NonfullFixedCoordinateTransfer ActualODeletionPrefixClockBlock
open ActualODeletionContactReconstruction
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OperationTree.P818
open ThirtyThreeB
open scoped ENNReal

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Core companion of `output_thirtyThreeB_pieceShape`: **every `{33B}`
component of a leaf output is a `{33B}` piece of the leaf target**, at its
chronological position. -/
theorem output_thirtyThreeB_pieceShapeCore (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {X : (output.word.target leaf.1).incidence.CutComponent}
    (hX : X ∈ outputMolecule output.word leaf) (hB : X.IsThirtyThreeB) :
    ∃ S, (output.word.target leaf.1).incidence.PieceIsThirtyThreeB S X.atoms := by
  have twf := (output.word.trace leaf.1).target_wellFormed
  have full := (output.word.trace leaf.1).target_isFull input.full
  have valid := (chronoValidB_refinePlan_run twf.linePathWellFormed twf.parentAcyclic
    ((output.word.target leaf.1).incidence.isRegular_of_isFull full) (fun _ => false) leaf.2
    Set.univ (output.legal leaf) (output_shapesBCore output leaf)).1
  obtain ⟨j, hj⟩ := mem_refinePlanFromB_of_thirtyThreeB (fun _ => false) 0 _ X hX hB
  obtain ⟨S, hS⟩ := exists_valid_of_chronoValidB ∅ _ valid _ hj
  obtain ⟨_, _, _, _, shape, _, _⟩ := hS
  exact ⟨S, shape⟩

/-- Core companion of `mem_restriction_of_wordCellTest_ne_zero`: **a target
state at which the leaf's cell test of the regular PLUS observable does not
vanish lies in GAIN's goodness restriction of the leaf.** -/
theorem mem_restriction_of_wordCellTest_ne_zeroCore (output : PerLeafCore constants input)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (β : Branch output.word.preSplit) (b : Branch (output.word.tree β))
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target β).incidence)
    (nonzero : wordCellTest output.word input.full sourceSchedule sourcePresentations epsilon
      (plusTest input) (plusRegularSet input) β b state ≠ 0) :
    state ∈ (goodnessContext input output.word ⟨β, b⟩).restriction := by
  have hQ : Measurable (fun s => (Branch.cells β ∩ plusRegularSet input).indicator (plusTest input)
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm s)) :=
    ((measurable_plusTest input).indicator
      ((Branch.measurableSet_cells output.word.preSplit_certified β).inter
        (measurableSet_plusRegularSet input))).comp
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm.measurable
  have restored := Reorder.restoredObservable_eq_indicator (output.word.trace β) sourceSchedule
    sourcePresentations epsilon _ hQ
  unfold wordCellTest at nonzero
  obtain ⟨inCell, restoredNe⟩ := Set.indicator_apply_ne_zero.mp nonzero
  simp only [Function.mem_support, MeasurableEquiv.symm_apply_apply] at restoredNe
  rw [restored] at restoredNe
  obtain ⟨_, valueNe⟩ := Set.indicator_apply_ne_zero.mp restoredNe
  simp only [Function.mem_support] at valueNe
  obtain ⟨⟨inβ, regular⟩, plusNe⟩ := Set.indicator_apply_ne_zero.mp valueNe
  rw [Function.mem_support] at plusNe
  set original := (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm
    (prefixContactExpansion (output.word.trace β) sourcePresentations epsilon state) with hOriginal
  have magnitude : input.originalPlusQ original ≠ 0 := by
    intro zero
    apply plusNe
    simp only [plusTest, zero, ENNReal.ofReal_zero]
  have stage : stageMap (output.word.trace β) input.full original =
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        ((output.word.trace β).target_isFull input.full)).symm state := by
    change (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        ((output.word.trace β).target_isFull input.full)).symm
      ((output.word.trace β).stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full original)) = _
    rw [hOriginal, MeasurableEquiv.apply_symm_apply, stateTransport_prefixContactExpansion]
  have cell : (nonfullFixedCoordinateMeasurableEquiv state).1 =
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        ((output.word.trace β).target_isFull input.full)).symm state := rfl
  refine ⟨stageMap (output.word.trace β) input.full original,
    ⟨original, ⟨⟨magnitude, regular⟩, inβ, ?_⟩, rfl⟩, ?_⟩
  · change stageMap (output.word.trace β) input.full original ∈ Branch.cells b
    rw [stage, ← cell]
    exact inCell
  · change definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      ((output.word.trace β).target_isFull input.full)
        (stageMap (output.word.trace β) input.full original) = state
    rw [stage, MeasurableEquiv.apply_symm_apply]

/-- Core companion of `ThirtyThreeBSeparatedOnRestriction`: **(9.23) on GAIN's
goodness restriction for the `{33B}` components**. -/
def ThirtyThreeBSeparatedOnRestrictionCore (output : PerLeafCore constants input) : Prop :=
  ∀ leaf : Leaf output.word, ∀ state ∈ (goodnessContext input output.word leaf).restriction,
    ∀ X ∈ outputMolecule output.word leaf, X.IsThirtyThreeB →
      ∀ x y, X.atoms = {x, y} →
        SeparatedAt (output.word.target leaf.1).incidence d epsilon x y state

/-- `ThirtyThreeBSeparatedOnRestriction` of a qualified Output is the core
companion of its core. -/
theorem thirtyThreeBSeparatedOnRestriction_eq_core (output : Output constants input) :
    ThirtyThreeBSeparatedOnRestriction output =
      ThirtyThreeBSeparatedOnRestrictionCore output.toPerLeafCore := rfl

/-- Core companion of `thirtyThreeBSeparatedOnCell_of_restriction`. -/
theorem thirtyThreeBSeparatedOnCell_of_restrictionCore (output : PerLeafCore constants input)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (separated : ThirtyThreeBSeparatedOnRestrictionCore output) :
    ThirtyThreeBSeparatedOnCellCore output sourceSchedule sourcePresentations (plusTest input)
      (plusRegularSet input) := by
  intro β b state _ nonzero X hX hB x y atoms
  exact separated ⟨β, b⟩ state
    (mem_restriction_of_wordCellTest_ne_zeroCore output sourceSchedule sourcePresentations β b
      state nonzero) X hX hB x y atoms

/-- Core companion of `output_plus_eq_sum_coSpineB_of_restriction`: **the
actual qualified PLUS integral as a sum of extended refined co-spine
integrals of the SAME observable, under (9.23) on GAIN's goodness restriction
for the `{33B}` components.** -/
theorem output_plus_eq_sum_coSpineB_of_restrictionCore (output : PerLeafCore constants input)
    (select : Leaf output.word → ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∃ geometry : ∀ β b, ChoicesB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2,
      (∀ β b, ∃ orientations : OrientationsB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩)
          noTwo).2,
        IncomingWitnessB _ (geometry β b) orientations) ∧
      (0 < epsilon → epsilon ≤ nonserialThreshold d →
        ThirtyThreeBSeparatedOnRestrictionCore output →
      ∀ sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization,
        sourceSchedule.definition73FullRegularAssociatedLIntegral input.full
            source.molecule.wellFormed.linePathWellFormed input.presentations epsilon
            (plusTest input) =
          ∑ β : Branch output.word.preSplit, ∑ b : Branch (output.word.tree β),
            ∫⁻ theta, coSpineIntegralB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩)
                  noTwo).2 (geometry β b)
                ((output.word.trace β).target_isFull input.full) d epsilon theta
                (wordCellTest output.word input.full sourceSchedule input.presentations epsilon
                  (plusTest input) (plusRegularSet input) β b)
              ∂selectedAngleMeasureB (outputCoSpineBCore output ⟨β, b⟩ (select ⟨β, b⟩)
                noTwo).2 d) := by
  obtain ⟨geometry, incoming, law⟩ :=
    output_eq_sum_coSpineB_of_thirtyThreeBCore output select noTwo
  refine ⟨geometry, incoming, fun hepsilon small separated sourceSchedule => ?_⟩
  rw [← fullRegular_plusRegularSet_indicator input sourceSchedule (plusTest input)]
  exact law hepsilon small (plusTest input) (measurable_plusTest input) sourceSchedule
    input.presentations (plusRegularSet input) (measurableSet_plusRegularSet input)
    (thirtyThreeBSeparatedOnCell_of_restrictionCore output sourceSchedule input.presentations
      separated)

end RestrictionCore

end

/-! ## No weak degeneracy on the lower carrier (from `...ThirtyThreeBLowerNoWeakExport`) -/

section LowerNoWeakExportCoreSection

open HardSphere.Proposition97Qualified

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Core companion of `LowerNoWeakExport`: **no weak degeneracy on the lower
carrier** of every `{33B}` component of every leaf output, at every state of
the leaf's goodness restriction, for the splitting data read from that
state. -/
def LowerNoWeakExportCore (output : PerLeafCore constants input) : Prop :=
  ∀ leaf : Leaf output.word, ∀ X ∈ outputMolecule output.word leaf, X.IsThirtyThreeB →
    ∀ state ∈ (goodnessContext input output.word leaf).restriction,
      ∃ L : Finset (output.word.target leaf.1).incidence.Atom, X.atoms ⊆ L ∧
        ∃ D : (output.word.target leaf.1).incidence.SplittingData d,
          D.eps = epsilon ∧ (∀ e, D.v e = (state.1 e).2) ∧ D.t = state.2 ∧
            (output.word.target leaf.1).incidence.definition1216WeakDegeneracyCount D L = 0

/-- `LowerNoWeakExport` of a qualified Output is the core companion of its core. -/
theorem lowerNoWeakExport_eq_core (output : Output constants input) :
    LowerNoWeakExport output = LowerNoWeakExportCore output.toPerLeafCore := rfl

/-- The export of a qualified Output is the core export of its core. -/
theorem lowerNoWeakExport_core (output : Output constants input)
    (h : LowerNoWeakExport output) : LowerNoWeakExportCore output.toPerLeafCore := h

end LowerNoWeakExportCoreSection

noncomputable section

/-! ## (9.23) from no weak degeneracy on the lower carrier (from `...ThirtyThreeBLowerNoWeak`) -/

section LowerNoWeakCore

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818 ActualNativeFreeSpine
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OperationTree.P818
open ThirtyThreeB
open scoped ENNReal

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Core companion of `thirtyThreeBSeparatedOnRestriction_of_lowerNoWeak`:
**the export gives (9.23) on the goodness restriction**, through HUB's
`lower_thirtyThreeB_all_incident_gaps` on the leaf target. -/
theorem thirtyThreeBSeparatedOnRestriction_of_lowerNoWeakCore
    (output : PerLeafCore constants input)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (lowerNoWeak : LowerNoWeakExportCore output) :
    ThirtyThreeBSeparatedOnRestrictionCore output := by
  intro leaf state member X hX hB x y atoms
  obtain ⟨L, inside, D, hEps, hVelocity, hTime, count⟩ := lowerNoWeak leaf X hX hB state member
  obtain ⟨S, shape⟩ := output_thirtyThreeB_pieceShapeCore output leaf hX hB
  have twf := (output.word.trace leaf.1).target_wellFormed
  have regular := (output.word.target leaf.1).incidence.isRegular_of_isFull
    ((output.word.trace leaf.1).target_isFull input.full)
  obtain ⟨_, velocity, first, second, different, carrier, clock⟩ :=
    Boltzmann.Estimates.Section92ThirtyThreeBAnalysisDispatch.lower_thirtyThreeB_all_incident_gaps
      twf.linePathWellFormed twf.parentAcyclic regular (output_target_noTwoCore output leaf noTwo)
      D count inside shape
  have threshold : D.epsUpsilon = epsilon ^ RawIncidence.upsilon d :=
    congrArg (fun scale : ℝ => scale ^ RawIncidence.upsilon d) hEps
  rw [threshold, hTime] at clock
  have pair : ({x, y} : Finset (output.word.target leaf.1).incidence.Atom) =
      {first, second} := atoms.symm.trans carrier
  have xIn : x = first ∨ x = second := by
    have mem : x ∈ ({first, second} : Finset (output.word.target leaf.1).incidence.Atom) := by
      rw [← pair]; exact Finset.mem_insert_self x {y}
    simpa only [Finset.mem_insert, Finset.mem_singleton] using mem
  have yIn : y = first ∨ y = second := by
    have mem : y ∈ ({first, second} : Finset (output.word.target leaf.1).incidence.Atom) := by
      rw [← pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using mem
  have firstIn : first = x ∨ first = y := by
    have mem : first ∈ ({x, y} : Finset (output.word.target leaf.1).incidence.Atom) := by
      rw [pair]; exact Finset.mem_insert_self first {second}
    simpa only [Finset.mem_insert, Finset.mem_singleton] using mem
  have secondIn : second = x ∨ second = y := by
    have mem : second ∈ ({x, y} : Finset (output.word.target leaf.1).incidence.Atom) := by
      rw [pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self second)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using mem
  refine ⟨?_, ?_⟩
  · rcases xIn with hx | hx <;> rcases yIn with hy | hy
    · exact absurd (secondIn.elim (fun h => h.trans hx) (fun h => h.trans hy)) (Ne.symm different)
    · rw [hx, hy]; exact clock.le
    · rw [hx, hy, abs_sub_comm]; exact clock.le
    · exact absurd (firstIn.elim (fun h => h.trans hx) (fun h => h.trans hy)) different
  · intro atom which edge edge' distinct incident incident'
    have inX : atom ∈ X.atoms := by
      rw [atoms]
      rcases which with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have gap := velocity atom inX edge edge' distinct incident incident'
    rw [threshold, hVelocity, hVelocity, dist_eq_norm] at gap
    exact gap.le

end LowerNoWeakCore

end

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks

namespace Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word

noncomputable section

/-! ## The leaf's original cell (from `MixedFixedRootCompositionReorderWordStatement`) -/

section StatementCore

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualODeletionPrefixClockBlock
open scoped ENNReal BigOperators

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Core companion of `targetFull`. -/
theorem targetFullCore (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    (output.word.target leaf.1).IsFull :=
  (output.word.trace leaf.1).target_isFull input.full

/-- Core companion of `allEdgeCell`: the leaf's original cell on the source
all-edge carrier. -/
def allEdgeCellCore (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm ⁻¹'
    originalCell input output.word leaf

/-- `allEdgeCell` of a qualified Output is the core companion of its core. -/
theorem allEdgeCell_eq_core (output : Output constants input) (leaf : Leaf output.word) :
    allEdgeCell output leaf = allEdgeCellCore output.toPerLeafCore leaf := rfl

end StatementCore

/-! ## Cell algebra (from `MixedFixedRootCompositionReorderWordAlgebra`) -/

section AlgebraCore

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818 ActualODeletionPrefixClockBlock
open ActualNormalThreeAngularChart ActualODeletionContactReconstruction
open scoped ENNReal BigOperators

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Core companion of `measurableSet_allEdgeCell`. -/
theorem measurableSet_allEdgeCellCore (output : PerLeafCore constants input)
    (leaf : Leaf output.word) :
    MeasurableSet (allEdgeCellCore (d := d) output leaf) :=
  (measurableSet_originalCell input output.word leaf).preimage
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm.measurable

/-- Core companion of `allEdgeCell_indicator_const_mul`: the cell restriction
commutes with a constant factor. -/
theorem allEdgeCell_indicator_const_mulCore (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (c : ℝ≥0∞)
    (F : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞) :
    (allEdgeCellCore output leaf).indicator (fun state => c * F state) =
      fun state => c * (allEdgeCellCore output leaf).indicator F state := by
  funext state
  by_cases member : state ∈ allEdgeCellCore output leaf
  · rw [Set.indicator_of_mem member, Set.indicator_of_mem member]
  · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member, mul_zero]

end AlgebraCore

/-! ## The leaf test (from `MixedFixedRootCompositionReorderWord`) -/

section WordCore

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818 ActualODeletionPrefixClockBlock
open ActualODeletionContactReconstruction NonfullFixedCoordinateTransfer
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818
open scoped ENNReal BigOperators

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Core companion of `leafTest_eq`: the leaf test of the refined co-spine
identity, read as the leaf pairing's test: target cell outside, pulled-back
original cell inside. -/
theorem leafTest_eqCore (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) (c : ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) :
    c * {joint : Definition73RealAssociatedVariables d (output.word.target leaf.1).incidence ×
          Definition73FixedPhaseConfiguration d (output.word.target leaf.1).incidence |
          joint.1 ∈ Branch.cells leaf.2}.indicator
        (fun joint => restoredObservable (output.word.trace leaf.1) sourceSchedule
          sourcePresentations epsilon
          (fun s => (Branch.cells leaf.1 ∩ Set.univ).indicator
            (fun real => Q (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
              input.full real))
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm s))
          ((nonfullFixedCoordinateMeasurableEquiv (d := d)
            (M := (output.word.target leaf.1).incidence)).symm joint))
        (nonfullFixedCoordinateMeasurableEquiv state) =
      restoredObservable (output.word.trace leaf.1) sourceSchedule sourcePresentations epsilon
        ((allEdgeCellCore output leaf).indicator (fun s => c * Q s)) state := by
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) input.full
  let trace := output.word.trace leaf.1
  have hcell : MeasurableSet (Branch.cells leaf.2) :=
    Branch.measurableSet_cells (output.word.tree_certified leaf.1) leaf.2
  have hevent : MeasurableSet (Branch.cells leaf.1) :=
    Branch.measurableSet_cells output.word.preSplit_certified leaf.1
  have hf : Measurable (fun real => c * Q (chart real)) :=
    measurable_const.mul (hQ.comp chart.measurable)
  have hreal : Measurable (fun real => Q (chart real)) := hQ.comp chart.measurable
  -- The leaf cell, read on the source all-edge carrier.
  have inner : (allEdgeCellCore output leaf).indicator (fun s => c * Q s) =
      fun s => (pullbackCell trace input.full (Branch.cells leaf.2) ∩ Branch.cells leaf.1).indicator
        (fun real => c * Q (chart real)) (chart.symm s) := by
    funext s
    have back : chart (chart.symm s) = s := chart.apply_symm_apply s
    by_cases member : chart.symm s ∈ originalCell input output.word leaf
    · have member' : chart.symm s ∈ pullbackCell trace input.full (Branch.cells leaf.2) ∩
          Branch.cells leaf.1 := by
        rw [Set.inter_comm]
        exact member
      have memberCell : s ∈ allEdgeCellCore output leaf := member
      rw [Set.indicator_of_mem memberCell, Set.indicator_of_mem member', back]
    · have member' : chart.symm s ∉ pullbackCell trace input.full (Branch.cells leaf.2) ∩
          Branch.cells leaf.1 := by
        rw [Set.inter_comm]
        exact member
      have memberCell : s ∉ allEdgeCellCore output leaf := member
      rw [Set.indicator_of_notMem memberCell, Set.indicator_of_notMem member']
  rw [inner, restoredObservable_indicator_pullbackCell trace input.full sourceSchedule
    sourcePresentations epsilon (Branch.cells leaf.2) hcell (Branch.cells leaf.1) hevent _ hf]
  have scalar : (fun s => (Branch.cells leaf.1).indicator (fun real => c * Q (chart real))
      (chart.symm s)) = fun s => c * (Branch.cells leaf.1).indicator
        (fun real => Q (chart real)) (chart.symm s) := by
    funext s
    by_cases member : chart.symm s ∈ Branch.cells leaf.1
    · rw [Set.indicator_of_mem member, Set.indicator_of_mem member]
    · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member, mul_zero]
  rw [scalar, restoredObservable_const_mul trace sourceSchedule sourcePresentations epsilon c
    (fun s => (Branch.cells leaf.1).indicator (fun real => Q (chart real)) (chart.symm s))
    ((hreal.indicator hevent).comp chart.symm.measurable), Set.inter_univ]
  by_cases member : (nonfullFixedCoordinateMeasurableEquiv (d := d)
      (M := (output.word.target leaf.1).incidence) state).1 ∈ Branch.cells leaf.2
  · have memberJoint : nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (output.word.target leaf.1).incidence) state ∈
        {joint : Definition73RealAssociatedVariables d (output.word.target leaf.1).incidence ×
          Definition73FixedPhaseConfiguration d (output.word.target leaf.1).incidence |
          joint.1 ∈ Branch.cells leaf.2} := member
    have memberTarget : state ∈ (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (trace.target_isFull input.full)).symm ⁻¹' Branch.cells leaf.2 := member
    rw [Set.indicator_of_mem memberJoint, Set.indicator_of_mem memberTarget,
      MeasurableEquiv.symm_apply_apply]
  · have memberJoint : nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (output.word.target leaf.1).incidence) state ∉
        {joint : Definition73RealAssociatedVariables d (output.word.target leaf.1).incidence ×
          Definition73FixedPhaseConfiguration d (output.word.target leaf.1).incidence |
          joint.1 ∈ Branch.cells leaf.2} := member
    have memberTarget : state ∉ (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (trace.target_isFull input.full)).symm ⁻¹' Branch.cells leaf.2 := member
    rw [Set.indicator_of_notMem memberJoint, Set.indicator_of_notMem memberTarget, mul_zero]

end WordCore

/-! ## The original integral over the leaves (from `MixedFixedRootCompositionReorderWordGraph`) -/

section GraphCore

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818 ActualODeletionPrefixClockBlock
open ActualNativeFreeSpine ActualNormalThreeAngularChart
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818
open scoped ENNReal BigOperators

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Core companion of `sourceIntegral_eq_sum_restored`: **the original integral
as the sum of the leaves' restored target integrals.** -/
theorem sourceIntegral_eq_sum_restoredCore (output : PerLeafCore constants input)
    (hepsilon : 0 < epsilon)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        epsilon) *
        (∫⁻ state, Q state
          ∂sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon) =
      ∑ leaf : Leaf output.word,
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (output.word.target leaf.1).incidence epsilon) *
          ∫⁻ state, restoredObservable (output.word.trace leaf.1) sourceSchedule
              sourcePresentations epsilon ((allEdgeCellCore output leaf).indicator Q) state
            ∂actualSource (output.word.target leaf.1) (output.word.trace leaf.1).target_wellFormed
              d epsilon := by
  obtain ⟨geometry, -, law⟩ := Blocks.fullRegular_indicator_eq_sum_coSpine output.word
    input.full source.molecule.wellFormed (fun β _ => ⟨.leaf _ _, .leaf _ _⟩)
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) input.dimension
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) input.full
  have hreal : Measurable (fun real => Q (chart real)) := hQ.comp chart.measurable
  have identity := law hd hepsilon (fun real => Q (chart real)) hreal sourceSchedule
    sourcePresentations Set.univ MeasurableSet.univ
  have lhs : sourceSchedule.definition73FullRegularAssociatedLIntegral input.full
      source.molecule.wellFormed.linePathWellFormed sourcePresentations epsilon
      (Set.univ.indicator (fun real => Q (chart real))) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        epsilon) *
        ∫⁻ state, Q state
          ∂sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon := by
    rw [Set.indicator_univ]
    unfold Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
    rw [← sourceSchedule.definition73FullRegularAssociatedMeasure_map_allEdge input.full
        source.molecule.wellFormed.linePathWellFormed sourcePresentations epsilon,
      lintegral_map hQ chart.measurable]
  rw [← lhs, identity, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun b _ => ?_
  refine (lintegral_dirac PUnit.unit _).trans ?_
  refine congrArg (fun value => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
    (output.word.target β).incidence epsilon) * value) ?_
  apply lintegral_congr
  intro state
  have key := leafTest_eqCore output ⟨β, b⟩ sourceSchedule sourcePresentations Q hQ 1 state
  simp only [one_mul] at key
  exact key

end GraphCore

end

end Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word
