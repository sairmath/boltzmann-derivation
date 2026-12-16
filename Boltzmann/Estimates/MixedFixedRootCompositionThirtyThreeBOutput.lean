module

public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBBlocksCaseThree
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBWord

/-!
# A qualified output's original integral as a sum of extended co-spine integrals

Locked arXiv:2408.07818v3, Definition 9.4 (printed p. 76), Proposition 9.7
and (9.51) (p. 79), Proposition 9.3(2) with all its cases (pp. 78–82) and the
lower gaps (9.23), and Proposition 8.18 with (8.9) (p. 74).

`output_eq_sum_coSpineB`: for a produced `Proposition97Qualified.Output`
(GAIN's frozen interface, not rewritten) of a source without two atoms joined
by two ov-segments (the qualified sources' `SourceQualification.noTwoOvSegments`),
the normalized original integral of `event.indicator Q`, for EVERY measurable
nonnegative `Q` (in particular the qualified PLUS magnitude with its one
gain), equals the double sum over the word's leaves of the extended refined
co-spine integrals (`outputCoSpineB`: every `{33B}` component of the leaf's
run output is ONE `{33B}` node) of the same restricted original `Q`. There is
no `{33B}` hypothesis. The only analytic conditions are those of the printed
Case 3 of Proposition 9.3(2), and only at Case 3 `{33B}` leaves:
`ε ≤ nonserialThreshold d` (`SmallB`) and (9.23) on the leaf cell (every
regular target state at which the restricted test does not vanish separates
the two atoms of every Case 3 leaf, `SeparatedAt`).

`output_eq_sum_coSpineB_of_thirtyThreeB`: the same identity with (9.23) on the
leaf cell stated for the `{33B}` components of the leaf's run output
(`outputMolecule`), the form produced upstream; every Case 3 leaf of the
refined co-spine is such a component (`case3Pairs_outputCoSpineB`).

Intended producer of (9.23) on the leaf cell (not available in this file):
GAIN's export "no weak degeneracy on the lower carrier" for the `{33B}`
components of the word (printed p. 169: the `{33B}` pieces lie in `M_D`, which
has no weakly degenerate atom or atom pair) → HUB's
`Section92ThirtyThreeBAnalysisDispatch.lower_thirtyThreeB_all_incident_gaps`
→ (9.23) on the leaf cell.

## Nonclaims

No estimate (9.51) is used or produced; the gain factor and the
classification are not read by the identity. No signed statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818 NonfullFixedCoordinateTransfer
open ActualODeletionPrefixClockBlock ActualNativeFreeSpine
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OperationTree.P818
open ThirtyThreeB
open scoped ENNReal

noncomputable section

section Output

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The original integral of a qualified output as a sum of extended
refined co-spine integrals**, covering every `{33B}` component. -/
theorem output_eq_sum_coSpineB (output : Output constants input)
    (select : Leaf output.word → ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∃ geometry : ∀ β b, ChoicesB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2,
      (∀ β b, ∃ orientations : OrientationsB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩)
          noTwo).2,
        IncomingWitnessB _ (geometry β b) orientations) ∧
      (0 < epsilon →
      (∀ β b, SmallB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2 d epsilon) →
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
          ∀ pair ∈ case3Pairs (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2,
            SeparatedAt (output.word.target β).incidence d epsilon pair.1 pair.2 state) →
        sourceSchedule.definition73FullRegularAssociatedLIntegral input.full
            source.molecule.wellFormed.linePathWellFormed sourcePresentations epsilon
            (event.indicator Q) =
          ∑ β : Branch output.word.preSplit, ∑ b : Branch (output.word.tree β),
            ∫⁻ theta, coSpineIntegralB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩)
                  noTwo).2 (geometry β b)
                ((output.word.trace β).target_isFull input.full) d epsilon theta
                (wordCellTest output.word input.full sourceSchedule sourcePresentations epsilon Q
                  event β b)
              ∂selectedAngleMeasureB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2 d) := by
  obtain ⟨geometry, incoming, law⟩ := fullRegular_indicator_eq_sum_coSpineB_of_separated
    output.word input.full source.molecule.wellFormed
    (fun β b => outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo)
  refine ⟨geometry, incoming, fun hepsilon small => ?_⟩
  exact law input.dimension hepsilon small

/-- The same identity below the single dimension-only threshold. -/
theorem output_eq_sum_coSpineB_of_threshold (output : Output constants input)
    (select : Leaf output.word → ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∃ geometry : ∀ β b, ChoicesB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2,
      (∀ β b, ∃ orientations : OrientationsB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩)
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
          ∀ pair ∈ case3Pairs (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2,
            SeparatedAt (output.word.target β).incidence d epsilon pair.1 pair.2 state) →
        sourceSchedule.definition73FullRegularAssociatedLIntegral input.full
            source.molecule.wellFormed.linePathWellFormed sourcePresentations epsilon
            (event.indicator Q) =
          ∑ β : Branch output.word.preSplit, ∑ b : Branch (output.word.tree β),
            ∫⁻ theta, coSpineIntegralB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩)
                  noTwo).2 (geometry β b)
                ((output.word.trace β).target_isFull input.full) d epsilon theta
                (wordCellTest output.word input.full sourceSchedule sourcePresentations epsilon Q
                  event β b)
              ∂selectedAngleMeasureB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2 d) := by
  obtain ⟨geometry, incoming, law⟩ := output_eq_sum_coSpineB output select noTwo
  exact ⟨geometry, incoming, fun hepsilon small =>
    law hepsilon fun β b => smallB_of_le_threshold _ small⟩

/-- **(9.23) on the leaf cell for the `{33B}` components of the word**: at
every regular target state at which the restricted test does not vanish, the
two atoms of every `{33B}` component of the leaf's run output are separated. -/
def ThirtyThreeBSeparatedOnCell (output : Output constants input)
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

/-- **The original integral of a qualified output as a sum of extended
refined co-spine integrals, under (9.23) on the leaf cell for the `{33B}`
components of the word.** -/
theorem output_eq_sum_coSpineB_of_thirtyThreeB (output : Output constants input)
    (select : Leaf output.word → ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∃ geometry : ∀ β b, ChoicesB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2,
      (∀ β b, ∃ orientations : OrientationsB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩)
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
        ThirtyThreeBSeparatedOnCell output sourceSchedule sourcePresentations Q event →
        sourceSchedule.definition73FullRegularAssociatedLIntegral input.full
            source.molecule.wellFormed.linePathWellFormed sourcePresentations epsilon
            (event.indicator Q) =
          ∑ β : Branch output.word.preSplit, ∑ b : Branch (output.word.tree β),
            ∫⁻ theta, coSpineIntegralB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩)
                  noTwo).2 (geometry β b)
                ((output.word.trace β).target_isFull input.full) d epsilon theta
                (wordCellTest output.word input.full sourceSchedule sourcePresentations epsilon Q
                  event β b)
              ∂selectedAngleMeasureB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2 d) := by
  obtain ⟨geometry, incoming, law⟩ := output_eq_sum_coSpineB_of_threshold output select noTwo
  refine ⟨geometry, incoming, fun hepsilon small Q hQ sourceSchedule sourcePresentations event
    hevent separated => law hepsilon small Q hQ sourceSchedule sourcePresentations event hevent ?_⟩
  intro β b state regular nonzero pair member
  obtain ⟨X, hX, hB, atoms⟩ := case3Pairs_outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo
    pair member
  exact separated β b state regular nonzero X hX hB pair.1 pair.2 atoms

end Output

end

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks
