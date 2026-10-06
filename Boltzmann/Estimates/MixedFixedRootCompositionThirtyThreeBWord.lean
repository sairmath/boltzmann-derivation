module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBLaws
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSeparation
public import Boltzmann.Molecule.MixedFixedRootCompositionBlocks

/-!
# A legal word's original integral as a sum of extended co-spine integrals

Locked arXiv:2408.07818v3, Proposition 8.18 and (8.9) (printed p. 74),
Definitions 8.3, 8.10, 8.11 and 8.16, Remark 8.17, the proof of
Proposition 9.3 (p. 78) and Proposition 9.3(2) (pp. 78–82).

`fullRegular_indicator_eq_sum_coSpineB` is the identity of
`Blocks.fullRegular_indicator_eq_sum_coSpine` for EVERY family of extended
co-spines (with `{33B}` leaves of every case) on the word's branch targets:
for every measurable nonnegative `Q` on the original source, the normalized
original integral of `event.indicator Q` equals the sum, over the word's two
branch levels, of the extended co-spine integrals of the same
branch-restricted original `Q`, read through the word's own deletion prefix
and the branch cell. It holds in every dimension at least two, for every
positive epsilon below the Case 3 thresholds (`SmallB`; none without Case 3
leaves), under the hypothesis that the (9.23) restriction factor of each
co-spine is invisible on its branch cell (`RestrictionInvisible`: automatic
without Case 3 leaves). The `{33B}` one-step laws are proved
(`thirtyThreeBStepLaw_all`); no producer obligation remains.

`fullRegular_indicator_eq_sum_coSpineB_of_separated`: the same identity under
(9.23) on the leaf cell, i.e. for every regular target state at which the
branch-restricted test does not vanish, every Case 3 leaf's two atoms
(`case3Pairs`) are separated in the sense of (9.23) (`SeparatedAt`). This is
an explicit hypothesis ONLY at Case 3 `{33B}` leaves; its intended producer is
GAIN's export "no weak degeneracy on the lower carrier" for the `{33B}`
components of the word (printed p. 169: they lie in `M_D`, which has no weakly
degenerate atom or atom pair) → HUB's
`Section92ThirtyThreeBAnalysisDispatch.lower_thirtyThreeB_all_incident_gaps`
→ (9.23) on the leaf cell.

## Nonclaims

No estimate, no signed statement; the `{33B}` step laws are an explicit
named argument here, produced in a separate file.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory
open MoleculeData.GeneralCutComponents ActualGeneralFreeFullness ActualProfileCutTree
open ActualProfileCutTree.P818 ActualNativeFreeSpine
open NonfullFixedCoordinateTransfer ActualODeletionPrefixClockBlock
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OperationTree.P818
open Blocks
open scoped ENNReal

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-- An extended co-spine on some actual cut tree of a molecule. -/
abbrev CoSpineBOn (data : MoleculeData) (wf : data.WellFormed) :=
  Σ tree : CutTree data wf, CoSpineB tree

variable {d : ℕ}

/-- The branch-restricted original test of a legal word, read on a branch
target through the branch's own deletion prefix and the branch cell. -/
def wordCellTest {source : MoleculeData} (w : LegalWord source d) (hfull : source.IsFull)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (β : Branch w.preSplit) (b : Branch (w.tree β))
    (state : Definition73AllEdgeRealAssociatedVariables d (w.target β).incidence) : ℝ≥0∞ :=
  {input : Definition73RealAssociatedVariables d (w.target β).incidence ×
      Definition73FixedPhaseConfiguration d (w.target β).incidence |
      input.1 ∈ Branch.cells b}.indicator
    (fun input => restoredObservable (w.trace β) sourceSchedule sourcePresentations epsilon
      (fun s => (Branch.cells β ∩ event).indicator Q
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm s))
      ((nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (w.target β).incidence)).symm input))
    (nonfullFixedCoordinateMeasurableEquiv state)

/-- **The Case 3 restriction is invisible on the cell**: integrating the
cell test against the target source with or without the (9.23) restriction
factor of the co-spine gives the same value. -/
def RestrictionInvisible {target : MoleculeData} (twf : target.WellFormed)
    {tree : CutTree target twf} (spine : CoSpineB tree) (epsilon : ℝ)
    (test : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞) : Prop :=
  ∫⁻ state, test state * restrictionB spine d epsilon state ∂actualSource target twf d epsilon =
    ∫⁻ state, test state ∂actualSource target twf d epsilon

/-- (9.23) on the cell makes the restriction invisible. -/
theorem restrictionInvisible_of_separated {target : MoleculeData} (twf : target.WellFormed)
    (full : target.IsFull) {tree : CutTree target twf} (spine : CoSpineB tree) (epsilon : ℝ)
    (test : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞)
    (separated : ∀ state,
      (∀ atom, state ∈ (canonicalFamily twf atom).definition73RegularContactStateSet epsilon) →
      test state ≠ 0 → ∀ pair ∈ case3Pairs spine,
        SeparatedAt target.incidence d epsilon pair.1 pair.2 state) :
    RestrictionInvisible twf spine epsilon test :=
  lintegral_mul_restrictionB_of_separated spine full d epsilon test separated

theorem restrictionInvisible_of_serialOnly {target : MoleculeData} (twf : target.WellFormed)
    {tree : CutTree target twf} (spine : CoSpineB tree) (serialOnly : SerialOnly spine)
    (epsilon : ℝ) (test : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞) :
    RestrictionInvisible twf spine epsilon test := by
  unfold RestrictionInvisible
  simp only [restrictionB_of_serialOnly spine serialOnly d epsilon, mul_one]

/-- **The original integral as a sum of extended co-spine integrals.** -/
theorem fullRegular_indicator_eq_sum_coSpineB {source : MoleculeData}
    (w : LegalWord source d) (hfull : source.IsFull) (sourceWf : source.WellFormed)
    (spines : ∀ β : Branch w.preSplit, Branch (w.tree β) →
      CoSpineBOn (w.target β) (w.trace β).target_wellFormed) :
    ∃ geometry : ∀ β b, ChoicesB (spines β b).2,
      (∀ β b, ∃ orientations : OrientationsB (spines β b).2,
        IncomingWitnessB (spines β b).2 (geometry β b) orientations) ∧
      (2 ≤ d → ∀ {epsilon : ℝ}, 0 < epsilon → (∀ β b, SmallB (spines β b).2 d epsilon) →
      ∀ (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞), Measurable Q →
      ∀ (sourceSchedule : source.incidence.Definition73AtomLinearization)
        (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d source.incidence)),
        MeasurableSet event →
        (∀ β b, RestrictionInvisible (w.trace β).target_wellFormed (spines β b).2 epsilon
          (wordCellTest w hfull sourceSchedule sourcePresentations epsilon Q event β b)) →
        sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
            sourceWf.linePathWellFormed sourcePresentations epsilon (event.indicator Q) =
          ∑ β : Branch w.preSplit, ∑ b : Branch (w.tree β),
            ∫⁻ theta, coSpineIntegralB (spines β b).2 (geometry β b)
                ((w.trace β).target_isFull hfull) d epsilon theta
                (wordCellTest w hfull sourceSchedule sourcePresentations epsilon Q event β b)
              ∂selectedAngleMeasureB (spines β b).2 d) := by
  have each := fun (β : Branch w.preSplit) (b : Branch (w.tree β)) =>
    compositionB (spines β b).2 ((w.trace β).target_isFull hfull)
  choose geometry orientations incoming law using each
  refine ⟨geometry, fun β b => ⟨orientations β b, incoming β b⟩, ?_⟩
  intro hd epsilon hepsilon small Q hQ sourceSchedule sourcePresentations event hevent invisible
  have split := sourceSchedule.definition73FullRegularAssociatedLIntegral_eq_sum_indicator hfull
    sourceWf.linePathWellFormed sourcePresentations epsilon
    (Finset.univ : Finset (Branch w.preSplit)) Branch.cells
    (fun β _ => Branch.measurableSet_cells w.preSplit_certified β)
    (fun β _ β' _ hne => cells_disjoint w.preSplit_certified hne)
    (hQ.indicator hevent)
    (by
      intro input _
      obtain ⟨β, hβ, -⟩ := cells_existsUnique w.preSplit w.preSplit_certified input
      exact Set.mem_iUnion₂.mpr ⟨β, Finset.mem_univ β, hβ⟩)
  refine split.trans (Finset.sum_congr rfl fun β _ => ?_)
  have hindicator : (Branch.cells β).indicator (event.indicator Q) =
      (Branch.cells β ∩ event).indicator Q :=
    Set.indicator_indicator _ _ _
  rw [hindicator]
  have hQβ : Measurable ((Branch.cells β ∩ event).indicator Q) :=
    hQ.indicator ((Branch.measurableSet_cells w.preSplit_certified β).inter hevent)
  let targetWf := (w.trace β).target_wellFormed
  rw [fullRegular_eq_restored (w.trace β) hfull _ hQβ sourceSchedule (canonicalSchedule targetWf)
    sourcePresentations (canonicalFamily targetWf) epsilon]
  have hrestored : Measurable (restoredObservable (w.trace β) sourceSchedule
      sourcePresentations epsilon (fun s => (Branch.cells β ∩ event).indicator Q
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm s))) :=
    measurable_restoredObservable (w.trace β) sourceSchedule sourcePresentations
      epsilon (hQβ.comp (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (d := d) hfull).symm.measurable)
  rw [lintegral_eq_sum_cells (w.tree_certified β) _ hrestored, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hmeasB : Measurable
      (wordCellTest w hfull sourceSchedule sourcePresentations epsilon Q event β b) :=
    (Measurable.indicator (hrestored.comp
      (nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (w.target β).incidence)).symm.measurable)
      ((Branch.measurableSet_cells (w.tree_certified β) b).preimage measurable_fst)).comp
      (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := (w.target β).incidence)).measurable
  have restricted := law β b d hd epsilon hepsilon (small β b) (canonicalSchedule targetWf)
    (canonicalFamily targetWf) _ hmeasB
  change ENNReal.ofReal _ * (∫⁻ state, wordCellTest w hfull sourceSchedule sourcePresentations
      epsilon Q event β b state ∂actualSource (w.target β) targetWf d epsilon) = _
  rw [← invisible β b]
  exact restricted

/-- **The original integral as a sum of extended co-spine integrals, under
(9.23) on the leaf cell** (an explicit hypothesis only at Case 3 leaves). -/
theorem fullRegular_indicator_eq_sum_coSpineB_of_separated {source : MoleculeData}
    (w : LegalWord source d) (hfull : source.IsFull) (sourceWf : source.WellFormed)
    (spines : ∀ β : Branch w.preSplit, Branch (w.tree β) →
      CoSpineBOn (w.target β) (w.trace β).target_wellFormed) :
    ∃ geometry : ∀ β b, ChoicesB (spines β b).2,
      (∀ β b, ∃ orientations : OrientationsB (spines β b).2,
        IncomingWitnessB (spines β b).2 (geometry β b) orientations) ∧
      (2 ≤ d → ∀ {epsilon : ℝ}, 0 < epsilon → (∀ β b, SmallB (spines β b).2 d epsilon) →
      ∀ (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞), Measurable Q →
      ∀ (sourceSchedule : source.incidence.Definition73AtomLinearization)
        (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d source.incidence)),
        MeasurableSet event →
        (∀ β b, ∀ state,
          (∀ atom, state ∈ (canonicalFamily (w.trace β).target_wellFormed atom).definition73RegularContactStateSet
            epsilon) →
          wordCellTest w hfull sourceSchedule sourcePresentations epsilon Q event β b state ≠ 0 →
          ∀ pair ∈ case3Pairs (spines β b).2,
            SeparatedAt (w.target β).incidence d epsilon pair.1 pair.2 state) →
        sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
            sourceWf.linePathWellFormed sourcePresentations epsilon (event.indicator Q) =
          ∑ β : Branch w.preSplit, ∑ b : Branch (w.tree β),
            ∫⁻ theta, coSpineIntegralB (spines β b).2 (geometry β b)
                ((w.trace β).target_isFull hfull) d epsilon theta
                (wordCellTest w hfull sourceSchedule sourcePresentations epsilon Q event β b)
              ∂selectedAngleMeasureB (spines β b).2 d) := by
  obtain ⟨geometry, incoming, law⟩ := fullRegular_indicator_eq_sum_coSpineB w hfull sourceWf spines
  refine ⟨geometry, incoming, ?_⟩
  intro hd epsilon he small Q hQ sourceSchedule sourcePresentations event hevent separated
  exact law hd he small Q hQ sourceSchedule sourcePresentations event hevent fun β b =>
    restrictionInvisible_of_separated (w.trace β).target_wellFormed
      ((w.trace β).target_isFull hfull) (spines β b).2 epsilon _ (separated β b)

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
