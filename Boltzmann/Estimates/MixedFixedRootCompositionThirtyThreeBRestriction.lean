module

public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBPlus
public import Boltzmann.Molecule.MixedFixedRootCompositionReorderRestoration

/-!
# (9.23) on GAIN's own goodness restriction, at the actual PLUS observable

Locked arXiv:2408.07818v3, Definition 9.4 and the goodness restriction of its
sub-cases (printed p. 76), Proposition 9.3(2) with the lower gaps (9.23)
(pp. 78–82), Proposition 9.7 (p. 79), Proposition 12.18, Stage 6 (p. 169:
the `{33B}` pieces lie in `M_D`, which has no weakly degenerate atom or atom
pair), Definition 7.3 (pp. 64–65) and Proposition 8.18 with (8.9) (p. 74).

The (9.23) hypothesis of `output_plus_eq_sum_coSpineB` lives on the target
leaf cell (regular target states at which the leaf's cell test does not
vanish). GAIN's classification of the same leaf lives on its goodness
restriction `(goodnessContext input word leaf).restriction`: the image, on
the leaf target, of the original states of the PLUS support (PLUS magnitude
nonzero and every original atom in regular contact for the input's own
presentations) in the leaf's original cell. This file moves the hypothesis
to that set.

* `plusRegularSet input`: the original states in regular contact at every atom
  for `input.presentations` (the second half of `input.support`); it is
  measurable and carries the actual full regular measure
  (`ae_plusRegularSet`), so restricting the PLUS observable to it does not change
  the actual integral (`fullRegular_plusRegularSet_indicator`).
* `mem_restriction_of_wordCellTest_ne_zero`: a target state at which the
  leaf's cell test of the PLUS observable restricted to `plusRegularSet input`
  does not vanish lies in GAIN's goodness restriction of that leaf. The
  actual restoration of the leaf's deletion prefix is the contact indicator of
  the deterministic reconstruction (`Reorder.restoredObservable_eq_indicator`),
  which reads back to the target state (`stateTransport_prefixContactExpansion`).
* `ThirtyThreeBSeparatedOnRestriction output`: (9.23) at the two atoms of every
  `{33B}` component of every leaf output, at every state of GAIN's goodness
  restriction of that leaf; `thirtyThreeBSeparatedOnCell_of_restriction` turns
  it into the leaf-cell hypothesis.
* `output_plus_eq_sum_coSpineB_of_restriction`: the actual qualified PLUS
  integral, at the input's own presentations and any schedule, equals the
  double sum over the word's leaves of the extended refined co-spine integrals
  of the same observable read on the leaf cell (and on the regular original
  states, which carry the measure), below the Case 3 threshold and under
  `ThirtyThreeBSeparatedOnRestriction`.
* `output_thirtyThreeB_pieceShape`: every `{33B}` component of a leaf output
  is a `{33B}` piece of the leaf target at its chronological position (from
  the chronological validity of the extended refinement); this is the `shape`
  argument of HUB's `lower_thirtyThreeB_all_incident_gaps`.

Intended producer of `ThirtyThreeBSeparatedOnRestriction` (not available in
this worktree): GAIN's export "no weak degeneracy on the lower carrier" — for
each leaf, each `{33B}` component `X` of its output and each state of the
goodness restriction, a carrier `L ⊇ X.atoms` with
`definition1216WeakDegeneracyCount D L = 0` for the splitting data `D` read
from that state (`D.eps = ε`, `D.v e` the velocity of `e`, `D.t` the clocks) —
then HUB's `Section92ThirtyThreeBAnalysisDispatch.lower_thirtyThreeB_all_incident_gaps`
(on main) with `output_thirtyThreeB_pieceShape`, the leaf target's
well-formedness, regularity and `NoTwoOvSegments` (`output_target_noTwo`),
whose strict gaps give `SeparatedAt`.

## Nonclaims

`ThirtyThreeBSeparatedOnRestriction` is a hypothesis; it is not derived here.
No estimate, no F^err assumption, no signed statement. The observable is the
actual `plusTest input`; the cell test reads it on the regular original
states only, which is the same integral (`fullRegular_plusRegularSet_indicator`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818 ActualNativeFreeSpine
open NonfullFixedCoordinateTransfer ActualODeletionPrefixClockBlock
open ActualODeletionContactReconstruction
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OperationTree.P818
open ThirtyThreeB
open scoped ENNReal

noncomputable section

/-! ## The `{33B}` pieces of a leaf output -/

section Shape

variable {M : RawIncidence}

/-- Every block of a chronologically valid list is valid at its own state. -/
theorem exists_valid_of_chronoValidB :
    ∀ (E : Finset M.Atom) (L : List (BlockB M)), ChronoValidB M E L →
      ∀ B ∈ L, ∃ S, B.Valid S
  | _, [], _, _, member => by simp at member
  | E, head :: rest, ⟨valid, _, tail⟩, B, member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨_, valid⟩
      · exact exists_valid_of_chronoValidB (E ∪ head.atoms) rest tail B member

/-- A `{33B}` component of a run output is one `{33B}` block of its refined plan. -/
theorem mem_refinePlanFromB_of_thirtyThreeB (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : M.CutMolecule) (X : M.CutComponent), X ∈ mol → X.IsThirtyThreeB →
      ∃ j, (⟨X.atoms, .thirtyThreeB, false, j⟩ : BlockB M) ∈ refinePlanFromB select i mol
  | _, [], _, member, _ => by simp at member
  | i, Y :: rest, X, member, hB => by
      rcases List.mem_cons.mp member with rfl | member
      · refine ⟨i, ?_⟩
        rw [refinePlanFromB, refineComponentB_of_thirtyThreeB (select i) i hB]
        exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
      · obtain ⟨j, hj⟩ := mem_refinePlanFromB_of_thirtyThreeB select (i + 1) rest X member hB
        refine ⟨j, ?_⟩
        rw [refinePlanFromB]
        exact List.mem_append_right _ hj

end Shape

section Output

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **Every `{33B}` component of a leaf output is a `{33B}` piece of the leaf
target**, at its chronological position: the `shape` argument of HUB's
`lower_thirtyThreeB_all_incident_gaps`. -/
theorem output_thirtyThreeB_pieceShape (output : Output constants input)
    (leaf : Leaf output.word) {X : (output.word.target leaf.1).incidence.CutComponent}
    (hX : X ∈ outputMolecule output.word leaf) (hB : X.IsThirtyThreeB) :
    ∃ S, (output.word.target leaf.1).incidence.PieceIsThirtyThreeB S X.atoms := by
  have twf := (output.word.trace leaf.1).target_wellFormed
  have full := (output.word.trace leaf.1).target_isFull input.full
  have valid := (chronoValidB_refinePlan_run twf.linePathWellFormed twf.parentAcyclic
    ((output.word.target leaf.1).incidence.isRegular_of_isFull full) (fun _ => false) leaf.2
    Set.univ (output.legal leaf) (output_shapesB output leaf)).1
  obtain ⟨j, hj⟩ := mem_refinePlanFromB_of_thirtyThreeB (fun _ => false) 0 _ X hX hB
  obtain ⟨S, hS⟩ := exists_valid_of_chronoValidB ∅ _ valid _ hj
  obtain ⟨_, _, _, _, shape, _, _⟩ := hS
  exact ⟨S, shape⟩

/-! ## The regular original states -/

/-- The original states in regular contact at every atom for the input's own
presentations: the second half of `input.support`. -/
def plusRegularSet (input : QualifiedSourceInput source family d epsilon) :
    Set (Definition73RealAssociatedVariables d source.molecule.data.incidence) :=
  {state | ∀ atom, definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state ∈
    (input.presentations atom).definition73RegularContactStateSet epsilon}

theorem measurableSet_plusRegularSet (input : QualifiedSourceInput source family d epsilon) :
    MeasurableSet (plusRegularSet input) := by
  have all : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence | ∀ atom, state ∈
        (input.presentations atom).definition73RegularContactStateSet epsilon} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (input.presentations atom).measurableSet_definition73RegularContactStateSet epsilon
  exact all.preimage (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    input.full).measurable

/-- **The actual full regular measure is carried by the regular states.** -/
theorem ae_plusRegularSet (input : QualifiedSourceInput source family d epsilon)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization) :
    ∀ᵐ state ∂sourceSchedule.definition73FullRegularAssociatedMeasure input.full
        source.molecule.wellFormed.linePathWellFormed input.presentations epsilon,
      state ∈ plusRegularSet input := by
  have contact := sourceSchedule.ae_definition73ScheduledRegularJointMeasure_contact (d := d)
    source.molecule.wellFormed.linePathWellFormed input.presentations epsilon
  rw [← sourceSchedule.definition73FullRegularAssociatedMeasure_map_allEdge input.full
    source.molecule.wellFormed.linePathWellFormed input.presentations epsilon] at contact
  exact ae_of_ae_map (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    input.full).measurable.aemeasurable contact

/-- **Restricting to the regular states does not change the actual integral.** -/
theorem fullRegular_plusRegularSet_indicator (input : QualifiedSourceInput source family d epsilon)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (Q : Definition73RealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral input.full
        source.molecule.wellFormed.linePathWellFormed input.presentations epsilon
        ((plusRegularSet input).indicator Q) =
      sourceSchedule.definition73FullRegularAssociatedLIntegral input.full
        source.molecule.wellFormed.linePathWellFormed input.presentations epsilon Q := by
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_plusRegularSet input sourceSchedule] with state member
  rw [Set.indicator_of_mem member]

/-! ## The leaf cell lies in GAIN's goodness restriction -/

/-- **A target state at which the leaf's cell test of the regular PLUS
observable does not vanish lies in GAIN's goodness restriction of the leaf.** -/
theorem mem_restriction_of_wordCellTest_ne_zero (output : Output constants input)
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

/-! ## (9.23) on the goodness restriction -/

/-- **(9.23) on GAIN's goodness restriction for the `{33B}` components**: at
every state of the goodness restriction of a leaf, the two atoms of every
`{33B}` component of the leaf output are separated. -/
def ThirtyThreeBSeparatedOnRestriction (output : Output constants input) : Prop :=
  ∀ leaf : Leaf output.word, ∀ state ∈ (goodnessContext input output.word leaf).restriction,
    ∀ X ∈ outputMolecule output.word leaf, X.IsThirtyThreeB →
      ∀ x y, X.atoms = {x, y} →
        SeparatedAt (output.word.target leaf.1).incidence d epsilon x y state

/-- The goodness-restriction form gives the leaf-cell form at the regular PLUS
observable. -/
theorem thirtyThreeBSeparatedOnCell_of_restriction (output : Output constants input)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (separated : ThirtyThreeBSeparatedOnRestriction output) :
    ThirtyThreeBSeparatedOnCell output sourceSchedule sourcePresentations (plusTest input)
      (plusRegularSet input) := by
  intro β b state _ nonzero X hX hB x y atoms
  exact separated ⟨β, b⟩ state
    (mem_restriction_of_wordCellTest_ne_zero output sourceSchedule sourcePresentations β b state
      nonzero) X hX hB x y atoms

/-- **(b) The actual qualified PLUS integral as a sum of extended refined
co-spine integrals of the SAME observable, under (9.23) on GAIN's goodness
restriction for the `{33B}` components.** -/
theorem output_plus_eq_sum_coSpineB_of_restriction (output : Output constants input)
    (select : Leaf output.word → ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∃ geometry : ∀ β b, ChoicesB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2,
      (∀ β b, ∃ orientations : OrientationsB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩)
          noTwo).2,
        IncomingWitnessB _ (geometry β b) orientations) ∧
      (0 < epsilon → epsilon ≤ nonserialThreshold d →
        ThirtyThreeBSeparatedOnRestriction output →
      ∀ sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization,
        sourceSchedule.definition73FullRegularAssociatedLIntegral input.full
            source.molecule.wellFormed.linePathWellFormed input.presentations epsilon
            (plusTest input) =
          ∑ β : Branch output.word.preSplit, ∑ b : Branch (output.word.tree β),
            ∫⁻ theta, coSpineIntegralB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩)
                  noTwo).2 (geometry β b)
                ((output.word.trace β).target_isFull input.full) d epsilon theta
                (wordCellTest output.word input.full sourceSchedule input.presentations epsilon
                  (plusTest input) (plusRegularSet input) β b)
              ∂selectedAngleMeasureB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2 d) := by
  obtain ⟨geometry, incoming, law⟩ := output_eq_sum_coSpineB_of_thirtyThreeB output select noTwo
  refine ⟨geometry, incoming, fun hepsilon small separated sourceSchedule => ?_⟩
  rw [← fullRegular_plusRegularSet_indicator input sourceSchedule (plusTest input)]
  exact law hepsilon small (plusTest input) (measurable_plusTest input) sourceSchedule
    input.presentations (plusRegularSet input) (measurableSet_plusRegularSet input)
    (thirtyThreeBSeparatedOnCell_of_restriction output sourceSchedule input.presentations
      separated)

end Output

end

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks
