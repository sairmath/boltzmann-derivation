module

public import Boltzmann.Molecule.MixedFixedRootCompositionReorderStatement
public import Boltzmann.Molecule.MixedFixedRootCompositionBlocksOutput
public import Boltzmann.Molecule.ActualODeletionPrefixReaders

/-!
# Equation (9.66) for an actual qualified word: interface

Locked arXiv:2408.07818v3, (9.64)–(9.66) and the explanation after (9.66)
(printed pp. 87–88), Definition 9.4 (p. 83), Proposition 8.18 (p. 74).

For a produced `Proposition97Qualified.Output constants input` and each leaf
of its word:

* `normalThreeSelect` marks exactly the run-output components that are `{3}`
  and normal in the classification of `Output.classified`
  (`InitialGainGoodness.Component.IsNormal` at the leaf's own goodness
  context); a `{33A}` component is never marked;
* `wordSpine` is the refined co-spine of the leaf (`Blocks.outputCoSpine`)
  with this selection, on the target of the leaf's own deletion prefix;
* `wordPairing` is the remaining operator of (9.66) for the leaf: the
  unweighted refined co-spine on the target, its output read back as an
  ORIGINAL source state by the deletion clock restoration
  (`restoredObservable`), inside the leaf's original cell;
* `sourceSelectedAtoms`, `wordReadbackGraph` and `wordSelectedClocks` are the
  selected atoms, the parameter graph and the selected clocks read on the
  ORIGINAL source.

`WordEq966Statement` is (9.66) summed over the leaves: the normalized original
integral of every measurable nonnegative test is the sum over leaves of the
selected-angle integrals of the leaf pairing of `B_{N{3}} · Q`.
`WordReorderStatement` adds, with the SAME geometric choices, the graph form
consumed by the (9.75) assembly: the cross section replaced by the original
physical product at the selected source atoms, and the parameter graph
retained, with the selected normals outermost.

Both are propositions; nothing here is assumed elsewhere. The absence of
`{33B}` components is an explicit hypothesis (`NoThirtyThreeB`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualODeletionPrefixClockBlock
open scoped ENNReal BigOperators

noncomputable section

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The Definition 9.4 normal `{3}` components of a leaf**, by run-output
index: the `{3}` components that are normal in the classification of
`Output.classified`. -/
def normalThreeSelect (output : Output constants input) (leaf : Leaf output.word) :
    ℕ → Bool :=
  fun i => decide (∃ X, (outputMolecule output.word leaf)[i]? = some X ∧ X.IsThree ∧
    InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X)

/-- No leaf of the word has a `{33B}` component. -/
def NoThirtyThreeB (output : Output constants input) : Prop :=
  ∀ leaf : Leaf output.word, ∀ X ∈ outputMolecule output.word leaf, ¬ X.IsThirtyThreeB

/-- **The refined co-spine of a word leaf with exactly the normal `{3}`
components selected.** -/
def wordSpine (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) :
    CoSpineOn (output.word.target leaf.1) (output.word.trace leaf.1).target_wellFormed :=
  Blocks.outputCoSpine output leaf (normalThreeSelect output leaf) (no33B leaf)

theorem targetFull (output : Output constants input) (leaf : Leaf output.word) :
    (output.word.target leaf.1).IsFull :=
  (output.word.trace leaf.1).target_isFull input.full

/-- The selected atoms read as atoms of the ORIGINAL source. -/
def sourceSelectedAtoms (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) : Finset source.molecule.data.incidence.Atom :=
  (selectedAtoms (wordSpine output leaf no33B).2).map
    (output.word.trace leaf.1).retainedAtomEmbedding

/-- Selected target atoms and their retained source atoms. -/
def sourceSelectedEquiv (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) :
    ↥(selectedAtoms (wordSpine output leaf no33B).2) ≃
      ↥(sourceSelectedAtoms output leaf no33B) :=
  Equiv.ofBijective
    (fun atom => ⟨(output.word.trace leaf.1).retainedAtomEmbedding atom.val,
      Finset.mem_map_of_mem _ atom.property⟩)
    ⟨fun _ _ same => Subtype.ext
        ((output.word.trace leaf.1).retainedAtomEmbedding.injective (congrArg Subtype.val same)),
      fun atom => by
        obtain ⟨original, member, same⟩ := Finset.mem_map.mp atom.property
        exact ⟨⟨original, member⟩, Subtype.ext same⟩⟩

/-- The leaf's original cell on the source all-edge carrier. -/
def allEdgeCell (output : Output constants input) (leaf : Leaf output.word) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm ⁻¹'
    originalCell input output.word leaf

/-- **The remaining operator of (9.66) for one word leaf.** The unweighted
refined co-spine on the target; its output target state is read back as an
ORIGINAL source state by the actual deletion clock restoration, inside the
leaf's original cell. -/
def wordPairing (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence →
      ℝ≥0∞) : ℝ≥0∞ :=
  unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d epsilon theta
    (fun obs => restoredObservable (output.word.trace leaf.1) sourceSchedule sourcePresentations
      epsilon ((allEdgeCell output leaf).indicator (fun state => W (obs.1, state))) obs.2)

/-- Original regular contact of every SOURCE atom and the literal parameter
readback through the actual deletion transport. -/
def wordReadbackGraph (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily) :
    Set (Parameters (wordSpine output leaf no33B).2 d ×
      Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {point | (∀ atom : source.molecule.data.incidence.Atom, point.2 ∈
      (sourcePresentations atom).definition73RegularContactStateSet epsilon) ∧
    point.1 = parameterReader (wordSpine output leaf no33B).2 choices orientations
      (targetFull output leaf) d epsilon ((output.word.trace leaf.1).stateTransport point.2)}

private theorem mem_of_mem_sdiff_sdiff {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} {atom : α}
    (member : atom ∈ (Finset.univ : Finset α) \ (Finset.univ \ S)) : atom ∈ S := by
  by_contra absent
  exact (Finset.mem_sdiff.mp member).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, absent⟩)

/-- The selected SOURCE clocks of terminal-named times, indexed as the
retained coordinates of the source's projected clock domain. -/
def wordSelectedClocks (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (time : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) → ℝ) :
    ↥((Finset.univ : Finset source.molecule.data.incidence.Atom) \
      (Finset.univ \ sourceSelectedAtoms output leaf no33B)) → ℝ :=
  fun atom => time (selectedAtomTerminalEquiv (wordSpine output leaf no33B).2
    ((sourceSelectedEquiv output leaf no33B).symm
      ⟨atom.val, mem_of_mem_sdiff_sdiff atom.property⟩))

/-! ## Target propositions -/

/-- **(9.66) for an actual qualified word (W1).** Geometric choices exist for
every leaf before the schedule, presentations and test such that the
normalized original integral of EVERY measurable nonnegative `Q` is the sum
over the leaves of the selected-angle integrals of the leaf pairing of
`B_{N{3}} · Q`. -/
def WordEq966Statement (output : Output constants input) (no33B : NoThirtyThreeB output) :
    Prop :=
  ∃ (choices : ∀ leaf : Leaf output.word, Choices (wordSpine output leaf no33B).2)
    (orientations : ∀ leaf : Leaf output.word, Orientations (wordSpine output leaf no33B).2),
    (∀ leaf, IncomingWitness (wordSpine output leaf no33B).2 (choices leaf) (orientations leaf)) ∧
    ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (sourcePresentations :
        source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
      (Q : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞),
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
          epsilon) *
          (∫⁻ state, Q state
            ∂sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon) =
        ∑ leaf : Leaf output.word,
          ∫⁻ theta, wordPairing output leaf no33B (choices leaf) sourceSchedule
              sourcePresentations theta (fun obs => obs.1 * Q obs.2)
            ∂selectedAngleMeasure (wordSpine output leaf no33B).2 d

/-- **(9.66) and its (9.75) graph form for an actual qualified word, with ONE
choice of geometry.** The first conjunct is `WordEq966Statement`'s identity;
the second replaces the cross section by the original physical product at the
selected source atoms, keeps the source parameter graph, and integrates the
selected normals outermost, then the selected clocks, then the partners. -/
def WordReorderStatement (output : Output constants input) (no33B : NoThirtyThreeB output) :
    Prop :=
  ∃ (choices : ∀ leaf : Leaf output.word, Choices (wordSpine output leaf no33B).2)
    (orientations : ∀ leaf : Leaf output.word, Orientations (wordSpine output leaf no33B).2),
    (∀ leaf, IncomingWitness (wordSpine output leaf no33B).2 (choices leaf) (orientations leaf)) ∧
    ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (sourcePresentations :
        source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
      (Q : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞),
      Measurable Q →
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
          epsilon) *
          (∫⁻ state, Q state
            ∂sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon) =
        ∑ leaf : Leaf output.word,
          ∫⁻ theta, wordPairing output leaf no33B (choices leaf) sourceSchedule
              sourcePresentations theta (fun obs => obs.1 * Q obs.2)
            ∂selectedAngleMeasure (wordSpine output leaf no33B).2 d) ∧
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
          epsilon) *
          (∫⁻ state, Q state
            ∂sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon) ≤
        ∑ leaf : Leaf output.word,
          ∫⁻ omega, ∫⁻ time, ∫⁻ velocity,
            wordPairing output leaf no33B (choices leaf) sourceSchedule sourcePresentations
              ((terminalCoordinates (wordSpine output leaf no33B).2 d).symm
                (fun terminal => (time terminal, (omega terminal, velocity terminal))))
              (fun obs => (∏ atom ∈ sourceSelectedAtoms output leaf no33B,
                  definition73IncomingFlux epsilon
                    (obs.2.2 atom, (sourcePresentations atom).incomingPhasePair obs.2.1)) *
                if (parameterProjection (wordSpine output leaf no33B).2 d
                    ((terminalCoordinates (wordSpine output leaf no33B).2 d).symm
                      (fun terminal => (time terminal, (omega terminal, velocity terminal)))),
                    obs.2) ∈
                  wordReadbackGraph output leaf no33B (choices leaf) (orientations leaf)
                    sourcePresentations
                then Q obs.2 else 0)
            ∂Measure.pi (fun _ : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) =>
              (volume : Measure (Velocity d)))
            ∂Measure.pi (fun _ : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) =>
              (volume : Measure ℝ))
            ∂Measure.pi (fun _ : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) =>
              HardSphere.collisionSphereMeasure d))

end

end Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word
