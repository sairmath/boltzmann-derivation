module

public import Boltzmann.Molecule.MixedFixedRootCompositionBlocks
public import Boltzmann.Estimates.Prop97QualifiedInterface

/-!
# Refined co-spines of a qualified Proposition 9.7 output

Locked arXiv:2408.07818v3, Definition 9.4 (printed p. 76), Proposition 9.7
and (9.51) (p. 79), Proposition 8.18 and (8.9) (p. 74).

For a produced `Proposition97Qualified.Output constants input` (GAIN's frozen
interface, not rewritten) and each of its word leaves:

* `elementary_of_classified`: every classified component (good, normal or
  bad in the corrected sense) is elementary;
* `thirtyThreeB_bothC`: a classified `{33B}` component is the good C–C one of
  Definition 9.4(3c); these are the only components the refinement cannot
  represent;
* `outputCoSpine`: the refined co-spine of the leaf's own run output, on the
  target of the leaf's own deletion prefix, assuming its run output has no
  `{33B}` component;
* `blocks_outputCoSpine` / `blocks_output_word`: its leaf blocks are the
  refined blocks of `outputMolecule word leaf`, whose atom sets are the leaf
  blocks of the word's own tree `word.cutTree leaf.1 leaf.2`;
* `output_eq_sum_coSpine`: the normalized original integral of
  `event.indicator Q`, for EVERY measurable nonnegative `Q` (in particular the
  qualified PLUS magnitude with its one gain), equals the double sum over the
  word's leaves of the refined co-spine integrals of the same restricted
  original `Q`.

Nonclaims: no estimate (9.51) is used or produced; the gain factor and the
classification are not read by the identity; outputs with a `{33B}`
component are not covered (they need a two-sided C `{2}` native kernel).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818 NonfullFixedCoordinateTransfer
open ActualODeletionPrefixClockBlock
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OperationTree.P818
open scoped ENNReal

noncomputable section

/-! ## Classified components -/

section Classification

variable {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
  (ctx : GoodnessContext d data.incidence)

/-- A corrected-good, corrected-normal or bad component is elementary. -/
theorem elementary_of_classified {earlier : data.incidence.CutMolecule}
    {X : data.incidence.CutComponent}
    (h : InitialGainGoodness.Component.IsGood gain ctx earlier X ∨
      InitialGainGoodness.Component.IsNormal gain ctx earlier X ∨ GoodnessContext.IsBad X) :
    X.IsElementary := by
  rcases h with good | normal | bad
  · rcases good with old | ⟨shape, _⟩
    · exact GoodnessContext.IsGood.isElementary ctx old
    · rcases shape with three | four
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inl four))
  · exact GoodnessContext.IsNormal.isElementary ctx
      (InitialGainGoodness.Component.normal_implies_old gain ctx normal)
  · exact GoodnessContext.IsBad.isElementary bad

theorem card_atoms_of_isThirtyThree {X : data.incidence.CutComponent}
    (h : X.IsThirtyThree) : X.atoms.card = 2 := by
  obtain ⟨m, n, hne, hatoms, _⟩ := h
  rw [hatoms, Finset.card_pair hne]

theorem not_singleton_of_isThirtyThree {X : data.incidence.CutComponent}
    (h : X.IsThirtyThree) (n : data.incidence.Atom) : X.atoms ≠ {n} := by
  intro hX
  have := card_atoms_of_isThirtyThree h
  rw [hX, Finset.card_singleton] at this
  exact absurd this (by norm_num)

theorem not_fortyFour_of_isThirtyThree {X : data.incidence.CutComponent}
    (h : X.IsThirtyThree) : ¬ X.IsFortyFour := by
  rintro ⟨m', n', _, hatoms', _, hm', hn'⟩
  obtain ⟨m, n, _, hatoms, _, hm, _⟩ := h
  have hmem : m ∈ ({m', n'} : Finset data.incidence.Atom) := by
    rw [← hatoms', hatoms]; simp
  rw [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · rw [hm'] at hm; exact absurd hm (by norm_num)
  · rw [hn'] at hm; exact absurd hm (by norm_num)

/-- **The only unrepresented shape.** A classified `{33B}` component is the
good one of Definition 9.4(3c): both of its atoms are C atoms. -/
theorem thirtyThreeB_bothC {earlier : data.incidence.CutMolecule}
    {X : data.incidence.CutComponent}
    (h : InitialGainGoodness.Component.IsGood gain ctx earlier X ∨
      InitialGainGoodness.Component.IsNormal gain ctx earlier X ∨ GoodnessContext.IsBad X)
    (hB : X.IsThirtyThreeB) :
    ∃ m n : data.incidence.Atom, m ≠ n ∧ X.atoms = {m, n} ∧
      data.incidence.atomKind m = .C ∧ data.incidence.atomKind n = .C := by
  have h33 := hB.isThirtyThree
  have notA : ¬ X.IsThirtyThreeA := hB.2
  have singleton : ∀ n, X.atoms ≠ {n} := not_singleton_of_isThirtyThree h33
  rcases h with good | normal | bad
  · rcases good with old | ⟨shape, _⟩
    · rcases old with three | a | b | ff | four
      · obtain ⟨⟨n, hn, _⟩, _⟩ := three
        exact absurd hn (singleton n)
      · exact absurd a.1 notA
      · obtain ⟨_, m, n, hne, hatoms, hm, hn, _⟩ := b
        exact ⟨m, n, hne, hatoms, hm, hn⟩
      · exact absurd ff.1 (not_fortyFour_of_isThirtyThree h33)
      · obtain ⟨⟨n, hn, _⟩, _⟩ := four
        exact absurd hn (singleton n)
    · rcases shape with ⟨n, hn, _⟩ | ⟨n, hn, _⟩
      · exact absurd hn (singleton n)
      · exact absurd hn (singleton n)
  · rcases normal with ⟨n, hn, _⟩ | ⟨⟨n, hn, _⟩, _⟩ | ⟨a, _⟩
    · exact absurd hn (singleton n)
    · exact absurd hn (singleton n)
    · exact absurd a notA
  · obtain ⟨n, hn, _⟩ := bad
    exact absurd hn (singleton n)

end Classification

/-! ## The refined co-spine of a word leaf -/

section Output

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Every component of a classified leaf output is elementary. -/
theorem output_elementary (output : Output constants input) (leaf : Leaf output.word) :
    ∀ X ∈ outputMolecule output.word leaf, X.IsElementary := by
  intro X hX
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hX
  exact elementary_of_classified _ _ (output.classified leaf i X hi)

/-- Every `{33B}` component of a classified leaf output is C–C. -/
theorem output_thirtyThreeB_bothC (output : Output constants input) (leaf : Leaf output.word)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (hX : X ∈ outputMolecule output.word leaf) (hB : X.IsThirtyThreeB) :
    ∃ m n, m ≠ n ∧ X.atoms = {m, n} ∧
      (output.word.target leaf.1).incidence.atomKind m = .C ∧
      (output.word.target leaf.1).incidence.atomKind n = .C := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hX
  exact thirtyThreeB_bothC _ _ (output.classified leaf i X hi) hB

/-- The shapes needed by the refinement, for a leaf without `{33B}`. -/
theorem output_shapes (output : Output constants input) (leaf : Leaf output.word)
    (no33B : ∀ X ∈ outputMolecule output.word leaf, ¬ X.IsThirtyThreeB) :
    ∀ X ∈ (leaf.2.run ⟨initialMolecule (output.word.target leaf.1), Set.univ⟩).molecule,
      X.IsElementary ∧ ¬ X.IsThirtyThreeB :=
  fun X hX => ⟨output_elementary output leaf X hX, no33B X hX⟩

/-- **The refined co-spine of a word leaf**, on the target of the leaf's own
deletion prefix, built from the leaf's own run output. -/
def outputCoSpine (output : Output constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool)
    (no33B : ∀ X ∈ outputMolecule output.word leaf, ¬ X.IsThirtyThreeB) :
    CoSpineOn (output.word.target leaf.1) (output.word.trace leaf.1).target_wellFormed :=
  runCoSpine (output.word.trace leaf.1).target_wellFormed
    ((output.word.trace leaf.1).target_isFull input.full) select leaf.2 Set.univ
    (output.legal leaf) (output_shapes output leaf no33B)

/-- **Readback to the run output.** -/
theorem blocks_outputCoSpine (output : Output constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool)
    (no33B : ∀ X ∈ outputMolecule output.word leaf, ¬ X.IsThirtyThreeB) :
    blocks (outputCoSpine output leaf select no33B).1 =
      (refinePlan select (outputMolecule output.word leaf)).map Block.atoms :=
  blocks_runCoSpine _ _ select leaf.2 Set.univ (output.legal leaf)
    (output_shapes output leaf no33B)

/-- **Readback to the word's own tree.** For an atom-bearing target, the leaf
blocks of `word.cutTree leaf.1 leaf.2` are the run output's atom sets. -/
theorem blocks_output_word (output : Output constants input) (leaf : Leaf output.word)
    (hne : (Finset.univ : Finset (output.word.target leaf.1).incidence.Atom) ≠ ∅) :
    blocks (output.word.cutTree leaf.1 leaf.2) =
      (outputMolecule output.word leaf).map CutComponent.atoms := by
  have hinit : (initialState (output.word.target leaf.1) :
      State (output.word.target leaf.1).incidence
        (Definition73RealAssociatedVariables d (output.word.target leaf.1).incidence)) =
      OperationTree.initialState (output.word.target leaf.1).incidence
        (Definition73RealAssociatedVariables d (output.word.target leaf.1).incidence) := by
    change (⟨CutMolecule.optional (remainderOf (output.word.target leaf.1).incidence
      Finset.univ), Set.univ⟩ : State _ _) = ⟨[whole _], Set.univ⟩
    rw [CutMolecule.optional_of_ne _ (by exact hne)]
    rfl
  have legal := output.legal leaf
  rw [hinit] at legal
  have corr := corresponds_toCutTree (output.word.trace leaf.1).target_wellFormed leaf.2 hne legal
  unfold Corresponds at corr
  have hmol : outputMolecule output.word leaf =
      (leaf.2.run (OperationTree.initialState (output.word.target leaf.1).incidence
        (Definition73RealAssociatedVariables d (output.word.target leaf.1).incidence))).molecule := by
    have h2 : HardSphere.Proposition97Blueprint.initialState (d := d)
        (output.word.target leaf.1) =
        OperationTree.initialState (output.word.target leaf.1).incidence
          (Definition73RealAssociatedVariables d (output.word.target leaf.1).incidence) := hinit
    show (leaf.2.run (HardSphere.Proposition97Blueprint.initialState (d := d)
      (output.word.target leaf.1))).molecule = _
    rw [h2]
  rw [hmol]
  exact corr.symm

/-- **The original integral of a qualified output as a sum of refined
co-spine integrals.** For every measurable nonnegative `Q` on the source's
full real variables, the normalized original integral of `event.indicator Q`
equals the sum, over the output word's leaves, of the refined co-spine
integrals of the same original `Q`, restricted to the leaf's two cells and
read through the leaf's own deletion prefix. -/
theorem output_eq_sum_coSpine (output : Output constants input)
    (select : Leaf output.word → ℕ → Bool)
    (no33B : ∀ leaf : Leaf output.word,
      ∀ X ∈ outputMolecule output.word leaf, ¬ X.IsThirtyThreeB) :
    ∃ geometry : ∀ β b, Choices (outputCoSpine output ⟨β, b⟩ (select ⟨β, b⟩)
        (no33B ⟨β, b⟩)).2,
      (∀ β b, ∃ orientations : Orientations (outputCoSpine output ⟨β, b⟩ (select ⟨β, b⟩)
          (no33B ⟨β, b⟩)).2,
        IncomingWitness _ (geometry β b) orientations) ∧
      (0 < d → 0 < epsilon →
      ∀ (Q : Definition73RealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞),
        Measurable Q →
      ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (sourcePresentations :
          source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d source.molecule.data.incidence)),
        MeasurableSet event →
        sourceSchedule.definition73FullRegularAssociatedLIntegral input.full
            source.molecule.wellFormed.linePathWellFormed sourcePresentations epsilon
            (event.indicator Q) =
          ∑ β : Branch output.word.preSplit, ∑ b : Branch (output.word.tree β),
            ∫⁻ theta, coSpineIntegral (outputCoSpine output ⟨β, b⟩ (select ⟨β, b⟩)
                  (no33B ⟨β, b⟩)).2 (geometry β b)
                ((output.word.trace β).target_isFull input.full) d epsilon theta
                (fun state => {joint : Definition73RealAssociatedVariables d
                      (output.word.target β).incidence ×
                    Definition73FixedPhaseConfiguration d (output.word.target β).incidence |
                    joint.1 ∈ Branch.cells b}.indicator
                  (fun joint => restoredObservable (output.word.trace β) sourceSchedule
                    sourcePresentations epsilon
                    (fun s => (Branch.cells β ∩ event).indicator Q
                      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
                        input.full).symm s))
                    ((nonfullFixedCoordinateMeasurableEquiv (d := d)
                      (M := (output.word.target β).incidence)).symm joint))
                  (nonfullFixedCoordinateMeasurableEquiv state))
              ∂selectedAngleMeasure (outputCoSpine output ⟨β, b⟩ (select ⟨β, b⟩)
                (no33B ⟨β, b⟩)).2 d) := by
  obtain ⟨geometry, incoming, law⟩ := fullRegular_indicator_eq_sum_coSpine output.word input.full
    source.molecule.wellFormed
    (fun β b => outputCoSpine output ⟨β, b⟩ (select ⟨β, b⟩) (no33B ⟨β, b⟩))
  refine ⟨geometry, incoming, fun hd hepsilon => ?_⟩
  exact law hd hepsilon

end Output

end

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks
