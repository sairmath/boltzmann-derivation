module

public import Boltzmann.Estimates.Section92ActualFortyFourCertificateB

/-!
# The `{44}` transfers of the B fold, derived from the run (no regularity)

Locked arXiv:2408.07818v3: Definition 9.4(3d) (printed p. 83), Proposition
10.4(2) (p. 96), the fold (9.74)--(9.80) with the local bounds (9.78)
(printed pp. 88--89).

The named `{44}` inputs of the B fold are produced here from the run, with no
regularity after fixing (which is not a clause of Definition 9.4(3d)):

* `classified_good_fortyFourB`: a classified `{44}` run component is a good
  `{44}` of Definition 9.4(3d) (it is neither a one-atom shape nor a `{33}`
  pair, so only the good `{44}` clause of the classification remains);
* `fortyFour_node_certificateB`: at the isolated node of an isolated block
  that is not a `{4}`, the piece carries the regularity-free certificate
  `FortyFourShapeRFB`, its two free ports read the two selected free ports of
  the run component, with their near conditions of (9.49);
* `fortyFour_near_of_portsB`: these near conditions put the support of the
  prefix lift in the near event of the piece;
* `fortyFourTransfersB_of_run`, `fortyFourUniformTransfersB_of_run`: the
  named inputs `FortyFourTransfersB` and `FortyFourUniformTransfersB`;
* `terminal_fortyFour_certificateRFB`: the certificate of the terminal piece
  of a leaf whose first run component is a `{44}`;
* `terminal_fortyFour_transferRFB_of_first`,
  `weighted_terminal_fortyFour_transferRFB_of_first`: its terminal transfers,
  and `exists_terminal_fortyFour_transfer_and_boundRFB`: its terminal cost
  with the terminal bound, as the `{44}` case of
  `exists_terminal_transfer_and_boundB` without `FortyFourShapeB`.

The thresholds and costs are those of the regular transfers; the thresholds
depend on `d` and `τ` only.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualFortyFourTransfersDerivedB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2
open Section92ActualEventFoldB Section92ActualEventTransfersB
open Section92ActualIsolatedGoodEventMass Section92ActualIsolatedEventTransfersB
open Section92ActualPrefixBlockReaderB Section92ActualGoodThreeTransfersB
open Section92ActualPrefixPortIdentificationB Section92ActualEventDispatchB
open Section92ActualLinkWeightedFoldB Section92ActualLinkWeightedEventsB
open Section92ActualTerminalTransferB Section92ActualTerminalEmptyEndMassB
open Section92ActualTerminalEventTransferB Section92ActualLinkWeightedTerminalB
open Section92ActualFortyFourRegularityFreeTransfersB Section92ActualFortyFourCertificateB
open scoped ENNReal

noncomputable section

/-! ## The `{44}` blocks of the run -/

section Blocks

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **A classified `{44}` run component is a good `{44}`** (Definition
9.4(3d)). A `{44}` has two atoms, so it is not a `{2}`, `{3}` or `{4}` (bad)
component, and its degrees are four, so it is not a `{33}` pair; of the good,
normal and bad alternatives of the classification only the good `{44}` clause
remains. -/
theorem classified_good_fortyFourB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X) (shape : X.IsFortyFour) :
    (goodnessContext input output.word leaf).IsGoodFortyFour X := by
  have single : ∀ n, X.atoms ≠ {n} := by
    intro n hn
    obtain ⟨m, k, different, atoms, -⟩ := shape
    have card : X.atoms.card = 2 := by rw [atoms, Finset.card_pair different]
    rw [hn, Finset.card_singleton] at card
    norm_num at card
  have not33 : ¬ X.IsThirtyThree := fun pair => not_fortyFour_of_isThirtyThree pair shape
  rcases output.classified leaf i X lookup with good | normal | bad
  · rcases good with old | ⟨shapes, -⟩
    · rcases old with three | pairA | pairB | pair44 | four
      · obtain ⟨⟨n, hn, -⟩, -⟩ := three
        exact (single n hn).elim
      · exact (not33 pairA.1.1).elim
      · exact (not33 pairB.1.1).elim
      · exact pair44
      · obtain ⟨⟨n, hn, -⟩, -⟩ := four
        exact (single n hn).elim
    · rcases shapes with ⟨n, hn, -⟩ | ⟨n, hn, -⟩
      · exact (single n hn).elim
      · exact (single n hn).elim
  · rcases normal with ⟨n, hn, -⟩ | ⟨⟨n, hn, -⟩, -⟩ | ⟨pairA, -⟩
    · exact (single n hn).elim
    · exact (single n hn).elim
    · exact (not33 pairA.1).elim
  · obtain ⟨n, hn, -⟩ := bad
    exact (single n hn).elim

/-- **The atoms after a block of the reversed plan are the atoms of the
components before its component**, when that component is not a `{33A}`
pair. -/
theorem rest_iff_earlierB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (n : ℕ) (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[B.source]? = some X) (notA : ¬ X.IsThirtyThreeA)
    (a : (output.word.target leaf.1).incidence.Atom) :
    a ∈ atomsOfB ((refinePlanB select (outputMolecule output.word leaf)).reverse.drop (n + 1)) ↔
      a ∈ RawIncidence.CutMolecule.atomsUnion
        ((outputMolecule output.word leaf).take B.source) := by
  constructor
  · intro member
    exact plan_reverse_drop_subset_earlierB select _ n B block X lookup
      (fun pair => absurd pair notA) member
  · intro member
    obtain ⟨Y, earlierY, inY⟩ := Section92ActualPrefixPortIdentificationB.mem_atomsUnion member
    exact earlier_atoms_subset_remainingB select _ (output_elementaryCore output leaf) n B block Y
      earlierY inY

/-- **The regularity-free `{44}` certificate at the isolated node of an
isolated block that is not a `{4}`.** The node is the kept isolated step of a
selection; its piece carries `FortyFourShapeRFB`, and the target ports read by
the two free ports of the certificate satisfy the two near conditions of
Definition 9.4(3d) throughout the restriction of the leaf. -/
theorem fortyFour_node_certificateB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (isolated : B.tag = .isolated) (notFour : ¬ BlockFourB output leaf B) :
    ∃ (selection : Finset
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
      (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
          selection)),
      actualPrefixNodeB output leaf select noTwo n more =
          PeelNodeB.ofKept selection (.isolated selection unaffected) ∧
      ∃ shape : FortyFourShapeRFB (prefixPieceB output leaf select noTwo n selection),
        (goodnessContext input output.word leaf).PositionsNear
            ((output.word.target leaf.1).incidence.portEdge
              ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port
                (generalCutOutputPortEquiv
                  (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
                  (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false
                  shape.first).val))
            ((output.word.target leaf.1).incidence.portEdge
              ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port
                (generalCutOutputPortEquiv
                  (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
                  (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false
                  shape.last).val)) ∧
        (goodnessContext input output.word leaf).VelocitiesNearWeak
            ((output.word.target leaf.1).incidence.portEdge
              ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port
                (generalCutOutputPortEquiv
                  (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
                  (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false
                  shape.first).val))
            ((output.word.target leaf.1).incidence.portEdge
              ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port
                (generalCutOutputPortEquiv
                  (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
                  (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false
                  shape.last).val)) := by
  have bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 :=
    Or.inl (Nat.lt_of_succ_lt more)
  obtain ⟨unaffected, nodeEq, -⟩ := actual_prefix_node_isolatedB output leaf select noTwo n more
    B block isolated
  refine ⟨_, unaffected, nodeEq, ?_⟩
  obtain ⟨X, lookup, inX⟩ := mem_refinePlanB select (outputMolecule output.word leaf) B
    (mem_plan_of_reverse_getElem? _ n B block)
  obtain ⟨shapeX, atomsB⟩ := refineComponentB_isolated inX isolated
  have fortyFour : X.IsFortyFour := shapeX.resolve_left fun four => notFour ⟨X, lookup, four⟩
  obtain ⟨-, n1, n2, different, atomsX, e1, e7, free1, own1, free7, own7, becomes, positionsNear,
    velocitiesNear⟩ := classified_good_fortyFourB output leaf lookup fortyFour
  obtain ⟨rest, valid, disjoint, image, restEq, -, -⟩ :=
    actual_prefix_node_peelB output leaf select noTwo n more B block
  have notA : ¬ X.IsThirtyThreeA := fun pair => not_fortyFour_of_isThirtyThree pair.1 fortyFour
  have deadIff : ∀ e, X.dead e ↔
      ∃ a ∈ rest, a ∈ (output.word.target leaf.1).incidence.segmentAtoms e := by
    intro e
    rw [dead_iff_earlierB output leaf lookup e, restEq]
    constructor
    · rintro ⟨a, earlier, onSegment⟩
      exact ⟨a, (rest_iff_earlierB output leaf select n B block lookup notA a).mpr earlier,
        onSegment⟩
    · rintro ⟨a, inRest, onSegment⟩
      exact ⟨a, (rest_iff_earlierB output leaf select n B block lookup notA a).mp inRest,
        onSegment⟩
  have four : ∀ a ∈ X.atoms, (output.word.target leaf.1).incidence.degreeIn
      (Finset.univ \ rest) a = 4 := by
    intro a member
    have validIso := valid
    unfold BlockB.Valid at validIso
    rw [isolated] at validIso
    obtain ⟨-, all⟩ := validIso
    exact all a (by rw [atomsB]; exact member)
  obtain ⟨complete, serialFaithful⟩ := prefix_remainder_portsB output leaf select noTwo n bound
  have seesFaithful := prefix_remainder_seesB output leaf select noTwo n bound
  obtain ⟨shape, read1, read7⟩ := fortyFour_certificate_of_remainderB
    (output.word.trace leaf.1).target_wellFormed (targetFullCore output leaf)
    (output_target_noTwoCore output leaf noTwo)
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n) serialFaithful seesFaithful
    complete X fortyFour n1 n2 different atomsX e1 e7 free1 own1 free7 own7 becomes rest deadIff
    (by rw [← atomsB]; exact disjoint) (fun y => by rw [← atomsB]; exact image y) four _
    (by ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, atomsB]) unaffected
  exact ⟨shape, by rw [read1, read7]; exact positionsNear,
    by rw [read1, read7]; exact velocitiesNear⟩

/-- **The regularity-free certificate of the terminal piece of a first
`{44}`.** When the first run component of the leaf is a `{44}`, the terminal
remainder carries exactly its atoms; the terminal piece carries
`FortyFourShapeRFB`, and the target ports read by its two free ports satisfy
the two near conditions of Definition 9.4(3d) throughout the restriction. -/
theorem terminal_fortyFour_certificateRFB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) (ff : X.IsFortyFour) :
    ∃ shape : FortyFourShapeRFB (terminalPieceB output leaf select noTwo),
      (goodnessContext input output.word leaf).PositionsNear
          ((output.word.target leaf.1).incidence.portEdge
            ((terminalRemainderB output leaf select noTwo).port
              (generalCutOutputPortEquiv (terminalRemainderB output leaf select noTwo).data
                (terminalRemainderB output leaf select noTwo).wf ∅ false shape.first).val))
          ((output.word.target leaf.1).incidence.portEdge
            ((terminalRemainderB output leaf select noTwo).port
              (generalCutOutputPortEquiv (terminalRemainderB output leaf select noTwo).data
                (terminalRemainderB output leaf select noTwo).wf ∅ false shape.last).val)) ∧
      (goodnessContext input output.word leaf).VelocitiesNearWeak
          ((output.word.target leaf.1).incidence.portEdge
            ((terminalRemainderB output leaf select noTwo).port
              (generalCutOutputPortEquiv (terminalRemainderB output leaf select noTwo).data
                (terminalRemainderB output leaf select noTwo).wf ∅ false shape.first).val))
          ((output.word.target leaf.1).incidence.portEdge
            ((terminalRemainderB output leaf select noTwo).port
              (generalCutOutputPortEquiv (terminalRemainderB output leaf select noTwo).data
                (terminalRemainderB output leaf select noTwo).wf ∅ false shape.last).val)) := by
  obtain ⟨-, n1, n2, different, atomsX, e1, e7, free1, own1, free7, own7, becomes, positionsNear,
    velocitiesNear⟩ := classified_good_fortyFourB output leaf lookup ff
  obtain ⟨planRest, plan⟩ := refinePlanB_eq_cons_of_isolated output leaf select lookup (Or.inr ff)
  have dropEq : (refinePlanB select (outputMolecule output.word leaf)).reverse.drop
      (terminalIndexB output leaf select) =
        [(⟨X.atoms, .isolated, false, 0⟩ : BlockB (output.word.target leaf.1).incidence)] := by
    unfold terminalIndexB
    rw [plan, List.reverse_cons, List.length_cons, Nat.add_sub_cancel]
    exact List.drop_left' (by simp)
  obtain ⟨-, image, -⟩ := prefixBuildB_of_lt output leaf select noTwo
    (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)
  rw [dropEq] at image
  have imageX : ∀ y, y ∈ X.atoms ∪ (∅ : Finset (output.word.target leaf.1).incidence.Atom) ↔
      y ∈ Set.range (terminalRemainderB output leaf select noTwo).atom := by
    intro y
    have read := image y
    simp only [atomsOfB, Finset.union_empty] at read
    simpa only [Finset.union_empty] using read
  have deadIff : ∀ e, X.dead e ↔
      ∃ a ∈ (∅ : Finset (output.word.target leaf.1).incidence.Atom),
        a ∈ (output.word.target leaf.1).incidence.segmentAtoms e := fun e =>
    dead_iff_earlierB output leaf lookup e
  have four : ∀ a ∈ X.atoms, (output.word.target leaf.1).incidence.degreeIn
      (Finset.univ \ (∅ : Finset (output.word.target leaf.1).incidence.Atom)) a = 4 := by
    intro a _
    rw [Finset.sdiff_empty]
    exact degreeIn_univ_of_isFull
      (output.word.trace leaf.1).target_wellFormed.atomsHaveTwoTopPorts
      (output.word.trace leaf.1).target_wellFormed.atomsHaveTwoBottomPorts
      (targetFullCore output leaf) a
  have selEq : (∅ : Finset (terminalRemainderB output leaf select noTwo).data.incidence.Atom) =
      Finset.univ.filter
        (fun a => (terminalRemainderB output leaf select noTwo).atom a ∉ X.atoms) := by
    ext a
    simp only [Finset.notMem_empty, false_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not]
    have member := (imageX ((terminalRemainderB output leaf select noTwo).atom a)).mpr ⟨a, rfl⟩
    simpa only [Finset.union_empty] using member
  obtain ⟨complete, serialFaithful⟩ := prefix_remainder_portsB output leaf select noTwo
    (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)
  have seesFaithful := prefix_remainder_seesB output leaf select noTwo
    (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)
  obtain ⟨shape, read1, read7⟩ := fortyFour_certificate_of_remainderB
    (output.word.trace leaf.1).target_wellFormed (targetFullCore output leaf)
    (output_target_noTwoCore output leaf noTwo) (terminalRemainderB output leaf select noTwo)
    serialFaithful seesFaithful complete X ff n1 n2 different atomsX e1 e7 free1 own1 free7 own7
    becomes ∅ deadIff (Finset.disjoint_empty_right _) imageX four ∅ selEq
    (terminal_unaffectedB output leaf select noTwo)
  exact ⟨shape, by rw [read1, read7]; exact positionsNear,
    by rw [read1, read7]; exact velocitiesNear⟩

end Blocks

/-! ## The transfers -/

section Transfers

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The (9.49) near conditions at two piece ports give the near support of
the prefix lift**: on the support of the lift the parent reads a restriction
state at every remainder port, and the piece reads the parent through the
unaffected cut. -/
theorem fortyFour_near_of_portsB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
        selection))
    (a b : (prefixPieceB output leaf select noTwo n selection).incidence.Port)
    (positionsNear : (goodnessContext input output.word leaf).PositionsNear
      ((output.word.target leaf.1).incidence.portEdge
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port
          (generalCutOutputPortEquiv (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false
            a).val))
      ((output.word.target leaf.1).incidence.portEdge
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port
          (generalCutOutputPortEquiv (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false
            b).val)))
    (velocitiesNear : (goodnessContext input output.word leaf).VelocitiesNearWeak
      ((output.word.target leaf.1).incidence.portEdge
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port
          (generalCutOutputPortEquiv (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false
            a).val))
      ((output.word.target leaf.1).incidence.portEdge
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port
          (generalCutOutputPortEquiv (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false
            b).val))) :
    ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv n bound scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection d parent ∈
          fortyFourNearEvent p.epsilon
            ((prefixPieceB output leaf select noTwo n selection).incidence.portEdge a)
            ((prefixPieceB output leaf select noTwo n selection).incidence.portEdge b) := by
  intro scalar parent nonzero
  obtain ⟨z, member, read⟩ := prefix_port_phaseB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive q ell before highest T horizon
      Bq BqNonnegative solutionBound alpha Cv n bound scalar parent nonzero
  show _ ∧ _
  rw [isolated_piece_phaseB (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection unaffected parent,
    isolated_piece_phaseB (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection unaffected parent,
    Section92ActualGoodFourTransferB.isolatedPieceEdgeB_portEdge
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection unaffected a,
    Section92ActualGoodFourTransferB.isolatedPieceEdgeB_portEdge
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection unaffected b,
    read, read]
  exact ⟨positionsNear z member, velocitiesNear z member⟩

/-- **The named `{44}` node transfers of the fold, from the run**
(`FortyFourTransfersB`), with the cost `ε^υ |log ε|^K` of (9.49), below the
threshold `goodFortyFourThreshold d τ`. -/
theorem fortyFourTransfersB_of_run
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv Cx : ℝ)
    (small : p.epsilon ≤ Real.exp (-(goodFortyFourThreshold d input.tau)))
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx) :
    FortyFourTransfersB p hd two f0 finite output leaf select noTwo beta Bq gamma q ell before
      highest Cv Cx := by
  intro alpha choices orientations schedule theta n more B block isolated notFour
  obtain ⟨selection, unaffected, nodeEq, shape, positionsNear, velocitiesNear⟩ :=
    fortyFour_node_certificateB output leaf select noTwo n more B block isolated notFour
  exact actual_prefix_isolated_good_fortyFour_transferRFB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q
    ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n more selection
    unaffected nodeEq shape small Cx radiusBound
    (fortyFour_near_of_portsB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta tau_same beta betaPositive q ell before highest T horizon Bq BqNonnegative
      solutionBound alpha Cv n (Or.inl (Nat.lt_of_succ_lt more)) selection unaffected shape.first
      shape.last positionsNear velocitiesNear)

/-- **The named uniform `{44}` node transfers of the fold, from the run**
(`FortyFourUniformTransfersB`): every measurable weight `H ≤ 1`, with the
cost of (9.49). -/
theorem fortyFourUniformTransfersB_of_run
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv Cx : ℝ)
    (small : p.epsilon ≤ Real.exp (-(goodFortyFourThreshold d input.tau)))
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx) :
    Section92ActualLinkDispatchB.FortyFourUniformTransfersB p hd two f0 finite output leaf select
      noTwo beta Bq gamma q ell before highest Cv Cx := by
  intro alpha choices orientations schedule theta n more B block isolated notFour
  obtain ⟨selection, unaffected, nodeEq, shape, positionsNear, velocitiesNear⟩ :=
    fortyFour_node_certificateB output leaf select noTwo n more B block isolated notFour
  exact uniform_isolated_good_fortyFour_transferRFB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q
    ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n more selection
    unaffected nodeEq shape small Cx radiusBound
    (fortyFour_near_of_portsB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta tau_same beta betaPositive q ell before highest T horizon Bq BqNonnegative
      solutionBound alpha Cv n (Or.inl (Nat.lt_of_succ_lt more)) selection unaffected shape.first
      shape.last positionsNear velocitiesNear)

/-- **The terminal transfer of a first `{44}`, from the run** (no
regularity): cost `ε^υ |log ε|^K` times the empty-end masses. -/
theorem terminal_fortyFour_transferRFB_of_first
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp
      (-(max (goodFortyFourThreshold d input.tau) (emptyThreshold d))))
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) (ff : X.IsFortyFour) :
    PrefixTerminalTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv
      (ENNReal.ofReal (p.epsilon ^ RawIncidence.upsilon d *
          |Real.log p.epsilon| ^ goodFortyFourLogExponent d Cx Cv *
        emptyEndMass d p.epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) := by
  obtain ⟨shape, positionsNear, velocitiesNear⟩ :=
    terminal_fortyFour_certificateRFB output leaf select noTwo lookup ff
  exact terminal_good_fortyFour_transferRFB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
    highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound small shape
    (fortyFour_near_of_portsB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta tau_same beta betaPositive q ell before highest T horizon Bq BqNonnegative
      solutionBound alpha Cv (terminalIndexB output leaf select)
      (terminalIndexB_guard output leaf select) ∅ (terminal_unaffectedB output leaf select noTwo)
      shape.first shape.last positionsNear velocitiesNear)

/-- **The weighted terminal transfer of a first `{44}`, from the run** (no
regularity): every measurable weight `H ≤ 1`, with the same cost. -/
theorem weighted_terminal_fortyFour_transferRFB_of_first
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp
      (-(max (goodFortyFourThreshold d input.tau) (emptyThreshold d))))
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) (ff : X.IsFortyFour) :
    PrefixTerminalUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv
      (ENNReal.ofReal (p.epsilon ^ RawIncidence.upsilon d *
          |Real.log p.epsilon| ^ goodFortyFourLogExponent d Cx Cv *
        emptyEndMass d p.epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) := by
  obtain ⟨shape, positionsNear, velocitiesNear⟩ :=
    terminal_fortyFour_certificateRFB output leaf select noTwo lookup ff
  exact weighted_terminal_good_fortyFour_transferRFB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
    before highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound small shape
    (fortyFour_near_of_portsB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta tau_same beta betaPositive q ell before highest T horizon Bq BqNonnegative
      solutionBound alpha Cv (terminalIndexB output leaf select)
      (terminalIndexB_guard output leaf select) ∅ (terminal_unaffectedB output leaf select noTwo)
      shape.first shape.last positionsNear velocitiesNear)

/-- **The terminal of a leaf whose first run component is a `{44}`, with its
(9.78) bound** (the `{44}` case of `exists_terminal_transfer_and_boundB`,
without `FortyFourShapeB`): below the terminal threshold there is one cost
`t`, the same at every lattice label, choice, orientation, schedule and angle,
with the terminal transfer and the uniform weighted terminal transfer of cost
`t`, and `t` satisfies `TerminalBoundB` for every `c₁ ≥ 1` and
`K₁ ≥ max 0 terminalLogExponent`, provided every good empty end is paid by an
initial-gain mark. -/
theorem exists_terminal_fortyFour_transfer_and_boundRFB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp (-(terminalThreshold d input.tau)))
    (linkedEmptyPaid : goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) (ff : X.IsFortyFour) :
    ∃ t : ℝ≥0∞,
      (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
        PrefixTerminalTransferB p hd two f0 finite output leaf select noTwo choices orientations
            schedule theta beta Bq gamma q ell before highest alpha Cv t ∧
          PrefixTerminalUniformTransferB p hd two f0 finite output leaf select noTwo choices
            orientations schedule theta beta Bq gamma q ell before highest alpha Cv t) ∧
      ∀ c₁ K₁ : ℝ, 1 ≤ c₁ → 0 ≤ K₁ → terminalLogExponent d Cx Cv ≤ K₁ →
        TerminalBoundB output leaf select c₁ K₁ t := by
  have positive := p.epsilon_positive
  have thresholdOne : 1 ≤ terminalThreshold d input.tau :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have logOne : 1 ≤ |Real.log p.epsilon| :=
    thresholdOne.trans (le_abs_log_of_le_exp positive small)
  have epsilonOne : p.epsilon ≤ 1 :=
    small.trans (Real.exp_le_one_iff.mpr (by linarith))
  have emptyThresholdLe : emptyThreshold d ≤ terminalThreshold d input.tau :=
    (le_max_right _ _).trans (le_max_right _ _)
  have fortyFourThresholdLe : goodFortyFourThreshold d input.tau ≤
      terminalThreshold d input.tau :=
    (le_max_left _ _).trans (le_max_right _ _)
  have pairSmall : p.epsilon ≤ Real.exp
      (-(max (goodFortyFourThreshold d input.tau) (emptyThreshold d))) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le fortyFourThresholdLe emptyThresholdLe)))
  have farNonnegative : 0 ≤ p.epsilon ^ RawIncidence.upsilon d := Real.rpow_nonneg positive.le _
  have logNonnegative : ∀ K : ℝ, 0 ≤ |Real.log p.epsilon| ^ K := fun K =>
    Real.rpow_nonneg (abs_nonneg _) K
  refine ⟨_, fun alpha choices orientations schedule theta =>
    ⟨terminal_fortyFour_transferRFB_of_first p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound pairSmall lookup ff,
    weighted_terminal_fortyFour_transferRFB_of_first p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound pairSmall
      lookup ff⟩,
    fun c₁ K₁ one_le_c₁ _ exponent => ?_⟩
  exact terminal_bound_of_blockB output leaf select positive epsilonOne logOne c₁ K₁ one_le_c₁
    Cx Cv (((le_max_right _ _).trans (le_max_right _ _)).trans exponent) linkedEmptyPaid _
    (mul_nonneg farNonnegative (logNonnegative _))
    (terminal_fortyFour_blockB output leaf select lookup ff positive epsilonOne logOne c₁ K₁
      one_le_c₁ Cx Cv (((le_max_left _ _).trans (le_max_right _ _)).trans exponent))

end Transfers

end

end Boltzmann.Estimates.Section92ActualFortyFourTransfersDerivedB
