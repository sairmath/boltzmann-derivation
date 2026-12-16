module

public import Boltzmann.Estimates.Prop97C12RecLargeSameOwnerJOneChoiceThreeActualCountsRun
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop97ActualSelectedLayerRootPaidCompletion
public import Boltzmann.Estimates.Prop97ActualUniformChoiceOneGoodCount
public import Boltzmann.Estimates.Prop1217ActualChoiceOneHeadStrongGeometry

/-!
# Choices 1 and 3 for `J_1` in Case B (cc, P12.11 / P12.5)

Locked arXiv:2408.07818v3, proof of Proposition 12.5, Choices 1 and 3
(printed pp. 133-134), applied to the exceptional `{33A}` pairs `J_1` of
Reduction 1 that lie in the selected layer `ℓ1` of Proposition 12.11.

The layer `ℓ1` is not refined on the recollision-large prefix, so it may carry
cycles.  Choice 1 (one good `{44}` per component carrying a pair) is the
published family run; Choice 3 is FRONT's counted run on the same components,
whose loss `2(X + Γ Y)` keeps the positive clusters `Y` of their owners.
Both runs are packed into the published Choice13 record (its loss fields hold
with any cap at least `|J_1|`) and completed by the UP/DOWN complement of the
selected components (`q97_actual_uniform_choice13_completion`).  The better of
the two runs gives one complete tally with

* `υ/2 · X - d S ≤ υ/2 · #good - d #{4}` (Choice 1), and
* `υ/2 (|J_1| - 2(X + Γ Y)) - d X - d S ≤ υ/2 · #good - d #{4}` (Choice 3),

where `X` counts the selected components and `S` bounds the complement's `{4}`.

Nonclaims: Choice 2, the comparison of the choices and every payment are
outside this file.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open Boltzmann.HardSphere
open scoped BigOperators

noncomputable section

/-- Uniform strong ports restrict to a smaller support. -/
theorem c12_actualUniformStrongPairPorts_mono {M : RawIncidence} {d : ℕ}
    {D : M.SplittingData d} {small large : Set (Definition94Variables d M)}
    (inside : small ⊆ large) {n n' : M.Atom}
    (certificate : M.ActualUniformStrongPairPorts D large n n') :
    M.ActualUniformStrongPairPorts D small n n' := by
  obtain ⟨different, e, e', owner, owner', shape, free, free', regular, regular',
    after, nearX, nearV⟩ := certificate
  exact ⟨different, e, e', owner, owner', shape, free, free', regular, regular',
    after, fun z member => nearX z (inside member), fun z member => nearV z (inside member)⟩

/-- **Choices 1 and 3 on the `J_1` components, completed, with no `{33B}` piece.** -/
theorem c12_recLarge_jOne_choice13_completion_noB
    {parameters : MoleculeData.Definition320Parameters}
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (forests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed layer)
    (input : QualifiedSourceInput source family d epsilon)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (caps : ∀ cluster : source.molecule.data.ExactLayerCluster one,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed one cluster ≤
        (parameters.recollisionCap : ℤ))
    (Y : Finset N.data.incidence.Atom)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (epsilonRead : originalD.eps = epsilon) :
    let F := generalCutOutputData N.data N.wellFormed Y true
    let frame := c12RecLargeFrameWord source d N trace
    let old : Leaf frame := ⟨OperationTree.Branch.leaf, OperationTree.Branch.leaf⟩
    let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input frame old)
    let nativeSupport : Set (Definition94Variables d F.incidence) :=
      (q1217ActualOutputState N.data N.wellFormed Y true d ∘ trace.stateTransport) ''
        originalBase
    let currentD := q1218_actual_prefix_splittingData trace originalD
    ∀ (actualT : F.incidence.proposition1217Tally)
      (tree : OperationTree F.incidence (Definition94Variables d F.incidence))
      (refined : tree.Branch),
    let output := refined.run ⟨q1217TallyComponents actualT, nativeSupport⟩
    let originalCell := (q1217ActualOutputState N.data N.wellFormed Y true d) ⁻¹'
      output.restriction
    let physicalCell := (trace.stateTransport '' originalBase) ∩ originalCell
    ∀ J : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
      (∀ pr ∈ J, pr.1 ∈ Y ∧ pr.2 ∈ Y ∧
        N.data.layers.atomLayer pr.1 = N.data.layers.atomLayer pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
        N.data.incidence.ActualUniformStrongPairPorts currentD originalCell pr.1 pr.2) →
      (∀ pr ∈ J, ∀ pr' ∈ J, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) →
    let J1 := J.filter (fun pr => (N.data.layers.atomLayer pr.1).val = one.val)
    let targetOne := AtomLayer.cast trace.bounds_eq one
    let Component := N.data.incidence.BondComponent (N.data.layers.atomsAt targetOne)
    let carrier := fun c : Component =>
      N.data.incidence.componentOfClass (N.data.layers.atomsAt targetOne) c
    ∀ (support : Set (Definition94Variables d N.data.incidence)),
      support ⊆ physicalCell → N.data.incidence.SegmentConstant support →
      support.Nonempty → J1.Nonempty →
    ∀ gain : InitialGainSet N.data,
    let ctx : GoodnessContext d N.data.incidence :=
      ⟨epsilon, support, N.data.links, N.data.layers⟩
    let upper := Finset.univ.filter
      (fun a : N.data.incidence.Atom => targetOne.1 < (N.data.layers.atomLayer a).1)
    ∃ (selected : Finset Component) (owner : Component → N.data.ExactLayerComponent targetOne)
      (T : N.data.incidence.proposition1217Tally),
      Set.InjOn owner selected ∧
      (∀ c ∈ selected, ∀ a ∈ carrier c,
        ∀ line : N.data.ExactLayerLine targetOne,
          N.data.incidence.AtomOnLine a line.val →
          N.data.exactLayerComponentOfLine targetOne line = owner c) ∧
      (∀ c ∈ selected, ∃ pr ∈ J1, pr.1 ∈ carrier c ∧ pr.2 ∈ carrier c) ∧
      T.start = Finset.univ ∧
      (∀ i X, (q1217TallyComponents T)[i]? = some X →
        InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take i) X ∨
          InitialGainGoodness.Component.IsNormal gain ctx ((q1217TallyComponents T).take i) X ∨
            GoodnessContext.IsBad X) ∧
      (∀ X ∈ q1217TallyComponents T, ¬ X.IsThirtyThreeB) ∧
      let X := selected.card
      let Ypos := ∑ c ∈ selected, ((C12ChoiceTwo.positiveClusters source.molecule one).filter
        (fun cluster => C12ChoiceTwo.clusterOwner source.molecule N trace one cluster =
          owner c)).card
      let S := N.data.incidence.bondComponentNumber upper +
        (Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
          (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
            N.data.incidence.degreeIn Finset.univ a = 4) ∧
          N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆
            Finset.univ \ selected.biUnion carrier)).card
      let good := ctx.goodCount (q1217TallyComponents T)
      upsilon d / 2 * (X : ℝ) - (d : ℝ) * (S : ℝ) ≤
          upsilon d / 2 * (good : ℝ) - (d : ℝ) * (T.fourCount : ℝ) ∧
        upsilon d / 2 * ((J1.card : ℝ) - 2 * ((X : ℝ) +
            (parameters.recollisionCap : ℝ) * (Ypos : ℝ))) -
          (d : ℝ) * (X : ℝ) - (d : ℝ) * (S : ℝ) ≤
          upsilon d / 2 * (good : ℝ) - (d : ℝ) * (T.fourCount : ℝ) := by
  classical
  intro F frame old originalBase nativeSupport currentD actualT tree refined output originalCell
    physicalCell J evidence apart J1 targetOne Component carrier support inside constant
    supportNonempty J1Nonempty gain ctx upper
  have full : N.data.IsFull := trace.target_isFull input.full
  have regular : N.data.incidence.IsRegular := N.data.incidence.isRegular_of_isFull full
  have noTwo : N.data.incidence.NoTwoOvSegments := trace.noTwoOvSegments sourceNoTwo
  have currentEps : currentD.eps = epsilon := epsilonRead
  have cellInside : support ⊆ originalCell := fun z member => (inside member).2
  have onLayer : ∀ pr ∈ J1, N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq one := by
    intro pr member
    apply Subtype.ext
    simpa only [AtomLayer.val_cast] using (Finset.mem_filter.mp member).2
  have uniform : ∀ pr ∈ J1,
      N.data.incidence.ActualUniformStrongPairPorts currentD support pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 := by
    intro pr member
    have facts := evidence pr (Finset.mem_filter.mp member).1
    exact ⟨c12_actualUniformStrongPairPorts_mono cellInside facts.2.2.2.2, facts.2.2.2.1⟩
  obtain ⟨z, zIn⟩ := supportNonempty
  let pointD := q1217PhysicalStateData currentD z
  have pointEvidence : ∀ pr ∈ J1,
      N.data.incidence.definition124IsStronglyDegenerate N.data.layers pointD pr.1 pr.2 ∧
      N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
      (GoodnessContext.mk pointD.eps {((fun e => (pointD.x e, pointD.v e)), pointD.t)}
        N.data.links N.data.layers : GoodnessContext d N.data.incidence).ChoiceThreePortPair
          pr.1 pr.2 := by
    intro pr member
    obtain ⟨certificate, primitive⟩ := uniform pr member
    have evaluated := certificate.atState z zIn
    exact ⟨q1217_actual_strong_pair_ports_strongly_degenerate
        N.data N.wellFormed regular pointD primitive evaluated,
      primitive, q1217_actual_strong_pair_ports_choice_three N.data pointD evaluated⟩
  obtain ⟨selected, fiber, pair, runs, ledger, oneRun,
    cardinal, owners, covers, fiberDisjoint, oneFacts,
    cardG, selectFamily, selectTerminal, ledgerSet, ledgerNodup, masks,
    oneStart, oneEnd, oneFour, oneCount, oneSteps, oneCuts, oneRaw, oneNormal, oldHeads⟩ :=
    q1217_completed_original_family_choice_one_run_of_source_forests source.molecule N forests
      trace one regular full noTwo pointD J1 onLayer pointEvidence
  obtain ⟨owner, ownerInjective, ownerLines, threeData⟩ :=
    c12_recLarge_same_owner_jOne_choiceThree_actual_counts_run_of_facts
      (parameters := parameters) sourceNoTwo forests input N trace one caps Y originalD
      epsilonRead actualT tree refined J evidence apart selected fiber cardinal owners
  obtain ⟨_nativeT, _part, threeRun, _partFacts, threeStart, threeEnd, _threeSum, threeFour,
    threeCuts, threeShapes, _threeProgram, _reflected, threeCredit⟩ := threeData
  have nonemptySelected : selected.Nonempty := by
    obtain ⟨pr, member⟩ := J1Nonempty
    obtain ⟨c, cIn, _⟩ := covers pr member
    exact ⟨c, cIn⟩
  have selectedPositive : 1 ≤ selected.card := Finset.card_pos.mpr nonemptySelected
  have imageUnion : (selected.image carrier).biUnion id = selected.biUnion carrier := by
    rw [Finset.image_biUnion]
    rfl
  let L := N.data.layers.atomsAt targetOne
  have threeRaw : ∀ sa ∈ threeRun.steps,
      N.data.incidence.PieceIsTwo sa.1 sa.2 ∨ N.data.incidence.PieceIsThree sa.1 sa.2 ∨
        N.data.incidence.PieceIsFour sa.1 sa.2 ∨ N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases threeShapes sa member with two | three | four | pairA
    · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff N.data.incidence
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mp two)
    · exact Or.inr (Or.inl ((CutComponent.piece_remainderOf_isThree_iff N.data.incidence
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mp three))
    · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff N.data.incidence
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mp four)))
    · exact Or.inr (Or.inr (Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff
        N.data.incidence N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular
        sa.1 sa.2).mp pairA)))
  have familyBound : J1.card ≤
      (GoodnessContext.mk currentD.eps support N.data.links N.data.layers :
        GoodnessContext d N.data.incidence).goodCount
        (threeRun.steps.map (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) +
        (2 * J1.card + 2) * selected.card := by
    have big : 2 * J1.card + 2 ≤ (2 * J1.card + 2) * selected.card :=
      Nat.le_mul_of_pos_right _ selectedPositive
    calc J1.card ≤ 2 * J1.card + 2 := by omega
      _ ≤ (2 * J1.card + 2) * selected.card := big
      _ ≤ _ := Nat.le_add_left _ _
  have localGain : upsilon d ^ 2 /
      (8 * (upsilon d * ((J1.card : ℝ) + 1) + (d : ℝ))) * (J1.card : ℝ) ≤
      max (upsilon d / 2 * (selected.card : ℝ))
        (proposition1217Gain d
          ((GoodnessContext.mk currentD.eps support N.data.links N.data.layers :
            GoodnessContext d N.data.incidence).goodCount
            (threeRun.steps.map (fun sa =>
              (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2))) threeRun.fourCount) := by
    apply le_max_of_le_left
    have uPos := upsilon_pos d
    have jNonneg : (0 : ℝ) ≤ (J1.card : ℝ) := Nat.cast_nonneg _
    have dNonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
    have sOne : (1 : ℝ) ≤ (selected.card : ℝ) := by exact_mod_cast selectedPositive
    have denominator : 0 < 8 * (upsilon d * ((J1.card : ℝ) + 1) + (d : ℝ)) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ denominator]
    nlinarith only [uPos, jNonneg, dNonneg, sOne, mul_pos uPos uPos,
      mul_nonneg (mul_nonneg uPos.le uPos.le) jNonneg, mul_nonneg uPos.le dNonneg,
      mul_le_mul_of_nonneg_left sOne (mul_nonneg uPos.le (by positivity :
        (0 : ℝ) ≤ upsilon d * ((J1.card : ℝ) + 1) + (d : ℝ)))]
  let result : ActualUniformOriginalChoice13Runs N.data L currentD support J1 J1.card :=
    { selected := selected
      fiber := fiber
      pair := pair
      oneParts := runs
      ledger := ledger
      one := oneRun
      three := threeRun
      fiberCardinality := cardinal
      fiberOwners := owners
      fiberCovers := covers
      fiberDisjoint := fiberDisjoint
      pairFacts := by
        intro c hc
        obtain ⟨pairMember, _strong, primitive, _port, start, remaining, four, head,
          fortyFour, count, tail, cuts⟩ := oneFacts c hc
        exact ⟨pairMember, (uniform (pair c) ((owners c hc).2.1 pairMember)).1, primitive,
          start, remaining, four, head, fortyFour, count, tail, cuts⟩
      carrierCardinality := cardG
      selectFamily := selectFamily
      selectTerminal := selectTerminal
      ledgerComponents := ledgerSet
      ledgerNodup := ledgerNodup
      ledgerMasks := masks
      oneStart := oneStart
      oneEnd := oneEnd
      oneFour := oneFour
      oneCount := oneCount
      oneSteps := oneSteps
      oneCuts := oneCuts
      oneRaw := oneRaw
      oneNormal := oneNormal
      heads := by
        intro entry member
        obtain ⟨inSteps, raw44, piece44⟩ := oldHeads entry member
        have entrySelected := (masks entry member).1
        have pairMember := (oneFacts entry.1 entrySelected).1
        have facts := uniform (pair entry.1) ((owners entry.1 entrySelected).2.1 pairMember)
        exact ⟨facts.1, facts.2, inSteps, raw44, piece44⟩
      threeStart := threeStart
      threeEnd := by
        change threeRun.remaining = Finset.univ \ (selected.image carrier).biUnion id
        rw [imageUnion]
        exact threeEnd
      threeFour := threeFour
      threeCuts := by
        intro sa member
        change sa.2 ⊆ (selected.image carrier).biUnion id
        rw [imageUnion]
        exact threeCuts sa member
      threeRaw := threeRaw
      threeNormal := threeShapes
      familyBound := familyBound
      localGain := localGain }
  have choiceOne := q97_actual_uniform_choice_one_goodCount N.data N.wellFormed regular L
    currentD support J1 J1.card result
  obtain ⟨suffix, T, _chosenRemaining, _suffixStart, start, _steps, four, suffixBudget,
      _suffixShapes, classified, good, noB⟩ :=
    q97_actual_uniform_choice13_completion_noB N full noTwo J1.card targetOne currentD support J1
      result gain
  have chosenFacts := actual_native_primitive_port_choice13_run_program result
  let chosen := actualNativePrimitivePortChoice13Run result
  let piece := fun sa : Finset N.data.incidence.Atom × Finset N.data.incidence.Atom =>
    (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2
  have maxEq := chosenFacts.2.2.2.2.2
  simp only [proposition1217Gain] at maxEq
  rw [currentEps] at maxEq classified good choiceOne
  have threeRestrict := section14_goodCount_restrict epsilon (small := support) (large := physicalCell)
    inside N.data.links N.data.layers (threeRun.steps.map piece)
  rw [imageUnion] at suffixBudget
  refine ⟨selected, owner, T, ownerInjective, ownerLines, ?_, start, classified, noB, ?_⟩
  · intro c hc
    obtain ⟨pr, prMember⟩ := (owners c hc).1
    exact ⟨pr, (owners c hc).2.1 prMember, (owners c hc).2.2 pr prMember⟩
  intro X Ypos S goodT
  have uPos := upsilon_pos d
  have halfPos : 0 ≤ upsilon d / 2 := by positivity
  have dNonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  have goodReal : ((GoodnessContext.mk epsilon support N.data.links N.data.layers :
      GoodnessContext d N.data.incidence).goodCount (chosen.steps.map piece) : ℝ) ≤ (goodT : ℝ) := by
    exact_mod_cast good
  have fourReal : (T.fourCount : ℝ) = (chosen.fourCount : ℝ) + (suffix.fourCount : ℝ) := by
    exact_mod_cast four
  have suffixReal : (suffix.fourCount : ℝ) ≤ (S : ℝ) := by exact_mod_cast suffixBudget
  have oneReal : (X : ℝ) ≤ ((GoodnessContext.mk epsilon support N.data.links N.data.layers :
      GoodnessContext d N.data.incidence).goodCount (oneRun.steps.map piece) : ℝ) := by
    exact_mod_cast choiceOne
  have oneFourReal : (oneRun.fourCount : ℝ) = 0 := by exact_mod_cast oneFour
  have threeReal : (J1.card : ℝ) ≤ ((GoodnessContext.mk epsilon support N.data.links N.data.layers :
      GoodnessContext d N.data.incidence).goodCount (threeRun.steps.map piece) : ℝ) +
      2 * ((X : ℝ) + (parameters.recollisionCap : ℝ) * (Ypos : ℝ)) := by
    have combined := threeCredit.trans (Nat.add_le_add_right threeRestrict _)
    have cast : ((J1.card : ℕ) : ℝ) ≤ (((GoodnessContext.mk epsilon support N.data.links
        N.data.layers : GoodnessContext d N.data.incidence).goodCount (threeRun.steps.map piece) +
        2 * (selected.card + parameters.recollisionCap * Ypos) : ℕ) : ℝ) := by
      exact_mod_cast combined
    push_cast at cast
    exact cast
  have threeFourReal : (threeRun.fourCount : ℝ) ≤ (X : ℝ) := by exact_mod_cast threeFour
  have chosenGain := maxEq
  have firstLe := le_max_left
    (upsilon d / 2 * ((GoodnessContext.mk epsilon support N.data.links N.data.layers :
      GoodnessContext d N.data.incidence).goodCount (oneRun.steps.map piece) : ℝ) -
        (d : ℝ) * (oneRun.fourCount : ℝ))
    (upsilon d / 2 * ((GoodnessContext.mk epsilon support N.data.links N.data.layers :
      GoodnessContext d N.data.incidence).goodCount (threeRun.steps.map piece) : ℝ) -
        (d : ℝ) * (threeRun.fourCount : ℝ))
  have secondLe := le_max_right
    (upsilon d / 2 * ((GoodnessContext.mk epsilon support N.data.links N.data.layers :
      GoodnessContext d N.data.incidence).goodCount (oneRun.steps.map piece) : ℝ) -
        (d : ℝ) * (oneRun.fourCount : ℝ))
    (upsilon d / 2 * ((GoodnessContext.mk epsilon support N.data.links N.data.layers :
      GoodnessContext d N.data.incidence).goodCount (threeRun.steps.map piece) : ℝ) -
        (d : ℝ) * (threeRun.fourCount : ℝ))
  rw [← chosenGain] at firstLe secondLe
  have weightedGood := mul_le_mul_of_nonneg_left goodReal halfPos
  have weightedSuffix := mul_le_mul_of_nonneg_left suffixReal dNonneg
  have weightedOne := mul_le_mul_of_nonneg_left oneReal halfPos
  have weightedThreeCount := mul_le_mul_of_nonneg_left threeReal halfPos
  have weightedThreeFour := mul_le_mul_of_nonneg_left threeFourReal dNonneg
  rw [fourReal]
  constructor
  · rw [oneFourReal, mul_zero, sub_zero] at firstLe
    nlinarith only [firstLe, weightedGood, weightedSuffix, weightedOne]
  · nlinarith only [secondLe, weightedGood, weightedSuffix, weightedThreeCount, weightedThreeFour]

/-- **Choices 1 and 3 on the `J_1` components, completed.** -/
theorem c12_recLarge_jOne_choice13_completion
    {parameters : MoleculeData.Definition320Parameters}
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (forests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed layer)
    (input : QualifiedSourceInput source family d epsilon)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (caps : ∀ cluster : source.molecule.data.ExactLayerCluster one,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed one cluster ≤
        (parameters.recollisionCap : ℤ))
    (Y : Finset N.data.incidence.Atom)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (epsilonRead : originalD.eps = epsilon) :
    let F := generalCutOutputData N.data N.wellFormed Y true
    let frame := c12RecLargeFrameWord source d N trace
    let old : Leaf frame := ⟨OperationTree.Branch.leaf, OperationTree.Branch.leaf⟩
    let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input frame old)
    let nativeSupport : Set (Definition94Variables d F.incidence) :=
      (q1217ActualOutputState N.data N.wellFormed Y true d ∘ trace.stateTransport) ''
        originalBase
    let currentD := q1218_actual_prefix_splittingData trace originalD
    ∀ (actualT : F.incidence.proposition1217Tally)
      (tree : OperationTree F.incidence (Definition94Variables d F.incidence))
      (refined : tree.Branch),
    let output := refined.run ⟨q1217TallyComponents actualT, nativeSupport⟩
    let originalCell := (q1217ActualOutputState N.data N.wellFormed Y true d) ⁻¹'
      output.restriction
    let physicalCell := (trace.stateTransport '' originalBase) ∩ originalCell
    ∀ J : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
      (∀ pr ∈ J, pr.1 ∈ Y ∧ pr.2 ∈ Y ∧
        N.data.layers.atomLayer pr.1 = N.data.layers.atomLayer pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
        N.data.incidence.ActualUniformStrongPairPorts currentD originalCell pr.1 pr.2) →
      (∀ pr ∈ J, ∀ pr' ∈ J, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) →
    let J1 := J.filter (fun pr => (N.data.layers.atomLayer pr.1).val = one.val)
    let targetOne := AtomLayer.cast trace.bounds_eq one
    let Component := N.data.incidence.BondComponent (N.data.layers.atomsAt targetOne)
    let carrier := fun c : Component =>
      N.data.incidence.componentOfClass (N.data.layers.atomsAt targetOne) c
    ∀ (support : Set (Definition94Variables d N.data.incidence)),
      support ⊆ physicalCell → N.data.incidence.SegmentConstant support →
      support.Nonempty → J1.Nonempty →
    ∀ gain : InitialGainSet N.data,
    let ctx : GoodnessContext d N.data.incidence :=
      ⟨epsilon, support, N.data.links, N.data.layers⟩
    let upper := Finset.univ.filter
      (fun a : N.data.incidence.Atom => targetOne.1 < (N.data.layers.atomLayer a).1)
    ∃ (selected : Finset Component) (owner : Component → N.data.ExactLayerComponent targetOne)
      (T : N.data.incidence.proposition1217Tally),
      Set.InjOn owner selected ∧
      (∀ c ∈ selected, ∀ a ∈ carrier c,
        ∀ line : N.data.ExactLayerLine targetOne,
          N.data.incidence.AtomOnLine a line.val →
          N.data.exactLayerComponentOfLine targetOne line = owner c) ∧
      (∀ c ∈ selected, ∃ pr ∈ J1, pr.1 ∈ carrier c ∧ pr.2 ∈ carrier c) ∧
      T.start = Finset.univ ∧
      (∀ i X, (q1217TallyComponents T)[i]? = some X →
        InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take i) X ∨
          InitialGainGoodness.Component.IsNormal gain ctx ((q1217TallyComponents T).take i) X ∨
            GoodnessContext.IsBad X) ∧
      let X := selected.card
      let Ypos := ∑ c ∈ selected, ((C12ChoiceTwo.positiveClusters source.molecule one).filter
        (fun cluster => C12ChoiceTwo.clusterOwner source.molecule N trace one cluster =
          owner c)).card
      let S := N.data.incidence.bondComponentNumber upper +
        (Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
          (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
            N.data.incidence.degreeIn Finset.univ a = 4) ∧
          N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆
            Finset.univ \ selected.biUnion carrier)).card
      let good := ctx.goodCount (q1217TallyComponents T)
      upsilon d / 2 * (X : ℝ) - (d : ℝ) * (S : ℝ) ≤
          upsilon d / 2 * (good : ℝ) - (d : ℝ) * (T.fourCount : ℝ) ∧
        upsilon d / 2 * ((J1.card : ℝ) - 2 * ((X : ℝ) +
            (parameters.recollisionCap : ℝ) * (Ypos : ℝ))) -
          (d : ℝ) * (X : ℝ) - (d : ℝ) * (S : ℝ) ≤
          upsilon d / 2 * (good : ℝ) - (d : ℝ) * (T.fourCount : ℝ) := by
  intro F frame old originalBase nativeSupport currentD actualT tree refined output originalCell
    physicalCell J evidence apart J1 targetOne Component carrier support inside constant
    supportNonempty J1Nonempty gain ctx upper
  obtain ⟨selected, owner, T, injective, lines, pairs, start, classified, _noB, scores⟩ :=
    c12_recLarge_jOne_choice13_completion_noB sourceNoTwo forests input N trace one caps Y
      originalD epsilonRead actualT tree refined J evidence apart support inside constant
      supportNonempty J1Nonempty gain
  exact ⟨selected, owner, T, injective, lines, pairs, start, classified, scores⟩

end

end Boltzmann.HardSphere.Proposition97Qualified
