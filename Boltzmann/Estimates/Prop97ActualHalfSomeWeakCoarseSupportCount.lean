module

public import Boltzmann.Estimates.Prop97ActualHalfSomeWeakCellWord
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplitting
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamilySourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorNonweakProfileTalliesSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeakSourceClauses

/-!
# Same weak tally on all fine cells of a nonempty original fallback support

A real point of the original coarse support fixes a reference witness cell
of the already supplied tally. Every nonempty fine cell has its own count;
on an empty fine cell the same reference components and earlier histories
are corrected good by restriction to the empty set. The coarse point and
its genuine weak/small-G facts are retained before the fine-branch quantifier.
No tally, operation, physical datum or program is selected again. This does
not pay a fallback whose original coarse support itself is empty.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Proposition97Qualified

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem tally_cuts_cells_univ {M : RawIncidence} (V : Type)
    (T : M.proposition1217Tally) :
    Branch.cells (OperationTree.branchOfCuts M V (T.steps.map Prod.snd) 0) = Set.univ := by
  let branch := OperationTree.branchOfCuts M V (T.steps.map Prod.snd) 0
  let state : OperationTree.State M V :=
    ⟨CutMolecule.optional (CutComponent.remainderOf M T.start), Set.univ⟩
  have actual := q1217_actual_tally_operation V T Set.univ
  have restriction : (branch.run state).restriction = Set.univ :=
    congrArg (fun output : OperationTree.State M V => output.restriction) actual.2.2.2
  rw [Branch.run_restriction] at restriction
  simpa only [state, branch, Set.univ_inter] using restriction

private theorem old_good_count_le_corrected_restriction {data : MoleculeData} {d : ℕ}
    (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    (mol : data.incidence.CutMolecule) (restriction : Set (Definition94Variables d data.incidence))
    (subset : restriction ⊆ ctx.restriction) :
    ctx.goodCount mol ≤
      ((List.range mol.length).filter fun i => ∃ X, mol[i]? = some X ∧
        InitialGainGoodness.Component.IsGood gain
          ({ctx with restriction := restriction} : GoodnessContext d data.incidence)
          (mol.take i) X).length := by
  unfold GoodnessContext.goodCount
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro index _member oldGood
  simp only [decide_eq_true_eq] at oldGood ⊢
  obtain ⟨X, atX, good⟩ := oldGood
  exact ⟨X, atX, q1217_actual_corrected_good_restrict subset gain
    (InitialGainGoodness.Component.good_of_old gain ctx good)⟩

/-- A genuine coarse point pays every fine branch of this same program,
including the empty branches, with the actual inherited original gain. -/
theorem q97_actual_profile_weak_fallback_same_tally_coarse_support_count_of_input
    {parameters : MoleculeData.Definition320Parameters} {family : Family} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (_empty : R.deleted = ∅)
    (_ordered : ∀ a b : N.data.incidence.Atom, N.data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (regular : N.data.incidence.IsRegular) (_noTwo : N.data.incidence.NoTwoOvSegments)
    (_full : N.data.IsFull) (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d originalD.eps)
    (cTwo cThree : ℝ) :
    let Y := proposition1213Y R N.wellFormed.bondOrientation
      (q1213BoundaryLines N sel.boundary) sel.lineSet (some lowerLayer) sel.zetaU
    let V := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD
    ∀ (T : N.data.incidence.proposition1217Tally)
      (_whole : T.start = Finset.univ)
      (_shapes : ∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
      (_singletons : q1215SingletonsOn N.data.incidence T.steps V)
      (partMeasurable : ∀ code : Fin splitting.numCases,
        MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
          splitting.Part code state})
      (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
      (code : Fin splitting.numCases) (_phaseLeaf : phases code = .leaf),
    let oldWord := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
    ∀ branch : (CutStaged.normalize (phases code)).Branch,
    let oldLeaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
      partMeasurable phases code branch
    let oldSupport := input.support ∩ originalCell input oldWord oldLeaf
    (∀ x ∈ oldSupport,
      q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
        originalD cTwo cThree
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x)) →
    oldSupport.Nonempty →
    let currentD := q1218_actual_prefix_splittingData trace
      (q97ActualFreeSparseSourceData M.data originalD)
    let currentSupport := trace.stateTransport ''
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full '' oldSupport)
    let witnessSplitting := q1217ActualWeakAtomPortWitnessSplitting currentD
    let program := q1217ActualWeakAtomPortWitnessProgram currentD T
    let nativeGain := q1218ActualInitialGain trace gain
    ∃ x ∈ oldSupport,
      q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
        originalD cTwo cThree
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x) ∧
      Measurable witnessSplitting.subCase ∧
      witnessSplitting.numCases ≤ 7 ^ Fintype.card N.data.incidence.Atom ∧
      SplitCertified program ∧ program.subCases = witnessSplitting.numCases ∧
      ∀ outBranch : program.Branch,
        let cell := currentSupport ∩ Boltzmann.Molecule.RawIncidence.OperationTree.P818.Branch.cells outBranch
        let ctx : GoodnessContext d N.data.incidence :=
          ⟨originalD.eps, cell, N.data.links, N.data.layers⟩
        let state : OperationTree.State N.data.incidence
            (Definition73AllEdgeRealAssociatedVariables d N.data.incidence) :=
          ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), currentSupport⟩
        outBranch.Legal state ∧
        outBranch.run state = ⟨q1217TallyComponents T, cell⟩ ∧
        ctx.OnlyGoodNormalBad (q1217TallyComponents T) ∧
        cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
          2 * (((List.range (q1217TallyComponents T).length).filter fun i =>
            ∃ X, (q1217TallyComponents T)[i]? = some X ∧
              InitialGainGoodness.Component.IsGood nativeGain ctx
                ((q1217TallyComponents T).take i) X).length : ℝ) := by
  intro Y V A splitting T whole shapes singletons partMeasurable phases code phaseLeaf
    oldWord branch oldLeaf oldSupport dominance present currentD currentSupport witnessSplitting program nativeGain
  obtain ⟨x, member⟩ := present
  have packet := q97_actual_profile_weak_fallback_same_tally_cell_count_of_input
    M N gain trace R _empty _ordered sel lower lowerLayer selected regular _noTwo _full
    d originalD input cTwo cThree T whole shapes singletons partMeasurable phases code phaseLeaf
    branch dominance
  let point := trace.stateTransport
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x)
  let reference : program.Branch := .split (witnessSplitting.subCase point)
    (OperationTree.branchOfCuts N.data.incidence
      (Definition73AllEdgeRealAssociatedVariables d N.data.incidence) (T.steps.map Prod.snd) 0)
  let referenceCell := currentSupport ∩ Branch.cells reference
  let referenceCtx : GoodnessContext d N.data.incidence :=
    ⟨originalD.eps, referenceCell, N.data.links, N.data.layers⟩
  have referenceMember : point ∈ referenceCell := by
    refine ⟨⟨definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x,
      ⟨x, member, rfl⟩, rfl⟩, ?_⟩
    change point ∈ {z | witnessSplitting.Part (witnessSplitting.subCase point) z} ∩
      Branch.cells (OperationTree.branchOfCuts N.data.incidence
        (Definition73AllEdgeRealAssociatedVariables d N.data.incidence) (T.steps.map Prod.snd) 0)
    exact ⟨rfl, by rw [tally_cuts_cells_univ]; exact Set.mem_univ _⟩
  have referencePacket := packet.2.2.2.2 reference
  have referenceCount : cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
      2 * (referenceCtx.goodCount (q1217TallyComponents T) : ℝ) :=
    referencePacket.2.2.2.2 point referenceMember
  refine ⟨x, member, dominance x member, packet.1, packet.2.1, packet.2.2.1,
    packet.2.2.2.1, ?_⟩
  intro outBranch cell ctx state
  have actual := packet.2.2.2.2 outBranch
  refine ⟨actual.1, actual.2.1, actual.2.2.1, ?_⟩
  by_cases present : cell.Nonempty
  · obtain ⟨finePoint, fineMember⟩ := present
    have lowerBound := actual.2.2.2.2 finePoint fineMember
    have corrected := old_good_count_le_corrected_restriction nativeGain ctx
      (q1217TallyComponents T) ctx.restriction (Set.Subset.refl _)
    exact lowerBound.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr corrected) (by norm_num : (0 : ℝ) ≤ 2))
  · have emptyCell : cell = ∅ := Set.not_nonempty_iff_eq_empty.mp present
    have corrected := old_good_count_le_corrected_restriction nativeGain referenceCtx
      (q1217TallyComponents T) ∅ (Set.empty_subset _)
    have correctedHere : referenceCtx.goodCount (q1217TallyComponents T) ≤
        ((List.range (q1217TallyComponents T).length).filter fun i =>
          ∃ X, (q1217TallyComponents T)[i]? = some X ∧
            InitialGainGoodness.Component.IsGood nativeGain ctx
              ((q1217TallyComponents T).take i) X).length := by
      refine corrected.trans (Nat.le_of_eq ?_)
      congr 1
      apply List.filter_congr
      intro i _member
      apply decide_eq_decide.mpr
      simp only [ctx, emptyCell, referenceCtx]
    exact referenceCount.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr correctedHere) (by norm_num : (0 : ℝ) ≤ 2))

namespace Proposition97Qualified

private theorem profile_context_actual_coarse {M N : LabeledMolecule}
    (gain : InitialGainSet M.data) {d : ℕ} {family : Family} {epsilon : ℝ}
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d epsilon)
    (trace : ODeletionPrefix M.data N.data)
    (splitting : Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (partMeasurable : ∀ code, MeasurableSet {state | splitting.Part code state})
    (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin splitting.numCases) (branch : (CutStaged.normalize (phases code)).Branch) :
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
    let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting partMeasurable phases code branch
    goodnessContext input word leaf =
      (⟨epsilon, trace.stateTransport ''
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
          (input.support ∩ originalCell input word leaf)), N.data.links, N.data.layers⟩ :
        GoodnessContext d N.data.incidence) := by
  intro word leaf
  apply congrArg (fun cell =>
    (⟨epsilon, cell, N.data.links, N.data.layers⟩ : GoodnessContext d N.data.incidence))
  ext point
  constructor
  · rintro ⟨current, ⟨x, member, rfl⟩, read⟩
    refine ⟨definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x,
      ⟨x, member, rfl⟩, ?_⟩
    have chartRead : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (trace.target_isFull input.full) (stageMap trace input.full x) =
        trace.stateTransport
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x) :=
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (trace.target_isFull input.full)).apply_symm_apply _
    change definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (trace.target_isFull input.full) (stageMap trace input.full x) = point at read
    exact chartRead.symm.trans read
  · rintro ⟨original, ⟨x, member, rfl⟩, read⟩
    refine ⟨stageMap trace input.full x, ⟨x, member, rfl⟩, ?_⟩
    have chartRead : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (trace.target_isFull input.full) (stageMap trace input.full x) =
        trace.stateTransport
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x) :=
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (trace.target_isFull input.full)).apply_symm_apply _
    change definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (trace.target_isFull input.full) (stageMap trace input.full x) = point
    exact chartRead.trans read

/-- The same real coarse point and its static weak dominance are fixed
before all installed fine leaves. Empty fine restrictions retain the same
corrected-good credit; the original coarse support must actually be nonempty. -/
theorem q97_actual_profile_weak_fallback_installed_coarse_support_count_of_input
    {parameters : MoleculeData.Definition320Parameters} {family : Family} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b : N.data.incidence.Atom, N.data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d originalD.eps)
    (cTwo cThree : ℝ) :
    let Y := proposition1213Y R N.wellFormed.bondOrientation
      (q1213BoundaryLines N sel.boundary) sel.lineSet (some lowerLayer) sel.zetaU
    let V := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD
    ∀ (T : N.data.incidence.proposition1217Tally)
      (_whole : T.start = Finset.univ)
      (_shapes : ∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
      (_singletons : q1215SingletonsOn N.data.incidence T.steps V)
      (partMeasurable : ∀ code : Fin splitting.numCases, MeasurableSet {state | splitting.Part code state})
      (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
      (code : Fin splitting.numCases) (_phaseLeaf : phases code = .leaf),
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
    ∀ branch : (CutStaged.normalize (phases code)).Branch,
    let originalLeaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
      partMeasurable phases code branch
    (∀ x ∈ input.support ∩ originalCell input word originalLeaf,
      q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
        originalD cTwo cThree
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x)) →
    (input.support ∩ originalCell input word originalLeaf).Nonempty →
    ∃ x ∈ input.support ∩ originalCell input word originalLeaf,
      q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
        originalD cTwo cThree
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x) ∧
    ∀ (replacements : ∀ old : Leaf word, Option (word.target old.1).incidence.proposition1217Tally)
      (_wholeReplacements : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
      (leaf : Leaf (actualLeafWeakWitnessWord input word originalD replacements))
      (_sameOld : actualLeafWeakWitnessOldLeaf input word originalD replacements leaf = originalLeaf)
      (_replaced : replacements originalLeaf = some T),
    let next := actualLeafWeakWitnessWord input word originalD replacements
    leaf.2.Legal (initialState (next.target leaf.1)) ∧
      GainPaidOnce (epsilon := originalD.eps) next leaf ∧
      outputMolecule next leaf = q1217TallyComponents T ∧ Classified input next leaf ∧
      badCount next leaf = T.fourCount + GoodnessContext.emptyEndCount N.data.incidence ∧
      cTwo⁻¹ * (lower.rhoThird : ℝ) ≤ 2 * (goodComponentCount input next leaf : ℝ) := by
  intro Y V A splitting T whole shapes singletons partMeasurable phases code phaseLeaf word branch
    originalLeaf dominance present
  obtain ⟨x, member, weak, _measurable, _cases, _certified, _programCases, packets⟩ :=
    q97_actual_profile_weak_fallback_same_tally_coarse_support_count_of_input
      M N gain trace R empty ordered sel lower lowerLayer selected regular noTwo full
      d originalD input cTwo cThree T whole shapes singletons partMeasurable phases code phaseLeaf
      branch dominance present
  refine ⟨x, member, weak, ?_⟩
  intro replacements wholeReplacements leaf sameOld replaced next
  let ctx := goodnessContext input next leaf
  have oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)) := by
    rintro ⟨first, second⟩
    cases first with
    | split other rest =>
      cases rest
      have legal := actual_cut_staged_initial_legal N.data N.wellFormed d (phases other)
        (CutStaged.ofBranch (phases other) second)
      rw [CutStaged.toBranch_ofBranch] at legal
      exact legal
  have actual := actual_leaf_weak_witness_word_readback input word originalD replacements
    oldLegal wholeReplacements leaf
  have output : outputMolecule next leaf = q1217TallyComponents T := by
    have output := actual.2.2.2.2
    rw [sameOld, replaced] at output
    exact output
  obtain ⟨raw, context⟩ := actual_leaf_weak_witness_word_replaced_context input word originalD
    replacements leaf T (by rw [sameOld]; exact replaced)
  rw [sameOld, profile_context_actual_coarse gain input trace splitting partMeasurable phases code branch] at context
  have rawPacket := packets raw
  have gainRead : inheritedGain next leaf = q1218ActualInitialGain trace gain := by
    change q1218ActualInitialGain
      (word.trace (actualLeafWeakWitnessOldLeaf input word originalD replacements leaf).1) gain = _
    rw [sameOld]
    rfl
  have classification : Classified input next leaf := by
    change ∀ (i : ℕ) (X : N.data.incidence.CutComponent),
      (outputMolecule next leaf)[i]? = some X →
        InitialGainGoodness.Component.IsGood (data := N.data) (inheritedGain next leaf) ctx
          ((outputMolecule next leaf).take i) X ∨
        InitialGainGoodness.Component.IsNormal (data := N.data) (inheritedGain next leaf) ctx
          ((outputMolecule next leaf).take i) X ∨
        GoodnessContext.IsBad (M := N.data.incidence) X
    intro i X atX
    rw [output] at atX ⊢
    have rawClass : GoodnessContext.OnlyGoodNormalBad (M := N.data.incidence) ctx
        (q1217TallyComponents T) := by
      dsimp only [ctx, next]
      rw [context]
      exact rawPacket.2.2.1
    rcases rawClass i X atX with good | normal | bad
    · exact Or.inl (InitialGainGoodness.Component.good_of_old (data := N.data)
        (inheritedGain next leaf) ctx good)
    · have actualNormal := InitialGainGoodness.Component.old_normal_good_or_normal (data := N.data)
        (inheritedGain next leaf) ctx normal
      exact actualNormal.elim Or.inl (fun normal => Or.inr (Or.inl normal))
    · exact Or.inr (Or.inr bad)
  have four := q1217_actual_tally_context_four_count N.wellFormed.linePathWellFormed
    N.wellFormed.parentAcyclic regular T
  have bad : badCount next leaf = T.fourCount + GoodnessContext.emptyEndCount N.data.incidence := by
    change GoodnessContext.fourCount (M := N.data.incidence) (outputMolecule next leaf) +
      GoodnessContext.emptyEndCount N.data.incidence = _
    rw [output, four]
  refine ⟨actual.2.2.1, actual.2.2.2.1, output, classification, bad, ?_⟩
  change cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
    2 * (((List.range (outputMolecule next leaf).length).filter fun i =>
      ∃ X, (outputMolecule next leaf)[i]? = some X ∧
        InitialGainGoodness.Component.IsGood (data := N.data) (inheritedGain next leaf) ctx
          ((outputMolecule next leaf).take i) X).length : ℝ)
  let count := fun (localGain : InitialGainSet N.data)
      (localCtx : GoodnessContext d N.data.incidence) =>
    ((List.range (q1217TallyComponents T).length).filter fun i =>
      ∃ X, (q1217TallyComponents T)[i]? = some X ∧
        InitialGainGoodness.Component.IsGood (data := N.data) localGain localCtx
          ((q1217TallyComponents T).take i) X).length
  have contextRead := context
  have countBound : cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
      2 * (count (inheritedGain next leaf) ctx : ℝ) := by
    dsimp only [ctx, next]
    erw [contextRead, gainRead]
    refine rawPacket.2.2.2.trans (le_of_eq ?_)
    apply congrArg (fun n : ℕ => 2 * (n : ℝ))
    dsimp only [count]
    apply congrArg List.length
    apply List.filter_congr
    intro i _member
    apply decide_eq_decide.mpr
    rfl
  rw [output]
  change cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
    2 * (count (inheritedGain next leaf) ctx : ℝ)
  exact countBound

end Proposition97Qualified
end
end Boltzmann.HardSphere
