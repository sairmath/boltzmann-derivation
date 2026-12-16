module

public import Boltzmann.Estimates.Prop97ActualHalfTerminalWord
public import Boltzmann.Estimates.Prop97ActualRegularHalfSource
public import Boltzmann.Estimates.Prop97ActualHalfNoneEmptyInitialChargeDensity
public import Boltzmann.Estimates.Prop97ActualProfileWordOwnerGain
public import Boltzmann.Estimates.Prop97ActualSelectedLayerRootPaidCompletion
public import Boltzmann.Estimates.Prop97ActualLeafReplacementGainReadback
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ActualFixedTallySparseStoppingSourceClauses
public import Boltzmann.Estimates.Prop97ActualFreeSparseCaseCostSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafExceptionFamilyReflectionSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafFreeRefinementInputsSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ActualProfileNoneExceptionBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses
public import Boltzmann.Estimates.Prop97PrimitivePortWitnessCaseCostSourceClauses
public import Boltzmann.Estimates.Prop97ActualSomeSelectedHalfOutput

/-!
# The actual all-layer half/profile gain alternative

Select the original all-layer half source once. Its SAME tally and original
physical cells drive one Terminal refinement/profile execution. Every final
leaf retains that complete execution packet and yields either sufficient
original corrected good components or the entire large final owner family.
The original E NONE guard is retained as a certificate, but is not used in
this alternative. Original rho, Gamma, prefix sigma and Four/EMPTY debt stay.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The literal cut list with the actual old phase target as its small typed carrier.
This reader performs no execution or selection. -/
def q97ActualHalfPhaseBranchCutList
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (phases : ∀ old : Leaf word,
      CutStaged d (.leaf (word.target old.1) (word.trace old.1).target_wellFormed))
    (leaf : Leaf (leafPhaseWord input word phases)) :
    List (ℕ × Finset (word.target
      (leafPhaseWordBranchEquiv input word phases leaf.1).1).incidence.Atom) :=
  Branch.cutList leaf.2

/-- The same phase leaf's physical support with the exact old target carrier.
This reader keeps every original cell and clock and performs no new selection. -/
def q97ActualHalfPhaseLeafRestriction
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (phases : ∀ old : Leaf word,
      CutStaged d (.leaf (word.target old.1) (word.trace old.1).target_wellFormed))
    (leaf : Leaf (leafPhaseWord input word phases)) :
    Set (Definition94Variables d (word.target
      (leafPhaseWordBranchEquiv input word phases leaf.1).1).incidence) :=
  (goodnessContext input (leafPhaseWord input word phases) leaf).restriction

private theorem replacement_phase_native_empty
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (phases : ∀ old : Leaf word,
      CutStaged d (.leaf (word.target old.1) (word.trace old.1).target_wellFormed))
    (leaf : Leaf (leafPhaseWord input word phases))
    (A : Finset (word.target
      (leafPhaseWordBranchEquiv input word phases leaf.1).1).incidence.Atom)
    (restriction : Set (Definition94Variables d (generalCutOutputData
      (word.target (leafPhaseWordBranchEquiv input word phases leaf.1).1)
      (word.trace (leafPhaseWordBranchEquiv input word phases leaf.1).1).target_wellFormed A true).incidence))
    (image : q1217ActualOutputState
      (word.target (leafPhaseWordBranchEquiv input word phases leaf.1).1)
      (word.trace (leafPhaseWordBranchEquiv input word phases leaf.1).1).target_wellFormed A true d ''
      q97ActualHalfPhaseLeafRestriction input word phases leaf = restriction)
    (blank : (goodnessContext input (leafPhaseWord input word phases) leaf).restriction = ∅) :
    restriction = ∅ := by
  have emptyRead : q97ActualHalfPhaseLeafRestriction input word phases leaf = ∅ := blank
  rw [← image, emptyRead, Set.image_empty]

private theorem replacement_owner_coefficients_positive
    (d gamma layers : ℕ) (dimension : (0 : ℝ) < (d : ℝ))
    (layerPositive : (0 : ℝ) < (layers : ℝ)) :
    0 < 8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ)) ∧
    0 < upsilon d ^ 2 /
      (8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (layers : ℝ)) ∧
    0 < upsilon d ^ 2 /
      (8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ)) * (layers : ℝ)) := by
  have uPositive : 0 < upsilon d := upsilon_pos d
  have gammaPositive : 0 < (gamma : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg gamma) zero_lt_one
  have denominatorPositive : 0 < 8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ)) :=
    mul_pos (by norm_num) (add_pos (mul_pos uPositive gammaPositive) dimension)
  have numeratorPositive : 0 < upsilon d ^ 2 := pow_pos uPositive 2
  exact ⟨denominatorPositive,
    div_pos (div_pos numeratorPositive denominatorPositive)
      (mul_pos (by norm_num) layerPositive),
    div_pos numeratorPositive (mul_pos denominatorPositive layerPositive)⟩

private theorem selected_steps_le_original_total
    (M : LabeledMolecule) (chosen : Finset (AtomLayer M.data.layers.bounds)) (steps : ℕ)
    (selected : (steps : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
        (M.data.layers.atomsAt layer)) :
    steps ≤ layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation := by
  have bounded : (∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
        (M.data.layers.atomsAt layer)) ≤
      ∑ layer : AtomLayer M.data.layers.bounds,
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
          (M.data.layers.atomsAt layer) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ chosen)
      (fun layer _ _ => M.data.incidence.recollisionNumber_nonneg
        M.wellFormed.bondOrientation _)
  have total : (∑ layer : AtomLayer M.data.layers.bounds,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
        (M.data.layers.atomsAt layer)) =
      (layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation : ℤ) := by
    unfold layerSelectionTotalRecollisions layerSelectionLayerRecollisions
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro layer _
    exact M.data.incidence.recollisionNumber_eq_natCast_toNat M.wellFormed.bondOrientation _
  exact_mod_cast selected.trans (bounded.trans_eq total)

/- The arguments named `kept`, `filled`, and `emptyBudget`
are projections of the SAME chosen Terminal packet. This private proof
produces its missing lower bound; no such bound enters a public head. -/
private theorem same_terminal_good_or_large_bad
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (E : Word source d) (old : Leaf E)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (A : Finset (E.target old.1).incidence.Atom)
    (s k : ℕ)
    (threshold : (s : ℝ) / 160 < (k : ℝ))
    (T : (generalCutOutputData (E.target old.1)
      (E.trace old.1).target_wellFormed A true).incidence.proposition1217Tally)
    (shapes : ∀ sa ∈ T.steps,
      (generalCutOutputData (E.target old.1) (E.trace old.1).target_wellFormed A true).incidence.PieceIsTwo sa.1 sa.2 ∨
      (generalCutOutputData (E.target old.1) (E.trace old.1).target_wellFormed A true).incidence.PieceIsThree sa.1 sa.2 ∨
      (generalCutOutputData (E.target old.1) (E.trace old.1).target_wellFormed A true).incidence.PieceIsFour sa.1 sa.2 ∨
      (generalCutOutputData (E.target old.1) (E.trace old.1).target_wellFormed A true).incidence.PieceIsThirtyThreeA sa.1 sa.2) :
    let N := E.target old.1
    let wf := (E.trace old.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let sourceD := q97ActualFreeSparseSourceData source.molecule.data originalD
    let nativeD := q1218_actual_prefix_splittingData (E.trace old.1) sourceD
    let freeD := p1218_actual_output_splittingData N wf A true nativeD
    let gain := q1217ActualOutputGain N wf A (inheritedGain E old) true
    let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input E old)
    let R : Set (Definition94Variables d F.incidence) :=
      (q1217ActualOutputState N wf A true d ∘ (E.trace old.1).stateTransport) '' originalBase
    let splitting := q1217ActualSparseWitnessSplitting freeD T k
    let cell := fun index : Fin splitting.numCases => R ∩ {state | splitting.Part index state}
    let ctx : GoodnessContext d F.incidence := ⟨epsilon, R, F.links, F.layers⟩
    ∀ (word : Word source d) (leaf : Leaf word)
      (output : OperationTree.State F.incidence (Definition94Variables d F.incidence))
      (index : Fin splitting.numCases),
    let J := q1217FinalBadIndices F gain
      ({ ctx with restriction := output.restriction } : GoodnessContext d F.incidence)
      output.molecule
    (∀ D : N.incidence.SplittingData d,
      let outputD := p1218_actual_output_splittingData N wf A true D
      let inherited := q1217_inherited_link_splittingData outputD F.links
      let actual := q1217_actual_tally_splittingData inherited T
      (s : ℝ) / 80 ≤ (T.steps.countP (fun sa => decide
        (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2)) : ℝ)) →
    output.restriction ⊆ cell index →
    (q1217ActualRefinementChargedPositions gain ctx
      ⟨q1217TallyComponents T, cell index⟩).card ≤
        goodComponentCount input word leaf + J.card →
    (output.restriction.Nonempty →
      q1217SparseWitnessCount ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) = k →
      (s : ℝ) / 160 < (goodComponentCount input word leaf : ℝ)) →
    (output.restriction = ∅ → J.card = 0) →
      (s : ℝ) / 160 ≤ (goodComponentCount input word leaf : ℝ) ∨
        (s : ℝ) / 160 < (J.card : ℝ) := by
  intro N wf F sourceD nativeD freeD gain originalBase R splitting cell ctx
    word leaf output index J density subset kept filled emptyBudget
  have keptReal : ((q1217ActualRefinementChargedPositions gain ctx
        ⟨q1217TallyComponents T, cell index⟩).card : ℝ) ≤
      (goodComponentCount input word leaf : ℝ) + (J.card : ℝ) := by
    exact_mod_cast kept
  have sameCharges : q1217ActualRefinementChargedPositions gain ctx
      ⟨q1217TallyComponents T, cell index⟩ =
    q1217ActualRefinementChargedPositions gain
      (⟨epsilon, cell index, F.links, F.layers⟩ : GoodnessContext d F.incidence)
      ⟨q1217TallyComponents T, cell index⟩ := rfl
  by_cases present : output.restriction.Nonempty
  · obtain ⟨point, member⟩ := present
    have pointMember := subset member
    let code := (Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index
    by_cases unfilled : q1217SparseWitnessCount code < k
    · have lower := actual_half_none_initial_charge_density_at_sparse_threshold
        input E old originalD originalEpsilon A k T shapes ((s : ℝ) / 80)
        density index unfilled point pointMember
      change (s : ℝ) / 80 ≤
        ((q1217ActualRefinementChargedPositions gain
          (⟨epsilon, cell index, F.links, F.layers⟩ : GoodnessContext d F.incidence)
          ⟨q1217TallyComponents T, cell index⟩).card : ℝ) at lower
      rw [← sameCharges] at lower
      by_cases enough : (s : ℝ) / 160 ≤ (goodComponentCount input word leaf : ℝ)
      · exact Or.inl enough
      · apply Or.inr
        have smaller := lt_of_not_ge enough
        linarith
    · have upper := (q1217_actual_sparse_witness_part_coverage
        freeD T k index point pointMember.2).2
      have exactCount : q1217SparseWitnessCount code = k := by
        change q1217SparseWitnessCount code ≤ k at upper
        omega
      exact Or.inl (filled ⟨point, member⟩ exactCount).le
  · have empty : output.restriction = ∅ := Set.not_nonempty_iff_eq_empty.mp present
    have lower := actual_half_none_initial_charge_density_all_sparse_cells input E old
      originalD originalEpsilon A k T shapes ((s : ℝ) / 80) density index
    change min ((s : ℝ) / 80) (k : ℝ) ≤
      ((q1217ActualRefinementChargedPositions gain
        (⟨epsilon, cell index, F.links, F.layers⟩ : GoodnessContext d F.incidence)
        ⟨q1217TallyComponents T, cell index⟩).card : ℝ) at lower
    rw [← sameCharges] at lower
    have zero := emptyBudget empty
    rw [zero, Nat.cast_zero, add_zero] at keptReal
    have rewardBelowMin : (s : ℝ) / 160 ≤ min ((s : ℝ) / 80) (k : ℝ) :=
      le_min (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ (s : ℝ))]) threshold.le
    exact Or.inl ((rewardBelowMin.trans lower).trans keptReal)

private def terminalComponentAt (M : RawIncidence) (mol : M.CutMolecule) (i : ℕ) :
    Option M.CutComponent := mol[i]?

private def half_prefix_word (source : InitialGainMolecule) (d : ℕ)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data) :
    Word source d where
  preSplit := OperationTree.leaf
  preSplit_noCut := trivial
  preSplit_certified := trivial
  target _ := N.data
  trace _ := trace
  tree _ := OperationTree.leaf
  tree_certified _ := trivial

/-- Retain the supplied primitive pre-split as a variable. Its target, prefix
and leaf trees are the same already selected constant-target frame. -/
private def replacement_supplied_prefix_frame (source : InitialGainMolecule) (d : ℕ)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (preSplit : OperationTree source.molecule.data.incidence
      (Definition73RealAssociatedVariables d source.molecule.data.incidence))
    (noCut : NoCut preSplit) (certified : SplitCertified preSplit) :
    Word source d where
  preSplit := preSplit
  preSplit_noCut := noCut
  preSplit_certified := certified
  target _ := N.data
  trace _ := trace
  tree _ := OperationTree.leaf
  tree_certified _ := trivial

/-- The same native bad inventory in the supplied constant-prefix frame. -/
private theorem replacement_supplied_phase_final_bad_read
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (preSplit : OperationTree source.molecule.data.incidence
      (Definition73RealAssociatedVariables d source.molecule.data.incidence))
    (noCut : NoCut preSplit) (certified : SplitCertified preSplit)
    (A : Finset N.data.incidence.Atom) :
    let E := replacement_supplied_prefix_frame source d N trace preSplit noCut certified
    ∀ phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed),
    ∀ leaf : Leaf (leafPhaseWord input E phases),
    ∀ output : OperationTree.State (generalCutOutputData N.data N.wellFormed A true).incidence
      (Definition94Variables d (generalCutOutputData N.data N.wellFormed A true).incidence),
      let word := leafPhaseWord input E phases
      let F := generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true
      (q1217FinalBadIndices F
        (q1217ActualOutputGain (word.target leaf.1) (word.trace leaf.1).target_wellFormed A
          (inheritedGain word leaf) true)
        (⟨epsilon, output.restriction, F.links, F.layers⟩ : GoodnessContext d F.incidence)
        output.molecule).card =
      (q1217FinalBadIndices (generalCutOutputData N.data N.wellFormed A true)
        (q1217ActualOutputGain N.data N.wellFormed A
          (q1218ActualInitialGain trace source.gain) true)
        (⟨epsilon, output.restriction,
          (generalCutOutputData N.data N.wellFormed A true).links,
          (generalCutOutputData N.data N.wellFormed A true).layers⟩ :
            GoodnessContext d (generalCutOutputData N.data N.wellFormed A true).incidence)
        output.molecule).card := by
  intro E phases leaf output word F
  rfl

/-- Literal inherited gain and native inventory of the same constant-target
prefix/primitive/phase word. This is a definitional reader, not a selection. -/
private theorem replacement_half_phase_final_bad_read
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (originalD : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (A : Finset N.data.incidence.Atom) :
    let E := primitivePortWord input originalD constants (half_prefix_word source d N trace)
    ∀ phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed),
    ∀ leaf : Leaf (leafPhaseWord input E phases),
    ∀ output : OperationTree.State (generalCutOutputData N.data N.wellFormed A true).incidence
      (Definition94Variables d (generalCutOutputData N.data N.wellFormed A true).incidence),
      let word := leafPhaseWord input E phases
      let F := generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true
      (q1217FinalBadIndices F
        (q1217ActualOutputGain (word.target leaf.1) (word.trace leaf.1).target_wellFormed A
          (inheritedGain word leaf) true)
        (⟨epsilon, output.restriction, F.links, F.layers⟩ : GoodnessContext d F.incidence)
        output.molecule).card =
      (q1217FinalBadIndices (generalCutOutputData N.data N.wellFormed A true)
        (q1217ActualOutputGain N.data N.wellFormed A
          (q1218ActualInitialGain trace source.gain) true)
        (⟨epsilon, output.restriction,
          (generalCutOutputData N.data N.wellFormed A true).links,
          (generalCutOutputData N.data N.wellFormed A true).layers⟩ :
            GoodnessContext d (generalCutOutputData N.data N.wellFormed A true).incidence)
        output.molecule).card := by
  intro E phases leaf output word F
  rfl

/-- The SAME actual all-completed prefix, owner tally and full terminal
packet produce this all-E-cell good/full-J alternative from natural source
facts. No count, gain, successful cell or retention bound is supplied. -/
theorem actual_half_full_profile_alternative_with_completion_inputs_and_no_thirtyThreeB_of_source_clauses
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants) (cEight : ℝ)
    (six : 32 ≤ K.cSix) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (fiveThin : 2 * K.cFive⁻¹ ≤ 1)
    (parameters : Proposition325Parameters) (source : InitialGainMolecule)
    (lowestSource : source.molecule.data.layers.bounds.ellLo = 1)
    (layerCap : source.molecule.data.layers.bounds.ellHi ≤ parameters.L)
    (clauseB : ∀ layer,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (sourceForests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (clusterCaps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (parameters.Gamma : ℤ))
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      layer.val < source.molecule.data.layers.bounds.ellHi →
        source.gain.Definition320ClauseDAt source.molecule.wellFormed layer)
    (loopless : source.molecule.data.LinksLoopless)
    (degree : source.molecule.data.AtMostTwoLinksPerEnd)
    {family : Family} (input : QualifiedSourceInput source family d parameters.epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = parameters.epsilon)
    (rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (top : 2 * K.cSeven ^ parameters.L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ parameters.L ≤
      K.cSix⁻¹ ^ (parameters.Gamma + 2))
    (hierarchy : (3 * (parameters.Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ parameters.L * K.cSix ^ (parameters.Gamma + 1) *
      K.cFive ^ (parameters.L * (parameters.Gamma + 2)) ≤ cEight) :
    0 < cEight ∧
    (source.definition71Rho : ℝ) ≤ 9 * (source.molecule.definition71Rho : ℝ) ∧
    ∃ (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data),
      trace.IsCompletedOriginalLayerRefinement rfl
        (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).toList ∧
      (∀ layer : AtomLayer source.molecule.data.layers.bounds,
        ∀ component : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.MoleculeComponent,
          (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentRecollisionNumber
            (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.bondOrientation component ≤
              (parameters.Gamma : ℤ)) ∧
      N.data.IsFull ∧ N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      N.definition71Rho = source.molecule.definition71Rho ∧
      (trace.stepCount : ℝ) ≤ K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ) ∧
    ∃ (R : N.data.layers.Refinement) (_empty : R.deleted = ∅),
    ∃ _ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first),
      (∀ atom, R.index atom ≤ parameters.Gamma + 1) ∧
      (∀ layer : AtomLayer N.data.layers.bounds,
        N.data.incidence.tr129ZeroThinLayerClosed R layer) ∧
      (∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
        N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
          layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer) ∧
    ∃ (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
      (lower : q1213OriginalHalfLower upper),
      0 < lower.rhoThird ∧
      (source.molecule.definition71Rho : ℝ) ≤ cEight * (lower.rhoThird : ℝ) ∧
    ∀ _absent : lower.zetaD = none,
      let baseWord := half_prefix_word source d N trace
      let E := primitivePortWord input originalD constants baseWord
      let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU
      let F := generalCutOutputData N.data N.wellFormed A true
      let kS := ⌊(lower.rhoThird : ℝ) / 160⌋₊ + 1
      let D := fun old : Leaf E => p1218_actual_output_splittingData (E.target old.1)
        (E.trace old.1).target_wellFormed A true
        (q1218_actual_prefix_splittingData (E.trace old.1)
          (q97ActualFreeSparseSourceData source.molecule.data originalD))
      let initialR := fun old : Leaf E =>
        (q1217ActualOutputState (E.target old.1) (E.trace old.1).target_wellFormed A true d ∘
          (E.trace old.1).stateTransport) ''
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
              (input.support ∩ originalCell input E old))
      let gain := q1217ActualOutputGain N.data N.wellFormed A
        (q1218ActualInitialGain trace source.gain) true
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧
        (T.fourCount : ℝ) ≤ 2 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
        (∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
          F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∃ fixedT : ∀ old : Leaf E, (E.target old.1).incidence.proposition1217Tally,
    ∃ phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed),
      (∀ old, (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases ≤
        (T.start.card * (30 * F.incidence.atomCount ^ 3 * F.incidence.portCount ^ 3) + 1) ^ kS ∧
        (CutStaged.normalize (phases old)).subCases ≤
          (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases *
            8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
        ∃ fixedSteps : List (UpState (E.target old.1).incidence ×
            Finset (E.target old.1).incidence.Atom),
        ∃ fixedFin : UpState (E.target old.1).incidence,
          (E.target old.1).incidence.ToyUpRun
            (⟨Aᶜ, ∅, ∅⟩ : UpState (E.target old.1).incidence) fixedSteps fixedFin ∧
          fixedFin.remaining = ∅ ∧ (fixedT old).start = Aᶜ ∧
          (fixedT old).steps = (E.target old.1).incidence.proposition1218UpCutSteps fixedSteps) ∧
      let word := leafPhaseWord input E phases
      Fintype.card (Leaf word) = ∑ old : Leaf E, (CutStaged.normalize (phases old)).subCases ∧
      ∀ leaf : Leaf word,
        let old := leafPhaseWordBranchEquiv input E phases leaf.1
        let N := E.target old.1
        let wf := (E.trace old.1).target_wellFormed
        let ctx : GoodnessContext d F.incidence :=
          ⟨parameters.epsilon, initialR old, F.links, F.layers⟩
        let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
          (CutComponent.remainderOf F.incidence sa.1).piece sa.2
        let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
          (CutComponent.remainderOf N.incidence
            (Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N wf A true)))).piece
              (sa.2.map (outputAtomEmbedding N wf A true))
        leaf.2.Legal (initialState (word.target leaf.1)) ∧
        Classified input word leaf ∧ GainPaidOnce (epsilon := parameters.epsilon) word leaf ∧
        ∃ nativeOutput : OperationTree.State F.incidence (Definition94Variables d F.incidence),
        ∃ nativeCells : Set (Definition94Variables d F.incidence),
        ∃ nativeCuts : List (ℕ × Finset F.incidence.Atom),
        ∃ history : List (Finset F.incidence.Atom × Finset F.incidence.Atom),
        ∃ index : Fin (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases,
          (∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
          nativeOutput.molecule = history.map nativePiece ∧
          @Eq N.incidence.CutMolecule (outputMolecule word leaf)
            (history.map parentPiece ++ q1217TallyComponents (fixedT old)) ∧
          Branch.cells leaf.2 = (q1217ActualOutputState N wf A true d ∘
            definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
              ((E.trace old.1).target_isFull input.full)) ⁻¹' nativeCells ∧
          nativeOutput.restriction = initialR old ∩ nativeCells ∧
          nativeOutput.molecule = nativeCuts.foldl
            (fun mol cut => CutMolecule.cutAt mol cut.1 cut.2)
            (CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ)) ∧
          @Eq (List (ℕ × Finset N.incidence.Atom))
            (q97ActualHalfPhaseBranchCutList input E phases leaf)
            (((@ite (List (ℕ × Finset N.incidence.Atom))
              ((Finset.univ : Finset N.incidence.Atom) ≠ ∅)
              (Classical.propDecidable ((Finset.univ : Finset N.incidence.Atom) ≠ ∅))
              [(0, A)] []) ++ nativeCuts.map
                (fun cut : ℕ × Finset F.incidence.Atom =>
                  (cut.1, cut.2.map (outputAtomEmbedding N wf A true)))) ++
            Branch.cutList (OperationTree.branchOfCuts N.incidence
              (Definition73RealAssociatedVariables d N.incidence)
              ((fixedT old).steps.map Prod.snd) (history.map parentPiece).length)) ∧
          q1217ActualOutputState N wf A true d ''
            (q97ActualHalfPhaseLeafRestriction input E phases leaf) = nativeOutput.restriction ∧
          (∀ i X, terminalComponentAt F.incidence nativeOutput.molecule i = some X →
            InitialGainGoodness.Component.IsGood gain
              ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
              (nativeOutput.molecule.take i) X →
            ∃ originalX, (outputMolecule word leaf)[i]? = some originalX ∧
              InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
                (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalX) ∧
          (q1217ActualRefinementGoodPositions gain ctx nativeOutput).card ≤
            goodComponentCount input word leaf ∧
          GoodnessContext.fourCount (outputMolecule word leaf) =
            T.fourCount + (fixedT old).fourCount ∧
          (fixedT old).fourCount + GoodnessContext.emptyEndCount N.incidence ≤
            rootCard source + (E.trace old.1).stepCount ∧
          badCount word leaf ≤ T.fourCount + rootCard source + (E.trace old.1).stepCount ∧
          nativeOutput.restriction ⊆ initialR old ∩
            {state | (q1217ActualSparseWitnessSplitting (D old) T (kS)).Part index state} ∧
          (q1217ActualRefinementChargedPositions gain ctx
            ⟨q1217TallyComponents T, initialR old ∩
              {state | (q1217ActualSparseWitnessSplitting (D old) T (kS)).Part index state}⟩).card ≤
            goodComponentCount input word leaf +
              (q1217FinalBadIndices F gain
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
                nativeOutput.molecule).card ∧
          (nativeOutput.restriction.Nonempty →
            q1217SparseWitnessCount ((Fintype.equivFin (q1217ActualSparseWitnessCode T (kS))).symm index) = kS →
            (lower.rhoThird : ℝ) / 160 < goodComponentCount input word leaf) ∧
          (primitivePortWordCode input originalD constants baseWord old =
            Fin.last (Fintype.card (q97PrimitivePortWitness source.molecule.data
                  (q97PrimitivePortWitnessRhoThreshold source constants))) →
            nativeOutput.restriction.Nonempty →
              ((q1217FinalBadIndices F gain
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
                nativeOutput.molecule).card : ℝ) ≤
                  constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)) ∧
          (nativeOutput.restriction = ∅ →
            (q1217FinalBadIndices F gain
              ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
              nativeOutput.molecule).card = 0) ∧
          q97ActualProfileOwnerFamily N wf A
            (q1218_actual_prefix_splittingData (E.trace old.1)
              (q97ActualFreeSparseSourceData source.molecule.data originalD))
            parameters.epsilon gain nativeOutput ∧
          ((lower.rhoThird : ℝ) / 160 ≤ (goodComponentCount input word leaf : ℝ) ∨
            (lower.rhoThird : ℝ) / 160 <
              ((q1217FinalBadIndices F gain
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
                nativeOutput.molecule).card : ℝ)) ∧
          (∀ X ∈ outputMolecule word leaf, ¬ X.IsThirtyThreeB) := by
  have sixTwo : 2 ≤ K.cSix := (by norm_num : (2 : ℝ) ≤ 32).trans six
  have produced := actual_all_layer_half_source_of_source_clauses d constants K cEight
    sixTwo seven ten rootConstants parameters source lowestSource layerCap clauseB
    sourceForests clusterCaps sourceNoTwo lowerD loopless degree input rootSmall gainSmall
    recSmall top thin hierarchy scale
  dsimp only at produced
  obtain ⟨_reduction, _positive, correctedNine, _boundary, _one, _adjacent, _crossing, _later,
    N, trace, completed, full, regular, noTwo, selectedSteps, _labels, rho, indices, empty, ordered,
    _cap, _partition, _disjoint, _unchosen, _forests, _components, _criterion, _bands, _convex,
    _zero, _current, _positiveFibers, upper, lower, _sameCutoff, halfDensity, lowerPositive,
    _lowerBound, _forestUpper, _zeroClosed, _zeroCount, none⟩ := produced
  have gamma := q97_actual_completed_all_layer_gamma source.molecule N trace completed
    sourceForests parameters.Gamma clusterCaps
  have fivePositive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have sevenPositive : 0 < K.cSeven := zero_lt_one.trans_le K.one_le_cSeven
  have scalePositive : 0 < 4 * K.cSeven ^ parameters.L * K.cSix ^ (parameters.Gamma + 1) *
      K.cFive ^ (parameters.L * (parameters.Gamma + 2)) := by positivity
  have eightPositive : 0 < cEight := scalePositive.trans_le scale
  have steps := selected_steps_le_original_total source.molecule Finset.univ trace.stepCount selectedSteps
  have realSteps : (trace.stepCount : ℝ) ≤
      (layerSelectionTotalRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation : ℝ) := by exact_mod_cast steps
  have bareUpper : (source.molecule.definition71Rho : ℝ) ≤ cEight * (lower.rhoThird : ℝ) := by
    have scaled := mul_le_mul_of_nonneg_left halfDensity eightPositive.le
    simpa only [← mul_assoc, mul_inv_cancel₀ eightPositive.ne', one_mul] using scaled
  have rhoNine : (source.definition71Rho : ℝ) ≤
      9 * (source.molecule.definition71Rho : ℝ) := by exact_mod_cast correctedNine.le
  refine ⟨eightPositive, rhoNine, N, trace, completed, gamma, full, regular, noTwo, rho,
    realSteps.trans recSmall, actualGlobalThinRefinement N.data N.wellFormed indices,
    empty, ordered, _cap, _zeroClosed, _positiveFibers, upper, lower, lowerPositive, bareUpper, ?_⟩
  intro absent baseWord E A F kS D initialR gain
  obtain ⟨T, whole, _four, fourPaid, shapes, _near, _charges, density⟩ := none absent
  have threshold : (lower.rhoThird : ℝ) / 160 < (kS : ℝ) := by
    simpa only [kS, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one ((lower.rhoThird : ℝ) / 160))
  have terminal := actual_half_terminal_word_with_profile_owner_family_and_no_thirtyThreeB_of_source_clauses
    sourceForests sourceNoTwo clauseB lifespans input originalD originalEpsilon constants
    baseWord (fun _ => kS) (fun _ => (lower.rhoThird : ℝ) / 160) (fun _ => threshold)
    (fun _ => actualGlobalThinRefinement N.data N.wellFormed indices) (fun _ => empty)
    (fun _ _ _ edge => ordered _ _ edge) (fun _ => upper.zetaU)
    (fun _ => T) (fun _ => whole) (fun _ _ member => shapes _ member)
  dsimp only at terminal
  obtain ⟨fixedT, phases, phaseBounds, leafCard, leaves⟩ := terminal
  refine ⟨T, whole, fourPaid, shapes, fixedT, phases, phaseBounds, leafCard, ?_⟩
  intro leaf old target wf ctx nativeMap parentMap
  obtain ⟨legal, classified, paid, nativeOutput, nativeCells, nativeCuts, history, index,
    valid, nativeSame, originalOutput, cells, restriction, nativeRun, cuts, imageEq,
    positions, goodRead, fourRead, fixedBudget, badBudget, subset, initialCharged,
    filledBudget, noneBudget, emptyBudget, ownerFamily, noThirtyThreeB⟩ := leaves leaf
  have alternative := same_terminal_good_or_large_bad input E old originalD originalEpsilon A
    lower.rhoThird kS threshold T shapes (leafPhaseWord input E phases) leaf nativeOutput index
    (fun datum => (density fiveThin six d datum).1) subset initialCharged filledBudget emptyBudget
  exact ⟨legal, classified, paid, nativeOutput, nativeCells, nativeCuts, history, index,
    valid, nativeSame, originalOutput, cells, restriction, nativeRun, cuts, imageEq,
    positions, goodRead, fourRead, fixedBudget, badBudget, subset, initialCharged,
    filledBudget, noneBudget, emptyBudget, ownerFamily, alternative, noThirtyThreeB⟩


/-- The original completion packet drops only the structural no-33B fact. -/
theorem actual_half_full_profile_alternative_with_completion_inputs_of_source_clauses
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants) (cEight : ℝ)
    (six : 32 ≤ K.cSix) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (fiveThin : 2 * K.cFive⁻¹ ≤ 1)
    (parameters : Proposition325Parameters) (source : InitialGainMolecule)
    (lowestSource : source.molecule.data.layers.bounds.ellLo = 1)
    (layerCap : source.molecule.data.layers.bounds.ellHi ≤ parameters.L)
    (clauseB : ∀ layer,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (sourceForests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (clusterCaps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (parameters.Gamma : ℤ))
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      layer.val < source.molecule.data.layers.bounds.ellHi →
        source.gain.Definition320ClauseDAt source.molecule.wellFormed layer)
    (loopless : source.molecule.data.LinksLoopless)
    (degree : source.molecule.data.AtMostTwoLinksPerEnd)
    {family : Family} (input : QualifiedSourceInput source family d parameters.epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = parameters.epsilon)
    (rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (top : 2 * K.cSeven ^ parameters.L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ parameters.L ≤
      K.cSix⁻¹ ^ (parameters.Gamma + 2))
    (hierarchy : (3 * (parameters.Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ parameters.L * K.cSix ^ (parameters.Gamma + 1) *
      K.cFive ^ (parameters.L * (parameters.Gamma + 2)) ≤ cEight) :
    0 < cEight ∧
    (source.definition71Rho : ℝ) ≤ 9 * (source.molecule.definition71Rho : ℝ) ∧
    ∃ (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data),
      trace.IsCompletedOriginalLayerRefinement rfl
        (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).toList ∧
      (∀ layer : AtomLayer source.molecule.data.layers.bounds,
        ∀ component : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.MoleculeComponent,
          (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentRecollisionNumber
            (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.bondOrientation component ≤
              (parameters.Gamma : ℤ)) ∧
      N.data.IsFull ∧ N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      N.definition71Rho = source.molecule.definition71Rho ∧
      (trace.stepCount : ℝ) ≤ K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ) ∧
    ∃ (R : N.data.layers.Refinement) (_empty : R.deleted = ∅),
    ∃ _ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first),
      (∀ atom, R.index atom ≤ parameters.Gamma + 1) ∧
      (∀ layer : AtomLayer N.data.layers.bounds,
        N.data.incidence.tr129ZeroThinLayerClosed R layer) ∧
      (∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
        N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
          layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer) ∧
    ∃ (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
      (lower : q1213OriginalHalfLower upper),
      0 < lower.rhoThird ∧
      (source.molecule.definition71Rho : ℝ) ≤ cEight * (lower.rhoThird : ℝ) ∧
    ∀ _absent : lower.zetaD = none,
      let baseWord := half_prefix_word source d N trace
      let E := primitivePortWord input originalD constants baseWord
      let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU
      let F := generalCutOutputData N.data N.wellFormed A true
      let kS := ⌊(lower.rhoThird : ℝ) / 160⌋₊ + 1
      let D := fun old : Leaf E => p1218_actual_output_splittingData (E.target old.1)
        (E.trace old.1).target_wellFormed A true
        (q1218_actual_prefix_splittingData (E.trace old.1)
          (q97ActualFreeSparseSourceData source.molecule.data originalD))
      let initialR := fun old : Leaf E =>
        (q1217ActualOutputState (E.target old.1) (E.trace old.1).target_wellFormed A true d ∘
          (E.trace old.1).stateTransport) ''
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
              (input.support ∩ originalCell input E old))
      let gain := q1217ActualOutputGain N.data N.wellFormed A
        (q1218ActualInitialGain trace source.gain) true
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧
        (T.fourCount : ℝ) ≤ 2 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
        (∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
          F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∃ fixedT : ∀ old : Leaf E, (E.target old.1).incidence.proposition1217Tally,
    ∃ phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed),
      (∀ old, (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases ≤
        (T.start.card * (30 * F.incidence.atomCount ^ 3 * F.incidence.portCount ^ 3) + 1) ^ kS ∧
        (CutStaged.normalize (phases old)).subCases ≤
          (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases *
            8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
        ∃ fixedSteps : List (UpState (E.target old.1).incidence ×
            Finset (E.target old.1).incidence.Atom),
        ∃ fixedFin : UpState (E.target old.1).incidence,
          (E.target old.1).incidence.ToyUpRun
            (⟨Aᶜ, ∅, ∅⟩ : UpState (E.target old.1).incidence) fixedSteps fixedFin ∧
          fixedFin.remaining = ∅ ∧ (fixedT old).start = Aᶜ ∧
          (fixedT old).steps = (E.target old.1).incidence.proposition1218UpCutSteps fixedSteps) ∧
      let word := leafPhaseWord input E phases
      Fintype.card (Leaf word) = ∑ old : Leaf E, (CutStaged.normalize (phases old)).subCases ∧
      ∀ leaf : Leaf word,
        let old := leafPhaseWordBranchEquiv input E phases leaf.1
        let N := E.target old.1
        let wf := (E.trace old.1).target_wellFormed
        let ctx : GoodnessContext d F.incidence :=
          ⟨parameters.epsilon, initialR old, F.links, F.layers⟩
        let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
          (CutComponent.remainderOf F.incidence sa.1).piece sa.2
        let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
          (CutComponent.remainderOf N.incidence
            (Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N wf A true)))).piece
              (sa.2.map (outputAtomEmbedding N wf A true))
        leaf.2.Legal (initialState (word.target leaf.1)) ∧
        Classified input word leaf ∧ GainPaidOnce (epsilon := parameters.epsilon) word leaf ∧
        ∃ nativeOutput : OperationTree.State F.incidence (Definition94Variables d F.incidence),
        ∃ nativeCells : Set (Definition94Variables d F.incidence),
        ∃ nativeCuts : List (ℕ × Finset F.incidence.Atom),
        ∃ history : List (Finset F.incidence.Atom × Finset F.incidence.Atom),
        ∃ index : Fin (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases,
          (∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
          nativeOutput.molecule = history.map nativePiece ∧
          @Eq N.incidence.CutMolecule (outputMolecule word leaf)
            (history.map parentPiece ++ q1217TallyComponents (fixedT old)) ∧
          Branch.cells leaf.2 = (q1217ActualOutputState N wf A true d ∘
            definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
              ((E.trace old.1).target_isFull input.full)) ⁻¹' nativeCells ∧
          nativeOutput.restriction = initialR old ∩ nativeCells ∧
          nativeOutput.molecule = nativeCuts.foldl
            (fun mol cut => CutMolecule.cutAt mol cut.1 cut.2)
            (CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ)) ∧
          @Eq (List (ℕ × Finset N.incidence.Atom))
            (q97ActualHalfPhaseBranchCutList input E phases leaf)
            (((@ite (List (ℕ × Finset N.incidence.Atom))
              ((Finset.univ : Finset N.incidence.Atom) ≠ ∅)
              (Classical.propDecidable ((Finset.univ : Finset N.incidence.Atom) ≠ ∅))
              [(0, A)] []) ++ nativeCuts.map
                (fun cut : ℕ × Finset F.incidence.Atom =>
                  (cut.1, cut.2.map (outputAtomEmbedding N wf A true)))) ++
            Branch.cutList (OperationTree.branchOfCuts N.incidence
              (Definition73RealAssociatedVariables d N.incidence)
              ((fixedT old).steps.map Prod.snd) (history.map parentPiece).length)) ∧
          q1217ActualOutputState N wf A true d ''
            (q97ActualHalfPhaseLeafRestriction input E phases leaf) = nativeOutput.restriction ∧
          (∀ i X, terminalComponentAt F.incidence nativeOutput.molecule i = some X →
            InitialGainGoodness.Component.IsGood gain
              ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
              (nativeOutput.molecule.take i) X →
            ∃ originalX, (outputMolecule word leaf)[i]? = some originalX ∧
              InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
                (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalX) ∧
          (q1217ActualRefinementGoodPositions gain ctx nativeOutput).card ≤
            goodComponentCount input word leaf ∧
          GoodnessContext.fourCount (outputMolecule word leaf) =
            T.fourCount + (fixedT old).fourCount ∧
          (fixedT old).fourCount + GoodnessContext.emptyEndCount N.incidence ≤
            rootCard source + (E.trace old.1).stepCount ∧
          badCount word leaf ≤ T.fourCount + rootCard source + (E.trace old.1).stepCount ∧
          nativeOutput.restriction ⊆ initialR old ∩
            {state | (q1217ActualSparseWitnessSplitting (D old) T (kS)).Part index state} ∧
          (q1217ActualRefinementChargedPositions gain ctx
            ⟨q1217TallyComponents T, initialR old ∩
              {state | (q1217ActualSparseWitnessSplitting (D old) T (kS)).Part index state}⟩).card ≤
            goodComponentCount input word leaf +
              (q1217FinalBadIndices F gain
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
                nativeOutput.molecule).card ∧
          (nativeOutput.restriction.Nonempty →
            q1217SparseWitnessCount ((Fintype.equivFin (q1217ActualSparseWitnessCode T (kS))).symm index) = kS →
            (lower.rhoThird : ℝ) / 160 < goodComponentCount input word leaf) ∧
          (primitivePortWordCode input originalD constants baseWord old =
            Fin.last (Fintype.card (q97PrimitivePortWitness source.molecule.data
                  (q97PrimitivePortWitnessRhoThreshold source constants))) →
            nativeOutput.restriction.Nonempty →
              ((q1217FinalBadIndices F gain
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
                nativeOutput.molecule).card : ℝ) ≤
                  constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)) ∧
          (nativeOutput.restriction = ∅ →
            (q1217FinalBadIndices F gain
              ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
              nativeOutput.molecule).card = 0) ∧
          q97ActualProfileOwnerFamily N wf A
            (q1218_actual_prefix_splittingData (E.trace old.1)
              (q97ActualFreeSparseSourceData source.molecule.data originalD))
            parameters.epsilon gain nativeOutput ∧
          ((lower.rhoThird : ℝ) / 160 ≤ (goodComponentCount input word leaf : ℝ) ∨
            (lower.rhoThird : ℝ) / 160 <
              ((q1217FinalBadIndices F gain
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
                nativeOutput.molecule).card : ℝ)) := by
  have produced := actual_half_full_profile_alternative_with_completion_inputs_and_no_thirtyThreeB_of_source_clauses
    d constants K cEight six seven ten rootConstants fiveThin parameters source lowestSource
    layerCap clauseB sourceForests clusterCaps lifespans sourceNoTwo lowerD loopless degree
    input originalD originalEpsilon rootSmall gainSmall recSmall top thin hierarchy scale
  obtain ⟨eightPositive, rhoNine, N, trace, completed, gamma, full, regular, noTwo, rho,
    sigmaSmall, R, empty, ordered, cap, closed, positive, upper, lower, lowerPositive,
    bareUpper, packet⟩ := produced
  refine ⟨eightPositive, rhoNine, N, trace, completed, gamma, full, regular, noTwo, rho,
    sigmaSmall, R, empty, ordered, cap, closed, positive, upper, lower, lowerPositive,
    bareUpper, ?_⟩
  intro absent baseWord E A F kS D initialR gain
  obtain ⟨T, whole, fourPaid, shapes, fixedT, phases, phaseBounds, leafCard, leaves⟩ := packet absent
  refine ⟨T, whole, fourPaid, shapes, fixedT, phases, phaseBounds, leafCard, ?_⟩
  intro leaf old target wf ctx nativeMap parentMap
  obtain ⟨legal, classified, paid, nativeOutput, nativeCells, nativeCuts, history, index,
    valid, nativeSame, originalOutput, cells, restriction, nativeRun, cuts, imageEq,
    positions, goodRead, fourRead, fixedBudget, badBudget, subset, initialCharged,
    filledBudget, noneBudget, emptyBudget, ownerFamily, alternative, _noThirtyThreeB⟩ := leaves leaf
  exact ⟨legal, classified, paid, nativeOutput, nativeCells, nativeCuts, history, index,
    valid, nativeSame, originalOutput, cells, restriction, nativeRun, cuts, imageEq,
    positions, goodRead, fourRead, fixedBudget, badBudget, subset, initialCharged,
    filledBudget, noneBudget, emptyBudget, ownerFamily, alternative⟩

/-- The original full alternative entry drops only the same-refinement
completion inputs from one richer call. Its complete type is unchanged. -/
theorem actual_half_full_profile_alternative_of_source_clauses
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants) (cEight : ℝ)
    (six : 32 ≤ K.cSix) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (fiveThin : 2 * K.cFive⁻¹ ≤ 1)
    (parameters : Proposition325Parameters) (source : InitialGainMolecule)
    (lowestSource : source.molecule.data.layers.bounds.ellLo = 1)
    (layerCap : source.molecule.data.layers.bounds.ellHi ≤ parameters.L)
    (clauseB : ∀ layer,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (sourceForests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (clusterCaps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (parameters.Gamma : ℤ))
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      layer.val < source.molecule.data.layers.bounds.ellHi →
        source.gain.Definition320ClauseDAt source.molecule.wellFormed layer)
    (loopless : source.molecule.data.LinksLoopless)
    (degree : source.molecule.data.AtMostTwoLinksPerEnd)
    {family : Family} (input : QualifiedSourceInput source family d parameters.epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = parameters.epsilon)
    (rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (top : 2 * K.cSeven ^ parameters.L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ parameters.L ≤
      K.cSix⁻¹ ^ (parameters.Gamma + 2))
    (hierarchy : (3 * (parameters.Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ parameters.L * K.cSix ^ (parameters.Gamma + 1) *
      K.cFive ^ (parameters.L * (parameters.Gamma + 2)) ≤ cEight) :
    0 < cEight ∧
    (source.definition71Rho : ℝ) ≤ 9 * (source.molecule.definition71Rho : ℝ) ∧
    ∃ (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data),
      trace.IsCompletedOriginalLayerRefinement rfl
        (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).toList ∧
      (∀ layer : AtomLayer source.molecule.data.layers.bounds,
        ∀ component : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.MoleculeComponent,
          (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentRecollisionNumber
            (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.bondOrientation component ≤
              (parameters.Gamma : ℤ)) ∧
      N.data.IsFull ∧ N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      N.definition71Rho = source.molecule.definition71Rho ∧
      (trace.stepCount : ℝ) ≤ K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ) ∧
    ∃ (R : N.data.layers.Refinement) (_empty : R.deleted = ∅),
    ∃ _ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first),
    ∃ (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
      (lower : q1213OriginalHalfLower upper),
      0 < lower.rhoThird ∧
      (source.molecule.definition71Rho : ℝ) ≤ cEight * (lower.rhoThird : ℝ) ∧
    ∀ _absent : lower.zetaD = none,
      let baseWord := half_prefix_word source d N trace
      let E := primitivePortWord input originalD constants baseWord
      let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU
      let F := generalCutOutputData N.data N.wellFormed A true
      let kS := ⌊(lower.rhoThird : ℝ) / 160⌋₊ + 1
      let D := fun old : Leaf E => p1218_actual_output_splittingData (E.target old.1)
        (E.trace old.1).target_wellFormed A true
        (q1218_actual_prefix_splittingData (E.trace old.1)
          (q97ActualFreeSparseSourceData source.molecule.data originalD))
      let initialR := fun old : Leaf E =>
        (q1217ActualOutputState (E.target old.1) (E.trace old.1).target_wellFormed A true d ∘
          (E.trace old.1).stateTransport) ''
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
              (input.support ∩ originalCell input E old))
      let gain := q1217ActualOutputGain N.data N.wellFormed A
        (q1218ActualInitialGain trace source.gain) true
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧
        (T.fourCount : ℝ) ≤ 2 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
        (∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
          F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∃ fixedT : ∀ old : Leaf E, (E.target old.1).incidence.proposition1217Tally,
    ∃ phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed),
      (∀ old, (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases ≤
        (T.start.card * (30 * F.incidence.atomCount ^ 3 * F.incidence.portCount ^ 3) + 1) ^ kS ∧
        (CutStaged.normalize (phases old)).subCases ≤
          (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases *
            8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
        ∃ fixedSteps : List (UpState (E.target old.1).incidence ×
            Finset (E.target old.1).incidence.Atom),
        ∃ fixedFin : UpState (E.target old.1).incidence,
          (E.target old.1).incidence.ToyUpRun
            (⟨Aᶜ, ∅, ∅⟩ : UpState (E.target old.1).incidence) fixedSteps fixedFin ∧
          fixedFin.remaining = ∅ ∧ (fixedT old).start = Aᶜ ∧
          (fixedT old).steps = (E.target old.1).incidence.proposition1218UpCutSteps fixedSteps) ∧
      let word := leafPhaseWord input E phases
      Fintype.card (Leaf word) = ∑ old : Leaf E, (CutStaged.normalize (phases old)).subCases ∧
      ∀ leaf : Leaf word,
        let old := leafPhaseWordBranchEquiv input E phases leaf.1
        let N := E.target old.1
        let wf := (E.trace old.1).target_wellFormed
        let ctx : GoodnessContext d F.incidence :=
          ⟨parameters.epsilon, initialR old, F.links, F.layers⟩
        let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
          (CutComponent.remainderOf F.incidence sa.1).piece sa.2
        let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
          (CutComponent.remainderOf N.incidence
            (Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N wf A true)))).piece
              (sa.2.map (outputAtomEmbedding N wf A true))
        leaf.2.Legal (initialState (word.target leaf.1)) ∧
        Classified input word leaf ∧ GainPaidOnce (epsilon := parameters.epsilon) word leaf ∧
        ∃ nativeOutput : OperationTree.State F.incidence (Definition94Variables d F.incidence),
        ∃ nativeCells : Set (Definition94Variables d F.incidence),
        ∃ nativeCuts : List (ℕ × Finset F.incidence.Atom),
        ∃ history : List (Finset F.incidence.Atom × Finset F.incidence.Atom),
        ∃ index : Fin (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases,
          (∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
          nativeOutput.molecule = history.map nativePiece ∧
          @Eq N.incidence.CutMolecule (outputMolecule word leaf)
            (history.map parentPiece ++ q1217TallyComponents (fixedT old)) ∧
          Branch.cells leaf.2 = (q1217ActualOutputState N wf A true d ∘
            definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
              ((E.trace old.1).target_isFull input.full)) ⁻¹' nativeCells ∧
          nativeOutput.restriction = initialR old ∩ nativeCells ∧
          nativeOutput.molecule = nativeCuts.foldl
            (fun mol cut => CutMolecule.cutAt mol cut.1 cut.2)
            (CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ)) ∧
          @Eq (List (ℕ × Finset N.incidence.Atom))
            (q97ActualHalfPhaseBranchCutList input E phases leaf)
            (((@ite (List (ℕ × Finset N.incidence.Atom))
              ((Finset.univ : Finset N.incidence.Atom) ≠ ∅)
              (Classical.propDecidable ((Finset.univ : Finset N.incidence.Atom) ≠ ∅))
              [(0, A)] []) ++ nativeCuts.map
                (fun cut : ℕ × Finset F.incidence.Atom =>
                  (cut.1, cut.2.map (outputAtomEmbedding N wf A true)))) ++
            Branch.cutList (OperationTree.branchOfCuts N.incidence
              (Definition73RealAssociatedVariables d N.incidence)
              ((fixedT old).steps.map Prod.snd) (history.map parentPiece).length)) ∧
          q1217ActualOutputState N wf A true d ''
            (q97ActualHalfPhaseLeafRestriction input E phases leaf) = nativeOutput.restriction ∧
          (∀ i X, terminalComponentAt F.incidence nativeOutput.molecule i = some X →
            InitialGainGoodness.Component.IsGood gain
              ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
              (nativeOutput.molecule.take i) X →
            ∃ originalX, (outputMolecule word leaf)[i]? = some originalX ∧
              InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
                (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalX) ∧
          (q1217ActualRefinementGoodPositions gain ctx nativeOutput).card ≤
            goodComponentCount input word leaf ∧
          GoodnessContext.fourCount (outputMolecule word leaf) =
            T.fourCount + (fixedT old).fourCount ∧
          (fixedT old).fourCount + GoodnessContext.emptyEndCount N.incidence ≤
            rootCard source + (E.trace old.1).stepCount ∧
          badCount word leaf ≤ T.fourCount + rootCard source + (E.trace old.1).stepCount ∧
          nativeOutput.restriction ⊆ initialR old ∩
            {state | (q1217ActualSparseWitnessSplitting (D old) T (kS)).Part index state} ∧
          (q1217ActualRefinementChargedPositions gain ctx
            ⟨q1217TallyComponents T, initialR old ∩
              {state | (q1217ActualSparseWitnessSplitting (D old) T (kS)).Part index state}⟩).card ≤
            goodComponentCount input word leaf +
              (q1217FinalBadIndices F gain
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
                nativeOutput.molecule).card ∧
          (nativeOutput.restriction.Nonempty →
            q1217SparseWitnessCount ((Fintype.equivFin (q1217ActualSparseWitnessCode T (kS))).symm index) = kS →
            (lower.rhoThird : ℝ) / 160 < goodComponentCount input word leaf) ∧
          (primitivePortWordCode input originalD constants baseWord old =
            Fin.last (Fintype.card (q97PrimitivePortWitness source.molecule.data
                  (q97PrimitivePortWitnessRhoThreshold source constants))) →
            nativeOutput.restriction.Nonempty →
              ((q1217FinalBadIndices F gain
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
                nativeOutput.molecule).card : ℝ) ≤
                  constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)) ∧
          (nativeOutput.restriction = ∅ →
            (q1217FinalBadIndices F gain
              ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
              nativeOutput.molecule).card = 0) ∧
          q97ActualProfileOwnerFamily N wf A
            (q1218_actual_prefix_splittingData (E.trace old.1)
              (q97ActualFreeSparseSourceData source.molecule.data originalD))
            parameters.epsilon gain nativeOutput ∧
          ((lower.rhoThird : ℝ) / 160 ≤ (goodComponentCount input word leaf : ℝ) ∨
            (lower.rhoThird : ℝ) / 160 <
              ((q1217FinalBadIndices F gain
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
                nativeOutput.molecule).card : ℝ)) := by
  have produced := actual_half_full_profile_alternative_with_completion_inputs_of_source_clauses
    d constants K cEight six seven ten rootConstants fiveThin parameters source lowestSource
    layerCap clauseB sourceForests clusterCaps lifespans sourceNoTwo lowerD loopless degree
    input originalD originalEpsilon rootSmall gainSmall recSmall top thin hierarchy scale
  obtain ⟨positive, rhoNine, N, trace, completed, gamma, full, regular, noTwo, rho, steps,
    R, empty, ordered, _cap, _closed, _positive, upper, lower, lowerPositive, density, packet⟩ := produced
  exact ⟨positive, rhoNine, N, trace, completed, gamma, full, regular, noTwo, rho, steps,
    R, empty, ordered, upper, lower, lowerPositive, density, packet⟩

private theorem half_weighted_payment
    (rho bare s good roots bad four sigma u delta cFive cTen cThirteen cEight loss : ℝ)
    (uPositive : 0 < u) (deltaNonnegative : 0 ≤ delta) (sNonnegative : 0 ≤ s)
    (fivePositive : 0 < cFive) (tenPositive : 0 < cTen)
    (thirteenPositive : 0 < cThirteen) (lossNonnegative : 0 ≤ loss)
    (rhoUpper : rho ≤ 9 * bare) (bareUpper : bare ≤ cEight * s)
    (goodLower : s / 160 ≤ good) (fourUpper : four ≤ (2 / cFive) * s)
    (sigmaUpper : sigma ≤ bare / cTen) (badUpper : bad ≤ four + roots + sigma)
    (fivePayment : 2560 * delta ≤ u * cFive)
    (tenPayment : 1280 * delta * cEight ≤ u * cTen)
    (thirteenPayment : 5760 * cEight ≤ u * cThirteen) :
    cThirteen⁻¹ * rho - loss ≤ (u / 2) * good + delta * (roots - bad) := by
  have fiveCoefficient : 2 * delta / cFive ≤ u / 1280 := by
    apply (div_le_iff₀ fivePositive).mpr
    nlinarith [fivePayment]
  have tenCoefficient : delta * cEight / cTen ≤ u / 1280 := by
    apply (div_le_iff₀ tenPositive).mpr
    nlinarith [tenPayment]
  have rhoCoefficient : 9 * cEight / cThirteen ≤ u / 640 := by
    apply (div_le_iff₀ thirteenPositive).mpr
    nlinarith [thirteenPayment]
  have fourPayment : delta * four ≤ (u / 1280) * s := by
    calc
      delta * four ≤ delta * ((2 / cFive) * s) :=
        mul_le_mul_of_nonneg_left fourUpper deltaNonnegative
      _ = (2 * delta / cFive) * s := by ring
      _ ≤ (u / 1280) * s :=
        mul_le_mul_of_nonneg_right fiveCoefficient sNonnegative
  have sigmaPayment : delta * sigma ≤ (u / 1280) * s := by
    calc
      delta * sigma ≤ delta * (bare / cTen) :=
        mul_le_mul_of_nonneg_left sigmaUpper deltaNonnegative
      _ ≤ delta * ((cEight * s) / cTen) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right bareUpper tenPositive.le) deltaNonnegative
      _ = (delta * cEight / cTen) * s := by ring
      _ ≤ (u / 1280) * s :=
        mul_le_mul_of_nonneg_right tenCoefficient sNonnegative
  have debtPayment : delta * (bad - roots) ≤ (u / 1280) * s + (u / 1280) * s := by
    have debt : bad - roots ≤ four + sigma := by linarith
    have paid := mul_le_mul_of_nonneg_left debt deltaNonnegative
    nlinarith [fourPayment, sigmaPayment]
  have goodPayment : (u / 2) * (s / 160) ≤ (u / 2) * good :=
    mul_le_mul_of_nonneg_left goodLower (by positivity)
  have rhoPayment : cThirteen⁻¹ * rho ≤ (u / 640) * s := by
    calc
      cThirteen⁻¹ * rho ≤ cThirteen⁻¹ * (9 * bare) :=
        mul_le_mul_of_nonneg_left rhoUpper (inv_pos.mpr thirteenPositive).le
      _ ≤ cThirteen⁻¹ * (9 * (cEight * s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bareUpper (by norm_num))
          (inv_pos.mpr thirteenPositive).le
      _ = (9 * cEight / cThirteen) * s := by ring
      _ ≤ (u / 640) * s := mul_le_mul_of_nonneg_right rhoCoefficient sNonnegative
  nlinarith [mul_nonneg uPositive.le sNonnegative]


private theorem nineFiftyOne_of_same_half
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (constants : CombinationConstants) (K : LayerSelectionConstants) (cEight : ℝ)
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) (s four sigma : ℕ)
    (rhoNine : (source.definition71Rho : ℝ) ≤ 9 * (source.molecule.definition71Rho : ℝ))
    (bareUpper : (source.molecule.definition71Rho : ℝ) ≤ cEight * (s : ℝ))
    (goodLower : (s : ℝ) / 160 ≤ (goodComponentCount input word leaf : ℝ))
    (fourUpper : (four : ℝ) ≤ 2 * K.cFive⁻¹ * (s : ℝ))
    (sigmaUpper : (sigma : ℝ) ≤ K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (badUpper : badCount word leaf ≤ four + rootCard source + sigma)
    (fivePayment : 2560 * ((d : ℝ) - 1) ≤ upsilon d * K.cFive)
    (tenPayment : 1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen)
    (thirteenPayment : 5760 * cEight ≤ upsilon d * constants.cThirteen) :
    NineFiftyOne constants.toConstants input word leaf := by
  have dimension : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast input.dimension
  have deltaNonnegative : 0 ≤ (d : ℝ) - 1 := by linarith
  have totalGood : goodComponentCount input word leaf ≤ goodCount input word leaf := by
    change goodComponentCount input word leaf ≤
      goodComponentCount input word leaf + goodEmptyCount input word leaf
    omega
  have totalGoodLower := goodLower.trans (Nat.cast_le.mpr totalGood)
  have lossNonnegative : 0 ≤ errorLoss constants.toConstants family source := by
    cases family with
    | regular => exact le_rfl
    | error => exact mul_nonneg (zero_le_one.trans constants.cStar_one) (Nat.cast_nonneg _)
  have realFour : (four : ℝ) ≤ (2 / K.cFive) * (s : ℝ) := by
    simpa only [div_eq_mul_inv] using fourUpper
  have realSigma : (sigma : ℝ) ≤ (source.molecule.definition71Rho : ℝ) / K.cTen := by
    simpa only [div_eq_mul_inv, mul_comm] using sigmaUpper
  have realBad : (badCount word leaf : ℝ) ≤
      (four : ℝ) + (rootCard source : ℝ) + (sigma : ℝ) := by
    exact_mod_cast badUpper
  exact half_weighted_payment (source.definition71Rho : ℝ)
    (source.molecule.definition71Rho : ℝ) (s : ℝ) (goodCount input word leaf : ℝ)
    (rootCard source : ℝ) (badCount word leaf : ℝ) (four : ℝ) (sigma : ℝ)
    (upsilon d) ((d : ℝ) - 1) K.cFive K.cTen constants.cThirteen cEight
    (errorLoss constants.toConstants family source) (upsilon_pos d) deltaNonnegative
    (Nat.cast_nonneg s) (zero_lt_one.trans_le K.one_le_cFive)
    (zero_lt_one.trans_le K.one_le_cTen) constants.cThirteen_pos lossNonnegative
    rhoNine bareUpper totalGoodLower realFour realSigma realBad
    fivePayment tenPayment thirteenPayment


/- The inputs of this private scalar lemma are projections of the one
actual completed-prefix/Choice13 packet below. Public source inputs carry
only natural clauses and the before-epsilon numerical hierarchy. -/
private theorem root_paid_scalar_payment
    (rho bare s roots sigma rec cost dimension delta alpha cEight cTen cTwelve cThirteen gamma : ℝ)
    (deltaNonnegative : 0 ≤ delta)
    (dimensionBelow : dimension ≤ delta) (costNonnegative : 0 ≤ cost)
    (sNonnegative : 0 ≤ s) (gammaNonnegative : 0 ≤ gamma)
    (tenPositive : 0 < cTen) (twelvePositive : 0 < cTwelve)
    (thirteenPositive : 0 < cThirteen)
    (rhoNine : rho ≤ 9 * bare) (bareUpper : bare ≤ cEight * s)
    (rootSmall : roots ≤ cTwelve⁻¹ * rho)
    (sigmaSmall : sigma ≤ cTen⁻¹ * bare) (recSmall : rec ≤ cTen⁻¹ * bare)
    (costEq : cost = 2 * roots + 3 * sigma + 2 * (gamma + 1) * rec)
    (gammaPayment : 4 * delta * cEight * (2 * gamma + 5) ≤ alpha * cTen)
    (rootPayment : 72 * delta * cEight ≤ alpha * cTwelve)
    (gainPayment : 18 * cEight ≤ alpha * cThirteen) :
    dimension * cost ≤ alpha * s / 2 ∧ cThirteen⁻¹ * rho ≤ alpha * s / 2 := by
  have rhoUpper : rho ≤ 9 * cEight * s := by nlinarith only [rhoNine, bareUpper]
  have rootCoefficient : 18 * delta * cEight / cTwelve ≤ alpha / 4 := by
    apply (div_le_iff₀ twelvePositive).mpr
    nlinarith only [rootPayment]
  have recCoefficient : delta * cEight * (2 * gamma + 5) / cTen ≤ alpha / 4 := by
    apply (div_le_iff₀ tenPositive).mpr
    nlinarith only [gammaPayment]
  have gainCoefficient : 9 * cEight / cThirteen ≤ alpha / 2 := by
    apply (div_le_iff₀ thirteenPositive).mpr
    nlinarith only [gainPayment]
  have rootsUpper : roots ≤ 9 * cEight * s / cTwelve := by
    calc
      roots ≤ cTwelve⁻¹ * rho := rootSmall
      _ ≤ cTwelve⁻¹ * (9 * cEight * s) :=
        mul_le_mul_of_nonneg_left rhoUpper (inv_pos.mpr twelvePositive).le
      _ = 9 * cEight * s / cTwelve := by ring
  have rootDebt : delta * (2 * roots) ≤ (alpha / 4) * s := by
    calc
      _ ≤ delta * (2 * (9 * cEight * s / cTwelve)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left rootsUpper (by norm_num)) deltaNonnegative
      _ = (18 * delta * cEight / cTwelve) * s := by ring
      _ ≤ (alpha / 4) * s := mul_le_mul_of_nonneg_right rootCoefficient sNonnegative
  have sigmaUpper : sigma ≤ cEight * s / cTen := by
    calc
      sigma ≤ cTen⁻¹ * bare := sigmaSmall
      _ ≤ cTen⁻¹ * (cEight * s) :=
        mul_le_mul_of_nonneg_left bareUpper (inv_pos.mpr tenPositive).le
      _ = cEight * s / cTen := by ring
  have recUpper : rec ≤ cEight * s / cTen := by
    calc
      rec ≤ cTen⁻¹ * bare := recSmall
      _ ≤ cTen⁻¹ * (cEight * s) :=
        mul_le_mul_of_nonneg_left bareUpper (inv_pos.mpr tenPositive).le
      _ = cEight * s / cTen := by ring
  have coefficientNonnegative : 0 ≤ 2 * (gamma + 1) := by
    linarith only [gammaNonnegative]
  have debtUpper : 3 * sigma + 2 * (gamma + 1) * rec ≤
      (2 * gamma + 5) * (cEight * s / cTen) := by
    have first := mul_le_mul_of_nonneg_left sigmaUpper (by norm_num : (0 : ℝ) ≤ 3)
    have second := mul_le_mul_of_nonneg_left recUpper coefficientNonnegative
    nlinarith only [first, second]
  have recDebt : delta * (3 * sigma + 2 * (gamma + 1) * rec) ≤ (alpha / 4) * s := by
    calc
      _ ≤ delta * ((2 * gamma + 5) * (cEight * s / cTen)) :=
        mul_le_mul_of_nonneg_left debtUpper deltaNonnegative
      _ = (delta * cEight * (2 * gamma + 5) / cTen) * s := by ring
      _ ≤ (alpha / 4) * s := mul_le_mul_of_nonneg_right recCoefficient sNonnegative
  have deltaDebt : delta * cost ≤ alpha * s / 2 := by
    rw [costEq]
    nlinarith only [rootDebt, recDebt]
  have gainDebt : cThirteen⁻¹ * rho ≤ alpha * s / 2 := by
    calc
      _ ≤ cThirteen⁻¹ * (9 * cEight * s) :=
        mul_le_mul_of_nonneg_left rhoUpper (inv_pos.mpr thirteenPositive).le
      _ = (9 * cEight / cThirteen) * s := by ring
      _ ≤ (alpha / 2) * s := mul_le_mul_of_nonneg_right gainCoefficient sNonnegative
      _ = alpha * s / 2 := by ring
  exact ⟨(mul_le_mul_of_nonneg_right dimensionBelow costNonnegative).trans deltaDebt, gainDebt⟩

/-- Close the original scalar debt preparation before entering the dependent
half-phase Word frame. The same original source counts and selected constants
pay the same literal completion cost; no execution is selected here. -/
private theorem selected_half_root_scalar_payment
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants) (cEight : ℝ)
    (source : InitialGainMolecule) (gamma layers s sigma : ℕ)
    (rhoNine : (source.definition71Rho : ℝ) ≤ 9 * (source.molecule.definition71Rho : ℝ))
    (bareUpper : (source.molecule.definition71Rho : ℝ) ≤ cEight * (s : ℝ))
    (rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (sigmaSmall : (sigma : ℝ) ≤ K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (gammaPayment : 4 * ((d : ℝ) + upsilon d / 2) * cEight *
      (2 * (gamma : ℝ) + 5) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (layers : ℝ))) * K.cTen)
    (rootPayment : 72 * ((d : ℝ) + upsilon d / 2) * cEight ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (layers : ℝ))) * constants.cTwelve)
    (gainPayment : 18 * cEight ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (layers : ℝ))) * constants.cThirteen) :
    let alpha := upsilon d ^ 2 /
      (8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (layers : ℝ))
    (d : ℝ) *
        ((2 * source.molecule.data.layers.rootLineNumber + 3 * sigma +
          2 * ((gamma + 1) * layerSelectionTotalRecollisions source.molecule.data.layers
            source.molecule.wellFormed.bondOrientation) : ℕ) : ℝ) ≤ alpha * (s : ℝ) / 2 ∧
      constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) ≤ alpha * (s : ℝ) / 2 := by
  intro alpha
  let delta := (d : ℝ) + upsilon d / 2
  have uPositive := upsilon_pos d
  have deltaNonnegative : 0 ≤ delta :=
    add_nonneg (Nat.cast_nonneg d) (div_nonneg uPositive.le (by norm_num))
  have dimensionBelow : (d : ℝ) ≤ delta := by
    dsimp only [delta]
    linarith only [uPositive]
  have rootEq : source.molecule.data.layers.rootLineNumber = rootCard source := by
    unfold rootCard Proposition97Blueprint.rootCard LayerData.rootLineNumber
    rw [LayerData.linesCrossingAt_top_eq_rootLines]
  exact root_paid_scalar_payment
    (source.definition71Rho : ℝ) (source.molecule.definition71Rho : ℝ)
    (s : ℝ) (source.molecule.data.layers.rootLineNumber : ℝ) (sigma : ℝ)
    (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ)
    ((2 * source.molecule.data.layers.rootLineNumber + 3 * sigma +
      2 * ((gamma + 1) * layerSelectionTotalRecollisions
        source.molecule.data.layers source.molecule.wellFormed.bondOrientation) : ℕ) : ℝ)
    (d : ℝ) delta alpha cEight K.cTen constants.cTwelve constants.cThirteen
    (gamma : ℝ) deltaNonnegative dimensionBelow (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (zero_lt_one.trans_le K.one_le_cTen) constants.cTwelve_pos constants.cThirteen_pos
    rhoNine bareUpper (by simpa only [rootEq] using rootSmall.le) sigmaSmall recSmall
    (by push_cast; ring) gammaPayment rootPayment gainPayment

private theorem nine_of_corrected_score
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (constants : CombinationConstants) (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (score : constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) ≤
      upsilon d / 2 * (goodCount input word leaf : ℝ) -
        ((d : ℝ) - 1) * (badCount word leaf : ℝ)) :
    NineFiftyOne constants.toConstants input word leaf := by
  have dimension : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast input.dimension
  have roots : 0 ≤ ((d : ℝ) - 1) * (rootCard source : ℝ) :=
    mul_nonneg (by linarith only [dimension]) (Nat.cast_nonneg _)
  have loss : 0 ≤ errorLoss constants.toConstants family source := by
    cases family with
    | regular => exact le_rfl
    | error => exact mul_nonneg (zero_le_one.trans constants.cStar_one) (Nat.cast_nonneg _)
  unfold NineFiftyOne
  nlinarith only [score, roots, loss]

private theorem replacement_completed_score_of_credit
    {u dimension alpha s prefixGain finalGood bad debt reward : ℝ}
    (credit : alpha * s < prefixGain)
    (retained : prefixGain ≤ u / 2 * finalGood - dimension * bad + dimension * debt)
    (debtPaid : dimension * debt ≤ alpha * s / 2)
    (rewardPaid : reward ≤ alpha * s / 2) (badNonnegative : 0 ≤ bad) :
    reward ≤ u / 2 * finalGood - (dimension - 1) * bad := by
  have gainPaid : reward ≤ u / 2 * finalGood - dimension * bad := by
    linarith only [credit, retained, debtPaid, rewardPaid]
  calc
    reward ≤ u / 2 * finalGood - dimension * bad := gainPaid
    _ ≤ u / 2 * finalGood - (dimension - 1) * bad := by
      nlinarith only [badNonnegative]

/-- One all-layer source and one SAME Terminal packet produce a same-cell
actual replacement Word. The selected-half NONE scope includes every
original E code; no original E NONE guard is used. Large-J leaves execute
their real full-owner Choice13 Run and one root-paid completion. -/
private theorem replacement_no_thirtyThreeB_of_component_shape
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (sa : Finset data.incidence.Atom × Finset data.incidence.Atom)
    (shape : (((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsTwo ∨
      ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsThree ∨
      ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsFour ∨
      ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsThirtyThreeA) ∨
      ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsFortyFour) :
    ¬ ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsThirtyThreeB := by
  intro bad
  have rawBad := (CutComponent.piece_remainderOf_isThirtyThreeB_iff data.incidence
    wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mp bad
  rcases shape with normal | fortyFour
  · have rawShape : data.incidence.PieceIsTwo sa.1 sa.2 ∨
        data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2 ∨
          data.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
      rcases normal with two | three | four | pairA
      · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff data.incidence
          wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mp two)
      · exact Or.inr (Or.inl ((CutComponent.piece_remainderOf_isThree_iff data.incidence
          wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mp three))
      · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff data.incidence
          wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mp four)))
      · exact Or.inr (Or.inr (Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff data.incidence
          wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mp pairA)))
    exact (p1218_lower_finish_noExceptional rawShape).1 rawBad
  · have rawFortyFour := (CutComponent.piece_remainderOf_isFortyFour_iff data.incidence
      wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mp fortyFour
    exact data.incidence.false_of_pieceIsPairOfDegree
      (data.incidence.pieceIsPairOfDegree_of_pieceIsThirtyThree rawBad.1)
      (data.incidence.pieceIsPairOfDegree_of_pieceIsFortyFour rawFortyFour) (by decide)

/-- Complete only the supplied actual Choice13 result, with its original
root/step/recollision debit and the already derived scalar payment. -/
private theorem replacement_selected_completion_score
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (full : N.data.IsFull) (noTwo : N.data.incidence.NoTwoOvSegments)
    (gamma : ℕ) (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ gamma + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (layer : AtomLayer N.data.layers.bounds) {d : ℕ}
    (D : N.data.incidence.SplittingData d) (support : Set (Definition94Variables d N.data.incidence))
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (result : ActualUniformOriginalChoice13Runs N.data (N.data.layers.atomsAt layer) D support family gamma)
    (gain : InitialGainSet N.data) (alpha s reward : ℝ) :
    let ctx : GoodnessContext d N.data.incidence := ⟨D.eps, support, N.data.links, N.data.layers⟩
    let chosen := actualNativePrimitivePortChoice13Run result
    let cost := 2 * source.molecule.data.layers.rootLineNumber + 3 * trace.stepCount +
      2 * ((gamma + 1) * layerSelectionTotalRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation)
    (alpha * s < proposition1217Gain d
      (ctx.goodCount (chosen.steps.map (fun sa =>
        (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2))) chosen.fourCount) →
    (d : ℝ) * (cost : ℝ) ≤ alpha * s / 2 →
    reward ≤ alpha * s / 2 →
    ∃ (suffix T : N.data.incidence.proposition1217Tally),
      T.start = Finset.univ ∧ T.steps = chosen.steps ++ suffix.steps ∧
      (∀ sa ∈ suffix.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
          N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ i X, (q1217TallyComponents T)[i]? = some X →
        InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take i) X ∨
          InitialGainGoodness.Component.IsNormal gain ctx ((q1217TallyComponents T).take i) X ∨
            GoodnessContext.IsBad X) ∧
      reward ≤ upsilon d / 2 * (ctx.goodCount (q1217TallyComponents T) : ℝ) -
        ((d : ℝ) - 1) * (GoodnessContext.badCount (q1217TallyComponents T) : ℝ) := by
  intro ctx chosen cost credit debtPaid rewardPaid
  obtain ⟨suffix, T, _sameRemaining, _suffixStart, whole, steps, _four,
      _upperComponents, _suffixBudget, shapes, classified, _bad, _goodKept, gainKept, _actualSuffix⟩ :=
    q97_actual_uniform_choice13_root_paid_completion source N clauseB forests lifespans trace
      full noTwo gamma R empty cap parent closed positive layer D support family result gain
  refine ⟨suffix, T, whole, steps, shapes, classified, ?_⟩
  have badNonnegative : (0 : ℝ) ≤ (GoodnessContext.badCount (q1217TallyComponents T) : ℝ) :=
    Nat.cast_nonneg _
  dsimp only [proposition1217Gain] at credit gainKept
  exact replacement_completed_score_of_credit
    (u := upsilon d) (dimension := (d : ℝ)) (alpha := alpha) (s := s)
    credit gainKept debtPaid rewardPaid badNonnegative


/-- The supplied completed tally preserves the same chosen prefix inventory
and the actual suffix's no-B shapes; no run is executed here. -/
private theorem replacement_completed_no_thirtyThreeB
    (N : LabeledMolecule) (regular : N.data.incidence.IsRegular) {d : ℕ}
    {L : Finset N.data.incidence.Atom} {D : N.data.incidence.SplittingData d}
    {support : Set (Definition94Variables d N.data.incidence)}
    {family : Finset (N.data.incidence.Atom × N.data.incidence.Atom)} {gamma : ℕ}
    (result : ActualUniformOriginalChoice13Runs N.data L D support family gamma)
    (suffix T : N.data.incidence.proposition1217Tally)
    (steps : T.steps = (actualNativePrimitivePortChoice13Run result).steps ++ suffix.steps)
    (shapes : ∀ sa ∈ suffix.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
      N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) :
    ∀ X ∈ q1217TallyComponents T, ¬ X.IsThirtyThreeB := by
  intro X memberX
  change X ∈ T.steps.map
    (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2) at memberX
  rw [steps, List.map_append] at memberX
  rcases List.mem_append.mp memberX with before | after
  · obtain ⟨sa, recorded, rfl⟩ := List.mem_map.mp before
    have chosenRead := actual_native_primitive_port_choice13_run_program result
    exact replacement_no_thirtyThreeB_of_component_shape N.data N.wellFormed regular sa
      (chosenRead.2.2.2.2.1 sa recorded)
  · obtain ⟨sa, recorded, rfl⟩ := List.mem_map.mp after
    have rawNot := (p1218_lower_finish_noExceptional (shapes sa recorded)).1
    exact fun bad => rawNot ((CutComponent.piece_remainderOf_isThirtyThreeB_iff N.data.incidence
      N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mp bad)


/-- Read back the supplied replacement table on its same actual old Word.
This closed proof makes no half-source, owner or completion selection. -/
private theorem replacement_word_classified_nine
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (constants : CombinationConstants) (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
    (oldClassified : ∀ old : Leaf word, Classified input word old)
    (replacementWhole : ∀ old tally,
      replacements old = some tally → tally.start = Finset.univ)
    (noneNine : ∀ old : Leaf word,
      replacements old = none → NineFiftyOne constants.toConstants input word old)
    (someClassified : ∀ old : Leaf word, ∀ tally,
      replacements old = some tally →
        ∀ i X, (q1217TallyComponents tally)[i]? = some X →
          InitialGainGoodness.Component.IsGood (inheritedGain word old)
              (goodnessContext input word old) ((q1217TallyComponents tally).take i) X ∨
            InitialGainGoodness.Component.IsNormal (inheritedGain word old)
              (goodnessContext input word old) ((q1217TallyComponents tally).take i) X ∨
            GoodnessContext.IsBad X)
    (someScore : ∀ old : Leaf word, ∀ tally,
      replacements old = some tally →
        constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) ≤
          upsilon d / 2 *
            ((goodnessContext input word old).goodCount (q1217TallyComponents tally) : ℝ) -
            ((d : ℝ) - 1) *
              (GoodnessContext.badCount (q1217TallyComponents tally) : ℝ)) :
    let next := actualLeafReplacementWord input word replacements
    ∀ leaf : Leaf next,
      leaf.2.Legal (initialState (next.target leaf.1)) ∧ Classified input next leaf ∧
        GainPaidOnce (epsilon := epsilon) next leaf ∧
        NineFiftyOne constants.toConstants input next leaf ∧
        originalCell input next leaf = originalCell input word
          (actualLeafReplacementWordOldLeaf input word replacements leaf) ∧
        @Eq (GoodnessContext d (next.target leaf.1).incidence)
          (@goodnessContext source family d epsilon input next leaf)
          (@goodnessContext source family d epsilon input word
            (actualLeafReplacementWordOldLeaf input word replacements leaf)) := by
  intro next leaf
  let old := actualLeafReplacementWordOldLeaf input word replacements leaf
  obtain ⟨legal, paid, context, cardinal, actual⟩ := actual_leaf_replacement_word_readback
    input word replacements oldLegal replacementWhole leaf
  have originalCell := actual_leaf_replacement_word_original_cell input word replacements leaf
  refine ⟨legal, ?_, paid, ?_, originalCell, context⟩
  · cases same : replacements old with
    | none =>
        have oldClass := oldClassified old
        rw [same] at actual
        change ∀ i (X : (word.target old.1).incidence.CutComponent),
          (outputMolecule next leaf)[i]? = some X →
            InitialGainGoodness.Component.IsGood (inheritedGain word old)
                (goodnessContext input next leaf) ((outputMolecule next leaf).take i) X ∨
              InitialGainGoodness.Component.IsNormal (inheritedGain word old)
                (goodnessContext input next leaf) ((outputMolecule next leaf).take i) X ∨
              GoodnessContext.IsBad X
        rw [actual, context]
        exact oldClass
    | some tally =>
        have tallyClass := someClassified old tally same
        rw [same] at actual
        change ∀ i (X : (word.target old.1).incidence.CutComponent),
          (outputMolecule next leaf)[i]? = some X →
            InitialGainGoodness.Component.IsGood (inheritedGain word old)
                (goodnessContext input next leaf) ((outputMolecule next leaf).take i) X ∨
              InitialGainGoodness.Component.IsNormal (inheritedGain word old)
                (goodnessContext input next leaf) ((outputMolecule next leaf).take i) X ∨
              GoodnessContext.IsBad X
        rw [actual, context]
        exact tallyClass
  · cases same : replacements old with
    | none =>
        have oldNine := noneNine old same
        have counts := actual_leaf_replacement_word_kept_counts
          input word replacements oldLegal replacementWhole leaf same
        change constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) -
            errorLoss constants.toConstants family source ≤
          upsilon d / 2 * (goodCount input next leaf : ℝ) +
            ((d : ℝ) - 1) * ((rootCard source : ℝ) - (badCount next leaf : ℝ))
        rw [counts.1, counts.2]
        exact oldNine
    | some tally =>
        have tallyScore := someScore old tally same
        have fullAtLeaf := (word.trace old.1).target_isFull input.full
        have wf := (word.trace old.1).target_wellFormed
        have four := q1217_actual_tally_context_four_count wf.linePathWellFormed wf.parentAcyclic
          ((word.target old.1).incidence.isRegular_of_isFull fullAtLeaf) tally
        have nativeScore := actual_leaf_replacement_word_tally_score_with_four
          input word replacements oldLegal replacementWhole leaf tally same
        have readScore : constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) ≤
            upsilon d / 2 * (goodCount input next leaf : ℝ) -
              ((d : ℝ) - 1) * (badCount next leaf : ℝ) := by
          simp only [GoodnessContext.badCount, four, Nat.cast_add] at tallyScore
          simp only [proposition1217Gain] at nativeScore
          nlinarith only [tallyScore, nativeScore]
        exact nine_of_corrected_score constants input next leaf readScore


/-- Close the literal tally lookup before its use in the dependent half-phase
frame. The lookup is definitionally the same List GetElem? value. -/
private def replacement_tally_component_at {M : RawIncidence}
    (tally : M.proposition1217Tally) (index : ℕ) : Option M.CutComponent :=
  (q1217TallyComponents tally)[index]?


/-- Produce one replacement entry from the already selected phase and its literal
owner packet. No half source or Terminal phase is selected here; the supplied
owner Choice13 result is completed once on its actual carrier. -/
private theorem replacement_entry_of_selected_half_phase
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants) (cEight : ℝ)
    (parameters : Proposition325Parameters) (source : InitialGainMolecule)
    (lowestSource : source.molecule.data.layers.bounds.ellLo = 1)
    (layerCap : source.molecule.data.layers.bounds.ellHi ≤ parameters.L)
    (clauseB : ∀ layer,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (sourceForests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (clusterCaps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (parameters.Gamma : ℤ))
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    {family : Family} (input : QualifiedSourceInput source family d parameters.epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = parameters.epsilon)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl
      (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).toList)
    (full : N.data.IsFull) (regular : N.data.incidence.IsRegular)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (cap : ∀ atom, R.index atom ≤ parameters.Gamma + 1)
    (closed : ∀ layer : AtomLayer N.data.layers.bounds,
      N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (A : Finset N.data.incidence.Atom) (s four : ℕ)
    (rhoNine : (source.definition71Rho : ℝ) ≤ 9 * (source.molecule.definition71Rho : ℝ))
    (bareUpper : (source.molecule.definition71Rho : ℝ) ≤ cEight * (s : ℝ))
    (fourPaid : (four : ℝ) ≤ 2 * K.cFive⁻¹ * (s : ℝ))
    (sigmaSmall : (trace.stepCount : ℝ) ≤ K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (fivePayment : 2560 * ((d : ℝ) - 1) ≤ upsilon d * K.cFive)
    (tenPayment : 1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen)
    (thirteenPayment : 5760 * cEight ≤ upsilon d * constants.cThirteen)
    (preSplit : OperationTree source.molecule.data.incidence
      (Definition73RealAssociatedVariables d source.molecule.data.incidence))
    (noCut : NoCut preSplit) (certified : SplitCertified preSplit) :
    let alpha := upsilon d ^ 2 /
      (8 * (upsilon d * ((parameters.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (parameters.L : ℝ))
    let E := replacement_supplied_prefix_frame source d N trace preSplit noCut certified
    let F := generalCutOutputData N.data N.wellFormed A true
    let gain := q1217ActualOutputGain N.data N.wellFormed A
      (q1218ActualInitialGain trace source.gain) true
    ∀ (phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed)),
    let word := leafPhaseWord input E phases
    ∀ (leaf : Leaf word)
      (nativeOutput : OperationTree.State F.incidence (Definition94Variables d F.incidence)),
    (q1217ActualOutputState N.data N.wellFormed A true d ''
      q97ActualHalfPhaseLeafRestriction input E phases leaf = nativeOutput.restriction) →
    (nativeOutput.restriction = ∅ →
      (q1217FinalBadIndices F gain
        (⟨parameters.epsilon, nativeOutput.restriction, F.links, F.layers⟩ :
          GoodnessContext d F.incidence) nativeOutput.molecule).card = 0) →
    q97ActualProfileOwnerFamily N.data N.wellFormed A
      (q1218_actual_prefix_splittingData (E.trace
        (leafPhaseWordBranchEquiv input E phases leaf.1).1)
        (q97ActualFreeSparseSourceData source.molecule.data originalD))
      parameters.epsilon gain nativeOutput →
    ((s : ℝ) / 160 ≤ (goodComponentCount input word leaf : ℝ) ∨
      (s : ℝ) / 160 < ((q1217FinalBadIndices F gain
        (⟨parameters.epsilon, nativeOutput.restriction, F.links, F.layers⟩ :
          GoodnessContext d F.incidence) nativeOutput.molecule).card : ℝ)) →
    badCount word leaf ≤ four + rootCard source + trace.stepCount →
    (d : ℝ) * ((2 * source.molecule.data.layers.rootLineNumber + 3 * trace.stepCount +
      2 * ((parameters.Gamma + 1) * layerSelectionTotalRecollisions
        source.molecule.data.layers source.molecule.wellFormed.bondOrientation) : ℕ) : ℝ) ≤
          alpha * (s : ℝ) / 2 →
    constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) ≤ alpha * (s : ℝ) / 2 →
    ∃ replacement : Option (word.target leaf.1).incidence.proposition1217Tally,
      (∀ tally, replacement = some tally → tally.start = Finset.univ) ∧
      (replacement = none → NineFiftyOne constants.toConstants input word leaf) ∧
      (∀ tally, replacement = some tally →
        (∀ (i : ℕ) (X : (word.target leaf.1).incidence.CutComponent),
          @replacement_tally_component_at (word.target leaf.1).incidence tally i = some X →
          InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
              (goodnessContext input word leaf) ((q1217TallyComponents tally).take i) X ∨
            InitialGainGoodness.Component.IsNormal (inheritedGain word leaf)
              (goodnessContext input word leaf) ((q1217TallyComponents tally).take i) X ∨
            GoodnessContext.IsBad X) ∧
        constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) ≤
          upsilon d / 2 *
            ((goodnessContext input word leaf).goodCount (q1217TallyComponents tally) : ℝ) -
          ((d : ℝ) - 1) *
            (GoodnessContext.badCount (q1217TallyComponents tally) : ℝ) ∧
        (∀ X ∈ q1217TallyComponents tally, ¬ X.IsThirtyThreeB)) := by
  intro alpha E F gain phases word leaf nativeOutput imageEq emptyBudget
    ownerFamily alternative badBudget debtPaid rewardPaid
  have positiveLayers : 0 < parameters.L := by
    have bounds := source.molecule.data.layers.bounds.nonempty
    rw [lowestSource] at bounds
    omega
  let capParameters := parameters.fParameters
    ⟨1, by rw [Finset.mem_Icc]; omega⟩
  have dimensionPositive : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (by have := input.dimension; omega)
  have layersPositive : (0 : ℝ) < (parameters.L : ℝ) := Nat.cast_pos.mpr positiveLayers
  have coefficientPositive := replacement_owner_coefficients_positive
    d parameters.Gamma parameters.L dimensionPositive layersPositive
  by_cases enough : (s : ℝ) / 160 ≤ (goodComponentCount input word leaf : ℝ)
  · refine ⟨none, ?_, ?_, ?_⟩
    · intro tally impossible
      cases impossible
    · intro _same
      exact nineFiftyOne_of_same_half constants K cEight input word leaf s
        four trace.stepCount rhoNine bareUpper enough fourPaid sigmaSmall badBudget
        fivePayment tenPayment thirteenPayment
    · intro tally impossible
      cases impossible
  · have large := alternative.resolve_left enough
    let nativeD := q1218_actual_prefix_splittingData (word.trace leaf.1)
      (q97ActualFreeSparseSourceData source.molecule.data originalD)
    have ownerGain := q97_actual_profile_word_leaf_full_owner_choice13_gain_of_completed
      (parameters := capParameters) sourceForests sourceNoTwo clusterCaps input originalD
      originalEpsilon word leaf completed A nativeOutput ownerFamily imageEq.le
      parameters.L lowestSource layerCap
    dsimp only at ownerGain
    obtain ⟨epsilonRead, ownerPairs, ownerCard, ownerImage, ownerPorts, ownerApart, ownerChoice⟩ := ownerGain
    have supportPresent : (goodnessContext input word leaf).restriction.Nonempty := by
      by_contra missing
      have blank : (goodnessContext input word leaf).restriction = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp missing
      have outputEmpty : nativeOutput.restriction = ∅ :=
        replacement_phase_native_empty input E phases leaf A nativeOutput.restriction imageEq blank
      have zero := emptyBudget outputEmpty
      rw [zero, Nat.cast_zero] at large
      linarith only [large, (Nat.cast_nonneg s : (0 : ℝ) ≤ (s : ℝ))]
    dsimp only [q97ActualUniformOwnerFamilyChoice13Gain] at ownerChoice
    rcases ownerChoice with blank | ⟨layer, result, fiberBound, oneProgram, threeProgram,
      sameEnd, chosenStart, chosenEnd, chosenProgram, chosenCredit⟩
    · exact False.elim ((Set.not_nonempty_empty) (blank ▸ supportPresent))
    · have sameContext :
          (⟨nativeD.eps, (goodnessContext input word leaf).restriction,
            N.data.links, N.data.layers⟩ : GoodnessContext d N.data.incidence) =
              goodnessContext input word leaf := by
        rw [epsilonRead]
        rfl
      have wordContext :
          (⟨nativeD.eps, (goodnessContext input word leaf).restriction,
            (word.target leaf.1).links, (word.target leaf.1).layers⟩ :
              GoodnessContext d (word.target leaf.1).incidence) =
                goodnessContext input word leaf := by
        rw [epsilonRead]
        rfl
      rw [wordContext] at chosenCredit
      have creditLarge : alpha * (s : ℝ) <
          proposition1217Gain d
            ((goodnessContext input word leaf).goodCount
              ((actualNativePrimitivePortChoice13Run result).steps.map (fun sa =>
                (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)))
            (actualNativePrimitivePortChoice13Run result).fourCount := by
        have actualBadRead := replacement_supplied_phase_final_bad_read
          input N trace preSplit noCut certified A phases leaf nativeOutput
        have cardinalLarge : (s : ℝ) / 160 < (ownerPairs.card : ℝ) := by
          rw [ownerCard, actualBadRead]
          exact large
        have multiplied := mul_lt_mul_of_pos_left cardinalLarge coefficientPositive.2.2
        have coefficient : upsilon d ^ 2 /
            (8 * (upsilon d * ((parameters.Gamma : ℝ) + 1) + (d : ℝ)) * (parameters.L : ℝ)) *
              ((s : ℝ) / 160) = alpha * (s : ℝ) := by
          dsimp only [alpha]
          field_simp
        rw [coefficient] at multiplied
        exact multiplied.trans_le chosenCredit
      have helperCredit : alpha * (s : ℝ) <
          proposition1217Gain d
            ((⟨nativeD.eps, (goodnessContext input word leaf).restriction,
              N.data.links, N.data.layers⟩ : GoodnessContext d N.data.incidence).goodCount
              ((actualNativePrimitivePortChoice13Run result).steps.map (fun sa =>
                (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)))
            (actualNativePrimitivePortChoice13Run result).fourCount := by
        rw [sameContext]
        exact creditLarge
      have selectedCompletion := replacement_selected_completion_score source N
        clauseB sourceForests lifespans trace full noTwo parameters.Gamma R empty cap ordered
        closed positive layer nativeD (goodnessContext input word leaf).restriction
        (ownerPairs.filter (fun pr => N.data.layers.atomLayer pr.1 = layer)) result
        (inheritedGain word leaf) alpha (s : ℝ)
        (constants.cThirteen⁻¹ * (source.definition71Rho : ℝ))
        helperCredit debtPaid rewardPaid
      obtain ⟨suffix, completedT, completedStart, completedSteps, suffixShapes,
        completedClass, scoreLower⟩ := selectedCompletion
      rw [sameContext] at completedClass scoreLower
      have completedNoThirtyThreeB := replacement_completed_no_thirtyThreeB
        N regular result suffix completedT completedSteps suffixShapes
      refine ⟨some completedT, ?_, ?_, ?_⟩
      · intro tally same
        have equal : completedT = tally := Option.some.inj same
        change tally.start = (Finset.univ : Finset N.data.incidence.Atom)
        rw [← equal]
        exact completedStart
      · intro impossible
        cases impossible
      · intro tally same
        have equal : completedT = tally := Option.some.inj same
        subst tally
        exact ⟨completedClass, scoreLower, completedNoThirtyThreeB⟩


/-- Read the genuine no-B inventory of the same supplied replacement table.
The absent entry uses the retained old list; a present entry uses its tally. -/
private theorem replacement_word_no_thirtyThreeB
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
    (whole : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
    (oldNoThirtyThreeB : ∀ old : Leaf word,
      ∀ X ∈ outputMolecule word old, ¬ X.IsThirtyThreeB)
    (someNoThirtyThreeB : ∀ old : Leaf word, ∀ tally,
      replacements old = some tally → ∀ X ∈ q1217TallyComponents tally, ¬ X.IsThirtyThreeB) :
    let next := actualLeafReplacementWord input word replacements
    ∀ leaf : Leaf next, ∀ X ∈ outputMolecule next leaf, ¬ X.IsThirtyThreeB := by
  intro next leaf
  let old := actualLeafReplacementWordOldLeaf input word replacements leaf
  have actual := (actual_leaf_replacement_word_readback
    input word replacements oldLegal whole leaf).2.2.2.2
  change ∀ X : (word.target old.1).incidence.CutComponent,
    X ∈ outputMolecule next leaf → ¬ X.IsThirtyThreeB
  cases same : replacements old with
  | none =>
      rw [same] at actual
      rw [actual]
      exact oldNoThirtyThreeB old
  | some tally =>
      rw [same] at actual
      rw [actual]
      exact someNoThirtyThreeB old tally same


/-- Minimal facts read once from the supplied Terminal leaf. The native datum,
owner family and physical image remain those of that same leaf. -/
private def replacement_supplied_phase_payload
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (preSplit : OperationTree source.molecule.data.incidence
      (Definition73RealAssociatedVariables d source.molecule.data.incidence))
    (noCut : NoCut preSplit) (certified : SplitCertified preSplit)
    (A : Finset N.data.incidence.Atom) (s four : ℕ) :
    let E := replacement_supplied_prefix_frame source d N trace preSplit noCut certified
    ∀ _phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed), Prop :=
  let E := replacement_supplied_prefix_frame source d N trace preSplit noCut certified
  fun phases =>
    let word := leafPhaseWord input E phases
    let F := generalCutOutputData N.data N.wellFormed A true
    let gain := q1217ActualOutputGain N.data N.wellFormed A
      (q1218ActualInitialGain trace source.gain) true
    ∀ leaf : Leaf word,
      leaf.2.Legal (initialState (word.target leaf.1)) ∧ Classified input word leaf ∧
      (∀ X ∈ outputMolecule word leaf, ¬ X.IsThirtyThreeB) ∧
      ∃ nativeOutput : OperationTree.State F.incidence (Definition94Variables d F.incidence),
        (q1217ActualOutputState N.data N.wellFormed A true d ''
          q97ActualHalfPhaseLeafRestriction input E phases leaf = nativeOutput.restriction) ∧
        (nativeOutput.restriction = ∅ →
          (q1217FinalBadIndices F gain
            (⟨epsilon, nativeOutput.restriction, F.links, F.layers⟩ :
              GoodnessContext d F.incidence) nativeOutput.molecule).card = 0) ∧
        q97ActualProfileOwnerFamily N.data N.wellFormed A
          (q1218_actual_prefix_splittingData trace
            (q97ActualFreeSparseSourceData source.molecule.data originalD))
          epsilon gain nativeOutput ∧
        ((s : ℝ) / 160 ≤ (goodComponentCount input word leaf : ℝ) ∨
          (s : ℝ) / 160 < ((q1217FinalBadIndices F gain
            (⟨epsilon, nativeOutput.restriction, F.links, F.layers⟩ :
              GoodnessContext d F.incidence) nativeOutput.molecule).card : ℝ)) ∧
        badCount word leaf ≤ four + rootCard source + trace.stepCount

/-- Assemble one supplied Word's actual replacement entries in a closed Word
frame. The entries, selection and per-entry execution are already supplied. -/
private theorem replacement_table_from_entries
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (constants : CombinationConstants) (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d)
    (oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
    (oldClassified : ∀ old : Leaf word, Classified input word old)
    (oldNoThirtyThreeB : ∀ old : Leaf word,
      ∀ X ∈ outputMolecule word old, ¬ X.IsThirtyThreeB)
    (entries : ∀ old : Leaf word,
      ∃ replacement : Option (word.target old.1).incidence.proposition1217Tally,
        (∀ tally, replacement = some tally → tally.start = Finset.univ) ∧
        (replacement = none → NineFiftyOne constants.toConstants input word old) ∧
        (∀ tally, replacement = some tally →
          (∀ i X, (q1217TallyComponents tally)[i]? = some X →
            InitialGainGoodness.Component.IsGood (inheritedGain word old)
                (goodnessContext input word old) ((q1217TallyComponents tally).take i) X ∨
              InitialGainGoodness.Component.IsNormal (inheritedGain word old)
                (goodnessContext input word old) ((q1217TallyComponents tally).take i) X ∨
              GoodnessContext.IsBad X) ∧
          constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) ≤
            upsilon d / 2 *
              ((goodnessContext input word old).goodCount (q1217TallyComponents tally) : ℝ) -
            ((d : ℝ) - 1) *
              (GoodnessContext.badCount (q1217TallyComponents tally) : ℝ) ∧
          (∀ X ∈ q1217TallyComponents tally, ¬ X.IsThirtyThreeB))) :
    ∃ replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally,
      (∀ old tally, replacements old = some tally → tally.start = Finset.univ) ∧
      let next := actualLeafReplacementWord input word replacements
      Fintype.card (Leaf next) = Fintype.card (Leaf word) ∧
      ∀ leaf : Leaf next,
        leaf.2.Legal (initialState (next.target leaf.1)) ∧ Classified input next leaf ∧
        GainPaidOnce (epsilon := epsilon) next leaf ∧
        NineFiftyOne constants.toConstants input next leaf ∧
        originalCell input next leaf = originalCell input word
          (actualLeafReplacementWordOldLeaf input word replacements leaf) ∧
        @Eq (GoodnessContext d (next.target leaf.1).incidence)
          (@goodnessContext source family d epsilon input next leaf)
          (@goodnessContext source family d epsilon input word
            (actualLeafReplacementWordOldLeaf input word replacements leaf)) ∧
        (∀ X ∈ outputMolecule next leaf, ¬ X.IsThirtyThreeB) := by
  choose replacements replacementFacts using entries
  have replacementWhole : ∀ old tally, replacements old = some tally → tally.start = Finset.univ :=
    fun old => (replacementFacts old).1
  let next := actualLeafReplacementWord input word replacements
  refine ⟨replacements, replacementWhole,
    actual_leaf_replacement_word_card input word replacements, ?_⟩
  have finalRead := replacement_word_classified_nine constants input word replacements oldLegal
    oldClassified replacementWhole
    (fun old same => (replacementFacts old).2.1 same)
    (fun old tally same => ((replacementFacts old).2.2 tally same).1)
    (fun old tally same => ((replacementFacts old).2.2 tally same).2.1)
  have finalNoThirtyThreeB := replacement_word_no_thirtyThreeB input word replacements
    oldLegal replacementWhole oldNoThirtyThreeB
    (fun old tally same => ((replacementFacts old).2.2 tally same).2.2)
  intro leaf
  obtain ⟨legal, classified, paid, nine, originalCell, context⟩ := finalRead leaf
  exact ⟨legal, classified, paid, nine, originalCell, context, finalNoThirtyThreeB leaf⟩


/-- Assemble entries and their replacement table with the selected pre-split
kept abstract; no primitive witness finite enumeration occurs in this proof. -/
private theorem replacement_table_of_supplied_half_phase_payload
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants) (cEight : ℝ)
    (parameters : Proposition325Parameters) (source : InitialGainMolecule)
    (lowestSource : source.molecule.data.layers.bounds.ellLo = 1)
    (layerCap : source.molecule.data.layers.bounds.ellHi ≤ parameters.L)
    (clauseB : ∀ layer,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (sourceForests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (clusterCaps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (parameters.Gamma : ℤ))
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    {family : Family} (input : QualifiedSourceInput source family d parameters.epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = parameters.epsilon)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl
      (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).toList)
    (full : N.data.IsFull) (regular : N.data.incidence.IsRegular)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (cap : ∀ atom, R.index atom ≤ parameters.Gamma + 1)
    (closed : ∀ layer : AtomLayer N.data.layers.bounds,
      N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (A : Finset N.data.incidence.Atom) (s four : ℕ)
    (rhoNine : (source.definition71Rho : ℝ) ≤ 9 * (source.molecule.definition71Rho : ℝ))
    (bareUpper : (source.molecule.definition71Rho : ℝ) ≤ cEight * (s : ℝ))
    (fourPaid : (four : ℝ) ≤ 2 * K.cFive⁻¹ * (s : ℝ))
    (sigmaSmall : (trace.stepCount : ℝ) ≤ K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (fivePayment : 2560 * ((d : ℝ) - 1) ≤ upsilon d * K.cFive)
    (tenPayment : 1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen)
    (thirteenPayment : 5760 * cEight ≤ upsilon d * constants.cThirteen)
    (preSplit : OperationTree source.molecule.data.incidence
      (Definition73RealAssociatedVariables d source.molecule.data.incidence))
    (noCut : NoCut preSplit) (certified : SplitCertified preSplit) :
    let E := replacement_supplied_prefix_frame source d N trace preSplit noCut certified
    ∀ phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed),
    replacement_supplied_phase_payload input N trace originalD preSplit noCut certified A s four phases →
    let alpha := upsilon d ^ 2 /
      (8 * (upsilon d * ((parameters.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (parameters.L : ℝ))
    (d : ℝ) * ((2 * source.molecule.data.layers.rootLineNumber + 3 * trace.stepCount +
      2 * ((parameters.Gamma + 1) * layerSelectionTotalRecollisions
        source.molecule.data.layers source.molecule.wellFormed.bondOrientation) : ℕ) : ℝ) ≤
          alpha * (s : ℝ) / 2 →
    constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) ≤ alpha * (s : ℝ) / 2 →
    let word := leafPhaseWord input E phases
    ∃ replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally,
      (∀ old tally, replacements old = some tally → tally.start = Finset.univ) ∧
      let next := actualLeafReplacementWord input word replacements
      Fintype.card (Leaf next) = Fintype.card (Leaf word) ∧
      ∀ leaf : Leaf next,
        leaf.2.Legal (initialState (next.target leaf.1)) ∧ Classified input next leaf ∧
        GainPaidOnce (epsilon := parameters.epsilon) next leaf ∧
        NineFiftyOne constants.toConstants input next leaf ∧
        originalCell input next leaf = originalCell input word
          (actualLeafReplacementWordOldLeaf input word replacements leaf) ∧
        @Eq (GoodnessContext d (next.target leaf.1).incidence)
          (@goodnessContext source family d parameters.epsilon input next leaf)
          (@goodnessContext source family d parameters.epsilon input word
            (actualLeafReplacementWordOldLeaf input word replacements leaf)) ∧
        (∀ X ∈ outputMolecule next leaf, ¬ X.IsThirtyThreeB) := by
  intro E phases payload alpha debtPaid rewardPaid word
  dsimp only [replacement_supplied_phase_payload] at payload
  have oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)) :=
    fun old => (payload old).1
  have oldClassified : ∀ old : Leaf word, Classified input word old :=
    fun old => (payload old).2.1
  have oldNoThirtyThreeB : ∀ old : Leaf word,
      ∀ X ∈ outputMolecule word old, ¬ X.IsThirtyThreeB :=
    fun old => (payload old).2.2.1
  have replacementExists : ∀ old : Leaf word,
      ∃ replacement : Option (word.target old.1).incidence.proposition1217Tally,
        (∀ tally, replacement = some tally → tally.start = Finset.univ) ∧
        (replacement = none → NineFiftyOne constants.toConstants input word old) ∧
        (∀ tally, replacement = some tally →
          (∀ i X, (q1217TallyComponents tally)[i]? = some X →
            InitialGainGoodness.Component.IsGood (inheritedGain word old)
                (goodnessContext input word old) ((q1217TallyComponents tally).take i) X ∨
              InitialGainGoodness.Component.IsNormal (inheritedGain word old)
                (goodnessContext input word old) ((q1217TallyComponents tally).take i) X ∨
              GoodnessContext.IsBad X) ∧
          constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) ≤
            upsilon d / 2 *
              ((goodnessContext input word old).goodCount (q1217TallyComponents tally) : ℝ) -
            ((d : ℝ) - 1) *
              (GoodnessContext.badCount (q1217TallyComponents tally) : ℝ) ∧
          (∀ X ∈ q1217TallyComponents tally, ¬ X.IsThirtyThreeB)) := by
    intro leaf
    obtain ⟨nativeOutput, imageEq, emptyBudget, ownerFamily, alternative, badBudget⟩ :=
      (payload leaf).2.2.2
    exact replacement_entry_of_selected_half_phase d constants K cEight parameters source
      lowestSource layerCap clauseB sourceForests clusterCaps lifespans sourceNoTwo
      input originalD originalEpsilon N trace completed full regular noTwo R empty ordered
      cap closed positive A s four rhoNine bareUpper fourPaid sigmaSmall
      fivePayment tenPayment thirteenPayment preSplit noCut certified phases leaf nativeOutput
      imageEq emptyBudget ownerFamily alternative badBudget debtPaid rewardPaid
  exact replacement_table_from_entries constants input word oldLegal oldClassified oldNoThirtyThreeB replacementExists

theorem actual_half_none_full_profile_replacement_word_no_thirtyThreeB_of_source_clauses
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants) (cEight : ℝ)
    (six : 32 ≤ K.cSix) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (fiveThin : 2 * K.cFive⁻¹ ≤ 1)
    (parameters : Proposition325Parameters) (source : InitialGainMolecule)
    (lowestSource : source.molecule.data.layers.bounds.ellLo = 1)
    (layerCap : source.molecule.data.layers.bounds.ellHi ≤ parameters.L)
    (clauseB : ∀ layer,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (sourceForests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (clusterCaps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (parameters.Gamma : ℤ))
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      layer.val < source.molecule.data.layers.bounds.ellHi →
        source.gain.Definition320ClauseDAt source.molecule.wellFormed layer)
    (loopless : source.molecule.data.LinksLoopless)
    (degree : source.molecule.data.AtMostTwoLinksPerEnd)
    {family : Family} (input : QualifiedSourceInput source family d parameters.epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = parameters.epsilon)
    (rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (top : 2 * K.cSeven ^ parameters.L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ parameters.L ≤
      K.cSix⁻¹ ^ (parameters.Gamma + 2))
    (hierarchy : (3 * (parameters.Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ parameters.L * K.cSix ^ (parameters.Gamma + 1) *
      K.cFive ^ (parameters.L * (parameters.Gamma + 2)) ≤ cEight)
    (fivePayment : 2560 * ((d : ℝ) - 1) ≤ upsilon d * K.cFive)
    (tenPayment : 1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen)
    (thirteenPayment : 5760 * cEight ≤ upsilon d * constants.cThirteen)
    (gammaPayment : 4 * ((d : ℝ) + upsilon d / 2) * cEight *
      (2 * (parameters.Gamma : ℝ) + 5) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((parameters.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (parameters.L : ℝ))) * K.cTen)
    (rootPayment : 72 * ((d : ℝ) + upsilon d / 2) * cEight ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((parameters.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (parameters.L : ℝ))) * constants.cTwelve)
    (gainPayment : 18 * cEight ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((parameters.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (parameters.L : ℝ))) * constants.cThirteen) :
    0 < cEight ∧
    (source.definition71Rho : ℝ) ≤ 9 * (source.molecule.definition71Rho : ℝ) ∧
    ∃ (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data),
      trace.IsCompletedOriginalLayerRefinement rfl
        (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).toList ∧
      (∀ layer : AtomLayer source.molecule.data.layers.bounds,
        ∀ component : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.MoleculeComponent,
          (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentRecollisionNumber
            (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.bondOrientation component ≤
              (parameters.Gamma : ℤ)) ∧
      N.data.IsFull ∧ N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      N.definition71Rho = source.molecule.definition71Rho ∧
      (trace.stepCount : ℝ) ≤ K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ) ∧
    ∃ (R : N.data.layers.Refinement) (_empty : R.deleted = ∅),
    ∃ _ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first),
      (∀ atom, R.index atom ≤ parameters.Gamma + 1) ∧
      (∀ layer : AtomLayer N.data.layers.bounds,
        N.data.incidence.tr129ZeroThinLayerClosed R layer) ∧
      (∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
        N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
          layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer) ∧
    ∃ (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
      (lower : q1213OriginalHalfLower upper),
      0 < lower.rhoThird ∧
      (source.molecule.definition71Rho : ℝ) ≤ cEight * (lower.rhoThird : ℝ) ∧
    ∀ _absent : lower.zetaD = none,
      let baseWord := half_prefix_word source d N trace
      let E := primitivePortWord input originalD constants baseWord
      let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU
      let F := generalCutOutputData N.data N.wellFormed A true
      let kS := ⌊(lower.rhoThird : ℝ) / 160⌋₊ + 1
      let D := fun old : Leaf E => p1218_actual_output_splittingData (E.target old.1)
        (E.trace old.1).target_wellFormed A true
        (q1218_actual_prefix_splittingData (E.trace old.1)
          (q97ActualFreeSparseSourceData source.molecule.data originalD))
      let _initialR := fun old : Leaf E =>
        (q1217ActualOutputState (E.target old.1) (E.trace old.1).target_wellFormed A true d ∘
          (E.trace old.1).stateTransport) ''
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
              (input.support ∩ originalCell input E old))
      let _gain := q1217ActualOutputGain N.data N.wellFormed A
        (q1218ActualInitialGain trace source.gain) true
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧
        (T.fourCount : ℝ) ≤ 2 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
        (∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
          F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∃ fixedT : ∀ old : Leaf E, (E.target old.1).incidence.proposition1217Tally,
    ∃ phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed),
      (∀ old, (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases ≤
        (T.start.card * (30 * F.incidence.atomCount ^ 3 * F.incidence.portCount ^ 3) + 1) ^ kS ∧
        (CutStaged.normalize (phases old)).subCases ≤
          (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases *
            8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
        ∃ fixedSteps : List (UpState (E.target old.1).incidence ×
            Finset (E.target old.1).incidence.Atom),
        ∃ fixedFin : UpState (E.target old.1).incidence,
          (E.target old.1).incidence.ToyUpRun
            (⟨Aᶜ, ∅, ∅⟩ : UpState (E.target old.1).incidence) fixedSteps fixedFin ∧
          fixedFin.remaining = ∅ ∧ (fixedT old).start = Aᶜ ∧
          (fixedT old).steps = (E.target old.1).incidence.proposition1218UpCutSteps fixedSteps) ∧
      let word := leafPhaseWord input E phases
      ∃ replacements : ∀ old : Leaf word,
        Option (word.target old.1).incidence.proposition1217Tally,
        (∀ old tally, replacements old = some tally → tally.start = Finset.univ) ∧
        let next := actualLeafReplacementWord input word replacements
        Fintype.card (Leaf next) =
          ∑ old : Leaf E, (CutStaged.normalize (phases old)).subCases ∧
        ∀ leaf : Leaf next,
          leaf.2.Legal (initialState (next.target leaf.1)) ∧
          Classified input next leaf ∧ GainPaidOnce (epsilon := parameters.epsilon) next leaf ∧
          NineFiftyOne constants.toConstants input next leaf ∧
          originalCell input next leaf = originalCell input word
            (actualLeafReplacementWordOldLeaf input word replacements leaf) ∧
          @Eq (GoodnessContext d (next.target leaf.1).incidence)
            (@goodnessContext source family d parameters.epsilon input next leaf)
            (@goodnessContext source family d parameters.epsilon input word
              (actualLeafReplacementWordOldLeaf input word replacements leaf)) ∧
          (∀ X ∈ outputMolecule next leaf, ¬ X.IsThirtyThreeB) := by
  have produced := actual_half_full_profile_alternative_with_completion_inputs_and_no_thirtyThreeB_of_source_clauses
    d constants K cEight six seven ten rootConstants fiveThin parameters source lowestSource
    layerCap clauseB sourceForests clusterCaps lifespans sourceNoTwo lowerD loopless degree
    input originalD originalEpsilon rootSmall gainSmall recSmall top thin hierarchy scale
  obtain ⟨eightPositive, rhoNine, N, trace, completed, gamma, full, regular, noTwo, rho,
    sigmaSmall, R, empty, ordered, cap, closed, positive, upper, lower, lowerPositive,
    bareUpper, packet⟩ := produced
  refine ⟨eightPositive, rhoNine, N, trace, completed, gamma, full, regular, noTwo, rho,
    sigmaSmall, R, empty, ordered, cap, closed, positive, upper, lower, lowerPositive,
    bareUpper, ?_⟩
  intro absent baseWord E A F kS D initialR gain
  obtain ⟨T, whole, fourPaid, shapes, fixedT, phases, phaseBounds, leafCard, leaves⟩ := packet absent
  have payload : replacement_supplied_phase_payload input N trace originalD
      E.preSplit E.preSplit_noCut E.preSplit_certified A lower.rhoThird T.fourCount phases := by
    intro leaf
    obtain ⟨legal, classified, _paid, nativeOutput, _nativeCells, _nativeCuts, _history, _index,
      _valid, _nativeSame, _originalOutput, _cells, _restriction, _nativeRun, _cuts, imageEq,
      _positions, _goodRead, _fourRead, _fixedBudget, badBudget, _subset, _initialCharged,
      _filledBudget, _noneBudget, emptyBudget, ownerFamily, alternative, noThirtyThreeB⟩ := leaves leaf
    exact ⟨legal, classified, noThirtyThreeB, nativeOutput, imageEq, emptyBudget,
      ownerFamily, alternative, badBudget⟩
  have scalarPayment := selected_half_root_scalar_payment d constants K cEight source
    parameters.Gamma parameters.L lower.rhoThird trace.stepCount
    rhoNine bareUpper rootSmall sigmaSmall recSmall gammaPayment rootPayment gainPayment
  obtain ⟨replacements, replacementWhole, replacementCard, finalRead⟩ :=
    replacement_table_of_supplied_half_phase_payload d constants K cEight parameters source
      lowestSource layerCap clauseB sourceForests clusterCaps lifespans sourceNoTwo
      input originalD originalEpsilon N trace completed full regular noTwo R empty ordered
      cap closed positive A lower.rhoThird T.fourCount rhoNine bareUpper fourPaid sigmaSmall
      fivePayment tenPayment thirteenPayment E.preSplit E.preSplit_noCut E.preSplit_certified
      phases payload scalarPayment.1 scalarPayment.2
  exact ⟨T, whole, fourPaid, shapes, fixedT, phases, phaseBounds, replacements,
    replacementWhole, replacementCard.trans leafCard, finalRead⟩

/-- The original replacement entry projects this same chosen Word once. -/
theorem actual_half_none_full_profile_replacement_word_of_source_clauses
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants) (cEight : ℝ)
    (six : 32 ≤ K.cSix) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (fiveThin : 2 * K.cFive⁻¹ ≤ 1)
    (parameters : Proposition325Parameters) (source : InitialGainMolecule)
    (lowestSource : source.molecule.data.layers.bounds.ellLo = 1)
    (layerCap : source.molecule.data.layers.bounds.ellHi ≤ parameters.L)
    (clauseB : ∀ layer,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (sourceForests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (clusterCaps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (parameters.Gamma : ℤ))
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      layer.val < source.molecule.data.layers.bounds.ellHi →
        source.gain.Definition320ClauseDAt source.molecule.wellFormed layer)
    (loopless : source.molecule.data.LinksLoopless)
    (degree : source.molecule.data.AtMostTwoLinksPerEnd)
    {family : Family} (input : QualifiedSourceInput source family d parameters.epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = parameters.epsilon)
    (rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (top : 2 * K.cSeven ^ parameters.L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ parameters.L ≤
      K.cSix⁻¹ ^ (parameters.Gamma + 2))
    (hierarchy : (3 * (parameters.Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ parameters.L * K.cSix ^ (parameters.Gamma + 1) *
      K.cFive ^ (parameters.L * (parameters.Gamma + 2)) ≤ cEight)
    (fivePayment : 2560 * ((d : ℝ) - 1) ≤ upsilon d * K.cFive)
    (tenPayment : 1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen)
    (thirteenPayment : 5760 * cEight ≤ upsilon d * constants.cThirteen)
    (gammaPayment : 4 * ((d : ℝ) + upsilon d / 2) * cEight *
      (2 * (parameters.Gamma : ℝ) + 5) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((parameters.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (parameters.L : ℝ))) * K.cTen)
    (rootPayment : 72 * ((d : ℝ) + upsilon d / 2) * cEight ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((parameters.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (parameters.L : ℝ))) * constants.cTwelve)
    (gainPayment : 18 * cEight ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((parameters.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (parameters.L : ℝ))) * constants.cThirteen) :
    0 < cEight ∧
    (source.definition71Rho : ℝ) ≤ 9 * (source.molecule.definition71Rho : ℝ) ∧
    ∃ (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data),
      trace.IsCompletedOriginalLayerRefinement rfl
        (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).toList ∧
      (∀ layer : AtomLayer source.molecule.data.layers.bounds,
        ∀ component : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.MoleculeComponent,
          (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentRecollisionNumber
            (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.bondOrientation component ≤
              (parameters.Gamma : ℤ)) ∧
      N.data.IsFull ∧ N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      N.definition71Rho = source.molecule.definition71Rho ∧
      (trace.stepCount : ℝ) ≤ K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ) ∧
    ∃ (R : N.data.layers.Refinement) (_empty : R.deleted = ∅),
    ∃ _ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first),
      (∀ atom, R.index atom ≤ parameters.Gamma + 1) ∧
      (∀ layer : AtomLayer N.data.layers.bounds,
        N.data.incidence.tr129ZeroThinLayerClosed R layer) ∧
      (∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
        N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
          layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer) ∧
    ∃ (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
      (lower : q1213OriginalHalfLower upper),
      0 < lower.rhoThird ∧
      (source.molecule.definition71Rho : ℝ) ≤ cEight * (lower.rhoThird : ℝ) ∧
    ∀ _absent : lower.zetaD = none,
      let baseWord := half_prefix_word source d N trace
      let E := primitivePortWord input originalD constants baseWord
      let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU
      let F := generalCutOutputData N.data N.wellFormed A true
      let kS := ⌊(lower.rhoThird : ℝ) / 160⌋₊ + 1
      let D := fun old : Leaf E => p1218_actual_output_splittingData (E.target old.1)
        (E.trace old.1).target_wellFormed A true
        (q1218_actual_prefix_splittingData (E.trace old.1)
          (q97ActualFreeSparseSourceData source.molecule.data originalD))
      let _initialR := fun old : Leaf E =>
        (q1217ActualOutputState (E.target old.1) (E.trace old.1).target_wellFormed A true d ∘
          (E.trace old.1).stateTransport) ''
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
              (input.support ∩ originalCell input E old))
      let _gain := q1217ActualOutputGain N.data N.wellFormed A
        (q1218ActualInitialGain trace source.gain) true
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧
        (T.fourCount : ℝ) ≤ 2 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
        (∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
          F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∃ fixedT : ∀ old : Leaf E, (E.target old.1).incidence.proposition1217Tally,
    ∃ phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed),
      (∀ old, (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases ≤
        (T.start.card * (30 * F.incidence.atomCount ^ 3 * F.incidence.portCount ^ 3) + 1) ^ kS ∧
        (CutStaged.normalize (phases old)).subCases ≤
          (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases *
            8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
        ∃ fixedSteps : List (UpState (E.target old.1).incidence ×
            Finset (E.target old.1).incidence.Atom),
        ∃ fixedFin : UpState (E.target old.1).incidence,
          (E.target old.1).incidence.ToyUpRun
            (⟨Aᶜ, ∅, ∅⟩ : UpState (E.target old.1).incidence) fixedSteps fixedFin ∧
          fixedFin.remaining = ∅ ∧ (fixedT old).start = Aᶜ ∧
          (fixedT old).steps = (E.target old.1).incidence.proposition1218UpCutSteps fixedSteps) ∧
      let word := leafPhaseWord input E phases
      ∃ replacements : ∀ old : Leaf word,
        Option (word.target old.1).incidence.proposition1217Tally,
        (∀ old tally, replacements old = some tally → tally.start = Finset.univ) ∧
        let next := actualLeafReplacementWord input word replacements
        Fintype.card (Leaf next) =
          ∑ old : Leaf E, (CutStaged.normalize (phases old)).subCases ∧
        ∀ leaf : Leaf next,
          leaf.2.Legal (initialState (next.target leaf.1)) ∧
          Classified input next leaf ∧ GainPaidOnce (epsilon := parameters.epsilon) next leaf ∧
          NineFiftyOne constants.toConstants input next leaf ∧
          originalCell input next leaf = originalCell input word
            (actualLeafReplacementWordOldLeaf input word replacements leaf) ∧
          @Eq (GoodnessContext d (next.target leaf.1).incidence)
            (@goodnessContext source family d parameters.epsilon input next leaf)
            (@goodnessContext source family d parameters.epsilon input word
              (actualLeafReplacementWordOldLeaf input word replacements leaf)) := by
  have produced := actual_half_none_full_profile_replacement_word_no_thirtyThreeB_of_source_clauses
    d constants K cEight six seven ten rootConstants fiveThin parameters source lowestSource
    layerCap clauseB sourceForests clusterCaps lifespans sourceNoTwo lowerD loopless degree
    input originalD originalEpsilon rootSmall gainSmall recSmall top thin hierarchy scale
    fivePayment tenPayment thirteenPayment gammaPayment rootPayment gainPayment
  obtain ⟨eightPositive, rhoNine, N, trace, completed, gamma, full, regular, noTwo, rho,
    sigmaSmall, R, empty, ordered, cap, closed, positive, upper, lower, lowerPositive,
    bareUpper, packet⟩ := produced
  refine ⟨eightPositive, rhoNine, N, trace, completed, gamma, full, regular, noTwo, rho,
    sigmaSmall, R, empty, ordered, cap, closed, positive, upper, lower, lowerPositive,
    bareUpper, ?_⟩
  intro absent baseWord E A F kS D initialR gain
  obtain ⟨T, whole, fourPaid, shapes, fixedT, phases, phaseBounds, replacements,
    replacementWhole, leafCard, leaves⟩ := packet absent
  refine ⟨T, whole, fourPaid, shapes, fixedT, phases, phaseBounds, replacements,
    replacementWhole, leafCard, ?_⟩
  intro leaf
  obtain ⟨legal, classified, paid, nine, originalCell, context, _noThirtyThreeB⟩ := leaves leaf
  exact ⟨legal, classified, paid, nine, originalCell, context⟩


/-- The existing NONE Terminal/profile execution packet on a supplied actual half.
This type does not run a source selector or a refinement. -/
def q97ActualSelectedNonePhasePacket
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants)
    (parameters : Proposition325Parameters) (source : InitialGainMolecule)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (R : N.data.layers.Refinement)
    (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
    (lower : q1213OriginalHalfLower upper)
    {family : Family} (input : QualifiedSourceInput source family d parameters.epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d) : Prop :=
    ∀ _absent : lower.zetaD = none,
      let baseWord := half_prefix_word source d N trace
      let E := primitivePortWord input originalD constants baseWord
      let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU
      let F := generalCutOutputData N.data N.wellFormed A true
      let kS := ⌊(lower.rhoThird : ℝ) / 160⌋₊ + 1
      let D := fun old : Leaf E => p1218_actual_output_splittingData (E.target old.1)
        (E.trace old.1).target_wellFormed A true
        (q1218_actual_prefix_splittingData (E.trace old.1)
          (q97ActualFreeSparseSourceData source.molecule.data originalD))
      let initialR := fun old : Leaf E =>
        (q1217ActualOutputState (E.target old.1) (E.trace old.1).target_wellFormed A true d ∘
          (E.trace old.1).stateTransport) ''
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
              (input.support ∩ originalCell input E old))
      let gain := q1217ActualOutputGain N.data N.wellFormed A
        (q1218ActualInitialGain trace source.gain) true
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧
        (T.fourCount : ℝ) ≤ 2 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
        (∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
          F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∃ fixedT : ∀ old : Leaf E, (E.target old.1).incidence.proposition1217Tally,
    ∃ phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed),
      (∀ old, (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases ≤
        (T.start.card * (30 * F.incidence.atomCount ^ 3 * F.incidence.portCount ^ 3) + 1) ^ kS ∧
        (CutStaged.normalize (phases old)).subCases ≤
          (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases *
            8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
        ∃ fixedSteps : List (UpState (E.target old.1).incidence ×
            Finset (E.target old.1).incidence.Atom),
        ∃ fixedFin : UpState (E.target old.1).incidence,
          (E.target old.1).incidence.ToyUpRun
            (⟨Aᶜ, ∅, ∅⟩ : UpState (E.target old.1).incidence) fixedSteps fixedFin ∧
          fixedFin.remaining = ∅ ∧ (fixedT old).start = Aᶜ ∧
          (fixedT old).steps = (E.target old.1).incidence.proposition1218UpCutSteps fixedSteps) ∧
      let word := leafPhaseWord input E phases
      Fintype.card (Leaf word) = ∑ old : Leaf E, (CutStaged.normalize (phases old)).subCases ∧
      ∀ leaf : Leaf word,
        let old := leafPhaseWordBranchEquiv input E phases leaf.1
        let N := E.target old.1
        let wf := (E.trace old.1).target_wellFormed
        let ctx : GoodnessContext d F.incidence :=
          ⟨parameters.epsilon, initialR old, F.links, F.layers⟩
        let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
          (CutComponent.remainderOf F.incidence sa.1).piece sa.2
        let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
          (CutComponent.remainderOf N.incidence
            (Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N wf A true)))).piece
              (sa.2.map (outputAtomEmbedding N wf A true))
        leaf.2.Legal (initialState (word.target leaf.1)) ∧
        Classified input word leaf ∧ GainPaidOnce (epsilon := parameters.epsilon) word leaf ∧
        ∃ nativeOutput : OperationTree.State F.incidence (Definition94Variables d F.incidence),
        ∃ nativeCells : Set (Definition94Variables d F.incidence),
        ∃ nativeCuts : List (ℕ × Finset F.incidence.Atom),
        ∃ history : List (Finset F.incidence.Atom × Finset F.incidence.Atom),
        ∃ index : Fin (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases,
          (∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
          nativeOutput.molecule = history.map nativePiece ∧
          @Eq N.incidence.CutMolecule (outputMolecule word leaf)
            (history.map parentPiece ++ q1217TallyComponents (fixedT old)) ∧
          Branch.cells leaf.2 = (q1217ActualOutputState N wf A true d ∘
            definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
              ((E.trace old.1).target_isFull input.full)) ⁻¹' nativeCells ∧
          nativeOutput.restriction = initialR old ∩ nativeCells ∧
          nativeOutput.molecule = nativeCuts.foldl
            (fun mol cut => CutMolecule.cutAt mol cut.1 cut.2)
            (CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ)) ∧
          @Eq (List (ℕ × Finset N.incidence.Atom))
            (q97ActualHalfPhaseBranchCutList input E phases leaf)
            (((@ite (List (ℕ × Finset N.incidence.Atom))
              ((Finset.univ : Finset N.incidence.Atom) ≠ ∅)
              (Classical.propDecidable ((Finset.univ : Finset N.incidence.Atom) ≠ ∅))
              [(0, A)] []) ++ nativeCuts.map
                (fun cut : ℕ × Finset F.incidence.Atom =>
                  (cut.1, cut.2.map (outputAtomEmbedding N wf A true)))) ++
            Branch.cutList (OperationTree.branchOfCuts N.incidence
              (Definition73RealAssociatedVariables d N.incidence)
              ((fixedT old).steps.map Prod.snd) (history.map parentPiece).length)) ∧
          q1217ActualOutputState N wf A true d ''
            (q97ActualHalfPhaseLeafRestriction input E phases leaf) = nativeOutput.restriction ∧
          (∀ i X, terminalComponentAt F.incidence nativeOutput.molecule i = some X →
            InitialGainGoodness.Component.IsGood gain
              ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
              (nativeOutput.molecule.take i) X →
            ∃ originalX, (outputMolecule word leaf)[i]? = some originalX ∧
              InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
                (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalX) ∧
          (q1217ActualRefinementGoodPositions gain ctx nativeOutput).card ≤
            goodComponentCount input word leaf ∧
          GoodnessContext.fourCount (outputMolecule word leaf) =
            T.fourCount + (fixedT old).fourCount ∧
          (fixedT old).fourCount + GoodnessContext.emptyEndCount N.incidence ≤
            rootCard source + (E.trace old.1).stepCount ∧
          badCount word leaf ≤ T.fourCount + rootCard source + (E.trace old.1).stepCount ∧
          nativeOutput.restriction ⊆ initialR old ∩
            {state | (q1217ActualSparseWitnessSplitting (D old) T (kS)).Part index state} ∧
          (q1217ActualRefinementChargedPositions gain ctx
            ⟨q1217TallyComponents T, initialR old ∩
              {state | (q1217ActualSparseWitnessSplitting (D old) T (kS)).Part index state}⟩).card ≤
            goodComponentCount input word leaf +
              (q1217FinalBadIndices F gain
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
                nativeOutput.molecule).card ∧
          (nativeOutput.restriction.Nonempty →
            q1217SparseWitnessCount ((Fintype.equivFin (q1217ActualSparseWitnessCode T (kS))).symm index) = kS →
            (lower.rhoThird : ℝ) / 160 < goodComponentCount input word leaf) ∧
          (primitivePortWordCode input originalD constants baseWord old =
            Fin.last (Fintype.card (q97PrimitivePortWitness source.molecule.data
                  (q97PrimitivePortWitnessRhoThreshold source constants))) →
            nativeOutput.restriction.Nonempty →
              ((q1217FinalBadIndices F gain
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
                nativeOutput.molecule).card : ℝ) ≤
                  constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)) ∧
          (nativeOutput.restriction = ∅ →
            (q1217FinalBadIndices F gain
              ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
              nativeOutput.molecule).card = 0) ∧
          q97ActualProfileOwnerFamily N wf A
            (q1218_actual_prefix_splittingData (E.trace old.1)
              (q97ActualFreeSparseSourceData source.molecule.data originalD))
            parameters.epsilon gain nativeOutput ∧
          ((lower.rhoThird : ℝ) / 160 ≤ (goodComponentCount input word leaf : ℝ) ∨
            (lower.rhoThird : ℝ) / 160 <
              ((q1217FinalBadIndices F gain
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d F.incidence)
                nativeOutput.molecule).card : ℝ)) ∧
          (∀ X ∈ outputMolecule word leaf, ¬ X.IsThirtyThreeB)

/-- Consume the retained raw NONE tail of the SAME selected half once.
The existing Terminal is the only profile/refiner execution in this body. -/
theorem actual_selected_half_none_phase_packet_of_source_clauses
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants) (cEight : ℝ)
    (six : 32 ≤ K.cSix) (fiveThin : 2 * K.cFive⁻¹ ≤ 1)
    (parameters : Proposition325Parameters) (source : InitialGainMolecule)
    (lowestSource : source.molecule.data.layers.bounds.ellLo = 1)
    (clauseB : ∀ layer,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (sourceForests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    {family : Family} (input : QualifiedSourceInput source family d parameters.epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = parameters.epsilon)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
    (lower : q1213OriginalHalfLower upper)
    (rawNone : q97ActualSelectedHalfNoneSource parameters source K cEight lowestSource
      N trace R empty ordered upper lower) :
    q97ActualSelectedNonePhasePacket d constants K parameters source N trace R upper lower
      input originalD := by
  intro absent baseWord E A F kS D initialR gain
  obtain ⟨T, whole, _four, fourPaid, shapes, _near, _charges, density⟩ := rawNone absent
  have threshold : (lower.rhoThird : ℝ) / 160 < (kS : ℝ) := by
    simpa only [kS, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one ((lower.rhoThird : ℝ) / 160))
  have terminal := actual_half_terminal_word_with_profile_owner_family_and_no_thirtyThreeB_of_source_clauses
    sourceForests sourceNoTwo clauseB lifespans input originalD originalEpsilon constants
    baseWord (fun _ => kS) (fun _ => (lower.rhoThird : ℝ) / 160) (fun _ => threshold)
    (fun _ => R) (fun _ => empty)
    (fun _ _ _ edge => ordered _ _ edge) (fun _ => upper.zetaU)
    (fun _ => T) (fun _ => whole) (fun _ _ member => shapes _ member)
  dsimp only at terminal
  obtain ⟨fixedT, phases, phaseBounds, leafCard, leaves⟩ := terminal
  refine ⟨T, whole, fourPaid, shapes, fixedT, phases, phaseBounds, leafCard, ?_⟩
  intro leaf old target wf ctx nativeMap parentMap
  obtain ⟨legal, classified, paid, nativeOutput, nativeCells, nativeCuts, history, index,
    valid, nativeSame, originalOutput, cells, restriction, nativeRun, cuts, imageEq,
    positions, goodRead, fourRead, fixedBudget, badBudget, subset, initialCharged,
    filledBudget, noneBudget, emptyBudget, ownerFamily, noThirtyThreeB⟩ := leaves leaf
  have alternative := same_terminal_good_or_large_bad input E old originalD originalEpsilon A
    lower.rhoThird kS threshold T shapes (leafPhaseWord input E phases) leaf nativeOutput index
    (fun datum => (density fiveThin six d datum).1) subset initialCharged filledBudget emptyBudget
  exact ⟨legal, classified, paid, nativeOutput, nativeCells, nativeCuts, history, index,
    valid, nativeSame, originalOutput, cells, restriction, nativeRun, cuts, imageEq,
    positions, goodRead, fourRead, fixedBudget, badBudget, subset, initialCharged,
    filledBudget, noneBudget, emptyBudget, ownerFamily, alternative, noThirtyThreeB⟩




/-- The original replacement packet, now indexed by the supplied actual half. -/
def q97ActualSelectedNoneReplacementPacket
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants)
    (parameters : Proposition325Parameters) (source : InitialGainMolecule)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (R : N.data.layers.Refinement)
    (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
    (lower : q1213OriginalHalfLower upper)
    {family : Family} (input : QualifiedSourceInput source family d parameters.epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d) : Prop :=
    ∀ _absent : lower.zetaD = none,
      let baseWord := half_prefix_word source d N trace
      let E := primitivePortWord input originalD constants baseWord
      let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU
      let F := generalCutOutputData N.data N.wellFormed A true
      let kS := ⌊(lower.rhoThird : ℝ) / 160⌋₊ + 1
      let D := fun old : Leaf E => p1218_actual_output_splittingData (E.target old.1)
        (E.trace old.1).target_wellFormed A true
        (q1218_actual_prefix_splittingData (E.trace old.1)
          (q97ActualFreeSparseSourceData source.molecule.data originalD))
      let _initialR := fun old : Leaf E =>
        (q1217ActualOutputState (E.target old.1) (E.trace old.1).target_wellFormed A true d ∘
          (E.trace old.1).stateTransport) ''
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
              (input.support ∩ originalCell input E old))
      let _gain := q1217ActualOutputGain N.data N.wellFormed A
        (q1218ActualInitialGain trace source.gain) true
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧
        (T.fourCount : ℝ) ≤ 2 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
        (∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
          F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∃ fixedT : ∀ old : Leaf E, (E.target old.1).incidence.proposition1217Tally,
    ∃ phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed),
      (∀ old, (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases ≤
        (T.start.card * (30 * F.incidence.atomCount ^ 3 * F.incidence.portCount ^ 3) + 1) ^ kS ∧
        (CutStaged.normalize (phases old)).subCases ≤
          (q1217ActualSparseWitnessSplitting (D old) T (kS)).numCases *
            8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
        ∃ fixedSteps : List (UpState (E.target old.1).incidence ×
            Finset (E.target old.1).incidence.Atom),
        ∃ fixedFin : UpState (E.target old.1).incidence,
          (E.target old.1).incidence.ToyUpRun
            (⟨Aᶜ, ∅, ∅⟩ : UpState (E.target old.1).incidence) fixedSteps fixedFin ∧
          fixedFin.remaining = ∅ ∧ (fixedT old).start = Aᶜ ∧
          (fixedT old).steps = (E.target old.1).incidence.proposition1218UpCutSteps fixedSteps) ∧
      let word := leafPhaseWord input E phases
      ∃ replacements : ∀ old : Leaf word,
        Option (word.target old.1).incidence.proposition1217Tally,
        (∀ old tally, replacements old = some tally → tally.start = Finset.univ) ∧
        let next := actualLeafReplacementWord input word replacements
        Fintype.card (Leaf next) =
          ∑ old : Leaf E, (CutStaged.normalize (phases old)).subCases ∧
        ∀ leaf : Leaf next,
          leaf.2.Legal (initialState (next.target leaf.1)) ∧
          Classified input next leaf ∧ GainPaidOnce (epsilon := parameters.epsilon) next leaf ∧
          NineFiftyOne constants.toConstants input next leaf ∧
          originalCell input next leaf = originalCell input word
            (actualLeafReplacementWordOldLeaf input word replacements leaf) ∧
          @Eq (GoodnessContext d (next.target leaf.1).incidence)
            (@goodnessContext source family d parameters.epsilon input next leaf)
            (@goodnessContext source family d parameters.epsilon input word
              (actualLeafReplacementWordOldLeaf input word replacements leaf)) ∧
          (∀ X ∈ outputMolecule next leaf, ¬ X.IsThirtyThreeB)

theorem actual_selected_half_none_replacement_packet_of_source_clauses
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants) (cEight : ℝ)
    (parameters : Proposition325Parameters) (source : InitialGainMolecule)
    (lowestSource : source.molecule.data.layers.bounds.ellLo = 1)
    (layerCap : source.molecule.data.layers.bounds.ellHi ≤ parameters.L)
    (clauseB : ∀ layer,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (sourceForests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (clusterCaps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (parameters.Gamma : ℤ))
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    {family : Family} (input : QualifiedSourceInput source family d parameters.epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = parameters.epsilon)
    (rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (fivePayment : 2560 * ((d : ℝ) - 1) ≤ upsilon d * K.cFive)
    (tenPayment : 1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen)
    (thirteenPayment : 5760 * cEight ≤ upsilon d * constants.cThirteen)
    (gammaPayment : 4 * ((d : ℝ) + upsilon d / 2) * cEight *
      (2 * (parameters.Gamma : ℝ) + 5) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((parameters.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (parameters.L : ℝ))) * K.cTen)
    (rootPayment : 72 * ((d : ℝ) + upsilon d / 2) * cEight ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((parameters.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (parameters.L : ℝ))) * constants.cTwelve)
    (gainPayment : 18 * cEight ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((parameters.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (parameters.L : ℝ))) * constants.cThirteen)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl
      (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).toList)
    (full : N.data.IsFull) (regular : N.data.incidence.IsRegular)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (cap : ∀ atom, R.index atom ≤ parameters.Gamma + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
    (lower : q1213OriginalHalfLower upper)
    (rhoNine : (source.definition71Rho : ℝ) ≤ 9 * (source.molecule.definition71Rho : ℝ))
    (bareUpper : (source.molecule.definition71Rho : ℝ) ≤ cEight * (lower.rhoThird : ℝ))
    (sigmaSmall : (trace.stepCount : ℝ) ≤
      K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (packet : q97ActualSelectedNonePhasePacket d constants K parameters source
      N trace R upper lower input originalD) :
    q97ActualSelectedNoneReplacementPacket d constants K parameters source
      N trace R upper lower input originalD := by
  intro absent baseWord E A F kS D initialR gain
  obtain ⟨T, whole, fourPaid, shapes, fixedT, phases, phaseBounds, leafCard, leaves⟩ := packet absent
  have payload : replacement_supplied_phase_payload input N trace originalD
      E.preSplit E.preSplit_noCut E.preSplit_certified A lower.rhoThird T.fourCount phases := by
    intro leaf
    obtain ⟨legal, classified, _paid, nativeOutput, _nativeCells, _nativeCuts, _history, _index,
      _valid, _nativeSame, _originalOutput, _cells, _restriction, _nativeRun, _cuts, imageEq,
      _positions, _goodRead, _fourRead, _fixedBudget, badBudget, _subset, _initialCharged,
      _filledBudget, _noneBudget, emptyBudget, ownerFamily, alternative, noThirtyThreeB⟩ := leaves leaf
    exact ⟨legal, classified, noThirtyThreeB, nativeOutput, imageEq, emptyBudget,
      ownerFamily, alternative, badBudget⟩
  have scalarPayment := selected_half_root_scalar_payment d constants K cEight source
    parameters.Gamma parameters.L lower.rhoThird trace.stepCount
    rhoNine bareUpper rootSmall sigmaSmall recSmall gammaPayment rootPayment gainPayment
  obtain ⟨replacements, replacementWhole, replacementCard, finalRead⟩ :=
    replacement_table_of_supplied_half_phase_payload d constants K cEight parameters source
      lowestSource layerCap clauseB sourceForests clusterCaps lifespans sourceNoTwo
      input originalD originalEpsilon N trace completed full regular noTwo R empty ordered
      cap closed positive A lower.rhoThird T.fourCount rhoNine bareUpper fourPaid sigmaSmall
      fivePayment tenPayment thirteenPayment E.preSplit E.preSplit_noCut E.preSplit_certified
      phases payload scalarPayment.1 scalarPayment.2
  exact ⟨T, whole, fourPaid, shapes, fixedT, phases, phaseBounds, replacements,
    replacementWhole, replacementCard.trans leafCard, finalRead⟩



/-- The NONE consumer of the retained ALL packet. All source geometry and the
raw tally/count certificate are read from this SAME packet; no source selector runs. -/
theorem actual_selected_all_layer_half_none_replacement_of_source_clauses
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants) (cEight : ℝ)
    (six : 32 ≤ K.cSix) (fiveThin : 2 * K.cFive⁻¹ ≤ 1) (eightPositive : 0 < cEight)
    (parameters : Proposition325Parameters) (source : InitialGainMolecule)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (clauses : Boltzmann.HardSphere.Proposition97ErrorFinale.SmallRootClauses
      (parameters.fParameters ell) source)
    {family : Family} (input : QualifiedSourceInput source family d parameters.epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = parameters.epsilon)
    (rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (fivePayment : 2560 * ((d : ℝ) - 1) ≤ upsilon d * K.cFive)
    (tenPayment : 1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen)
    (thirteenPayment : 5760 * cEight ≤ upsilon d * constants.cThirteen)
    (gammaPayment : 4 * ((d : ℝ) + upsilon d / 2) * cEight *
      (2 * (parameters.Gamma : ℝ) + 5) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((parameters.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (parameters.L : ℝ))) * K.cTen)
    (rootPayment : 72 * ((d : ℝ) + upsilon d / 2) * cEight ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((parameters.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (parameters.L : ℝ))) * constants.cTwelve)
    (gainPayment : 18 * cEight ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((parameters.Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (parameters.L : ℝ))) * constants.cThirteen)
    (packet : q97ActualSelectedAllLayerHalfPacket parameters source K cEight) :
    q97ActualSelectedNoneReplacementPacket d constants K parameters source packet.N packet.trace
      packet.R packet.upper packet.lower input originalD := by
  have layerCap : source.molecule.data.layers.bounds.ellHi ≤ parameters.L := by
    rw [clauses.highest]
    exact (parameters.fParameters ell).ell_le_L
  have clusterCaps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (parameters.Gamma : ℤ) := fun layer cluster => ((clauses.carrier layer).2.2 cluster).2
  have realSteps : (packet.trace.stepCount : ℝ) ≤
      (layerSelectionTotalRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation : ℝ) := by
    exact_mod_cast selected_steps_le_original_total source.molecule Finset.univ
      packet.trace.stepCount packet.budget
  have sigmaSmall := realSteps.trans recSmall
  have bareUpper : (source.molecule.definition71Rho : ℝ) ≤ cEight * (packet.lower.rhoThird : ℝ) := by
    have scaled := mul_le_mul_of_nonneg_left packet.density eightPositive.le
    simpa only [← mul_assoc, mul_inv_cancel₀ eightPositive.ne', one_mul] using scaled
  have rhoNine : (source.definition71Rho : ℝ) ≤ 9 * (source.molecule.definition71Rho : ℝ) := by
    exact_mod_cast packet.correctedBound.le
  have phases := actual_selected_half_none_phase_packet_of_source_clauses d constants K cEight
    six fiveThin parameters source packet.lowestSource clauses.clauseB clauses.forests clauses.lifespans
    clauses.noTwo input originalD originalEpsilon packet.N packet.trace packet.R packet.empty
    packet.ordered packet.upper packet.lower packet.noneSource
  exact actual_selected_half_none_replacement_packet_of_source_clauses d constants K cEight
    parameters source packet.lowestSource layerCap clauses.clauseB clauses.forests clusterCaps
    clauses.lifespans clauses.noTwo input originalD originalEpsilon rootSmall recSmall
    fivePayment tenPayment thirteenPayment gammaPayment rootPayment gainPayment
    packet.N packet.trace packet.completed packet.full packet.regular packet.noTwo packet.R
    packet.empty packet.ordered packet.cap packet.closed packet.positive packet.upper packet.lower
    rhoNine bareUpper sigmaSmall phases

end
end Boltzmann.HardSphere.Proposition97Qualified
