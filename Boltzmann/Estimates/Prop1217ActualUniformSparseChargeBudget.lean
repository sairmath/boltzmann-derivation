module

public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamily
public import Boltzmann.Estimates.Prop1217ActualSparseInitialChargeCount
public import Boltzmann.Estimates.Prop1217ActualFreeUnarySingleGainBudget

/-!
# Sparse initial charges on the SAME certified uniform output

Read the real sparse witness cell before the existing certified wide
refinement, then use its SAME final branch after the fixed-port profile
restriction. The initial raw good-or-33A union is bounded by corrected
good and the freshly computed final bad count. Corrected good positions
are paid by the old context and the SAME selected gain ends.

The original retained unaries use the other half of that one actual
free-output gain factor. No separate refinement tree, identification of
old and new bad counts, or successful count budget is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The existing certified uniform refinement produces its actual dense
family and, on every SAME branch, the sparse union and one-gain budgets.
The alternative large branch is the initial old-context k-good count. -/
theorem q1217_actual_uniform_sparse_charge_budget
    (source : MoleculeData) (wf : source.WellFormed)
    (regular : source.incidence.IsRegular) (full : source.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset source.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen source.incidence.Parent a c →
      Relation.TransGen source.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (L : ℕ) (lowest : source.layers.bounds.ellLo = 1)
    (highest : source.layers.bounds.ellHi ≤ L) :
    let F := generalCutOutputData source wf A true
    let nativeD := p1218_actual_output_splittingData source wf A true D
    ∀ (R : Set (Definition94Variables d F.incidence)) (_measurable : MeasurableSet R)
      (gain : InitialGainSet F)
      (_phase : ∀ z ∈ R, ∀ e f, F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
      (_monotone : TimeMonotone F.incidence R)
      (T : F.incidence.proposition1217Tally) (_whole : T.start = Finset.univ),
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, R, F.links, F.layers⟩
    ∀ (_links : ∀ p q : F.incidence.Port,
        nativeD.initialLink (F.incidence.portEdge p) (F.incidence.portEdge q) →
          LinksEdges ctx.links (F.incidence.portEdge p) (F.incidence.portEdge q))
      (_layers : ∀ n : F.incidence.Atom, nativeD.layer n = (ctx.layers.atomLayer n).val)
      (_shapes : ∀ sa ∈ T.steps,
        F.incidence.PieceIsTwo sa.1 sa.2 ∨ F.incidence.PieceIsThree sa.1 sa.2 ∨
        F.incidence.PieceIsFour sa.1 sa.2 ∨ F.incidence.PieceIsThirtyThreeA sa.1 sa.2)
      (k : ℕ) (index : Fin (q1217ActualSparseWitnessSplitting nativeD T k).numCases)
      (point : Definition73AllEdgeRealAssociatedVariables d F.incidence)
      (_pointMember : point ∈ R)
      (_sparseCell : ∀ z ∈ R,
        (q1217ActualSparseWitnessSplitting nativeD T k).Part index z),
    ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
      tree.subCases ≤ 8 ^ Fintype.card F.incidence.Atom ∧
      OperationTree.P818.SplitCertified tree ∧
      ∀ branch : tree.Branch,
        branch.Legal ⟨q1217TallyComponents T, R⟩ ∧
        (branch.run ⟨q1217TallyComponents T, R⟩).molecule.Sound ∧
        (branch.run ⟨q1217TallyComponents T, R⟩).restriction ⊆ R ∧
        MeasurableSet (branch.run ⟨q1217TallyComponents T, R⟩).restriction ∧
        (∀ (Y : F.incidence.CutComponent),
          Y ∈ (branch.run ⟨q1217TallyComponents T, R⟩).molecule → Y.IsElementary) ∧
        GoodnessContext.fourCount (branch.run ⟨q1217TallyComponents T, R⟩).molecule = T.fourCount ∧
        (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, R⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx
            (branch.run ⟨q1217TallyComponents T, R⟩)).card ∧
        (let output := branch.run ⟨q1217TallyComponents T, R⟩
         let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
         let bad := q1217FinalBadIndices F gain outputCtx output.molecule
         let originalCell := (q1217ActualOutputState source wf A true d) ⁻¹' output.restriction
         let rawCharge := T.steps.countP (fun sa => decide
           (F.incidence.IsGoodPiece sa.1 sa.2
             (q1217_actual_tally_splittingData (q1217PhysicalStateData nativeD point) T) ∨
               F.incidence.PieceIsThirtyThreeA sa.1 sa.2))
         (q1217ActualRefinementGoodPositions gain ctx output).card ≤
           outputCtx.goodCount output.molecule + gain.ends.card ∧
         (k ≤ ctx.goodCount (q1217TallyComponents T) ∨
           rawCharge ≤ (q1217ActualRefinementGoodPositions gain ctx output).card + bad.card) ∧
         (k ≤ ctx.goodCount (q1217TallyComponents T) ∨
           rawCharge ≤ outputCtx.goodCount output.molecule + gain.ends.card + bad.card) ∧
         (∃ layer : AtomLayer source.layers.bounds,
          ∃ family : Finset (source.incidence.Atom × source.incidence.Atom),
            bad.card ≤ L * family.card ∧
            (∀ (pr : source.incidence.Atom × source.incidence.Atom), pr ∈ family →
              pr.1 ∈ A ∧ pr.2 ∈ A ∧
              source.layers.atomLayer pr.1 = layer ∧ source.layers.atomLayer pr.2 = layer ∧
              source.incidence.PrimitivePair source.layers pr.1 pr.2 ∧
              source.incidence.ActualUniformStrongPairPorts D originalCell pr.1 pr.2 ∧
              ∀ z ∈ originalCell, source.incidence.definition124IsStronglyDegenerate source.layers
                (q1217PhysicalStateData D z) pr.1 pr.2) ∧
            (∀ (pr : source.incidence.Atom × source.incidence.Atom), pr ∈ family →
              ∀ (pr' : source.incidence.Atom × source.incidence.Atom), pr' ∈ family → pr ≠ pr' →
              Disjoint (pairAtoms pr) (pairAtoms pr'))) ∧
         ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ (j : ℕ) (Y : F.incidence.CutComponent),
           (q1217TallyComponents T)[j]? = some Y →
           InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
             ∃ Z, output.molecule[index j]? = some Z ∧
               InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (index j)) Z) := by
  intro F nativeD R measurable gain phase monotone T whole ctx links layers shapes
    k index point pointMember sparseCell
  let wfF := generalCutOutputData_wellFormed source wf A true
  have regularF := generalCutOutputData_isRegular source wf A regular true
  have sparse := q1217_actual_sparse_initial_charge_dichotomy wfF.linePathWellFormed
    wfF.parentAcyclic regularF gain nativeD T ctx rfl links layers shapes
      k index point pointMember sparseCell
  obtain ⟨tree, cost, certified, outputs⟩ :=
    q1217_actual_free_uniform_dense_owned_pair_family source wf regular full noTwo forest
      A convex D L lowest highest R measurable gain phase monotone T whole
  refine ⟨tree, cost, certified, ?_⟩
  intro branch
  obtain ⟨legal, sound, subset, outputMeasurable, elementary, four, charge, physical⟩ := outputs branch
  let output := branch.run ⟨q1217TallyComponents T, R⟩
  let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
  let bad := q1217FinalBadIndices F gain outputCtx output.molecule
  let rawCharge := T.steps.countP (fun sa => decide
    (F.incidence.IsGoodPiece sa.1 sa.2
      (q1217_actual_tally_splittingData (q1217PhysicalStateData nativeD point) T) ∨
        F.incidence.PieceIsThirtyThreeA sa.1 sa.2))
  have corrected : (q1217ActualRefinementGoodPositions gain ctx output).card ≤
      outputCtx.goodCount output.molecule + gain.ends.card :=
    q1217_corrected_good_count_le_single_gain wfF gain ctx output sound
  have decomposition : (q1217ActualRefinementChargedPositions gain ctx output).card ≤
      (q1217ActualRefinementGoodPositions gain ctx output).card + bad.card :=
    q1217_actual_refinement_charge_count_bound gain ctx output
  have budget : k ≤ ctx.goodCount (q1217TallyComponents T) ∨
      rawCharge ≤ (q1217ActualRefinementGoodPositions gain ctx output).card + bad.card := by
    rcases sparse with many | captured
    · exact Or.inl many
    · exact Or.inr (captured.trans (charge.trans decomposition))
  have oldBudget : k ≤ ctx.goodCount (q1217TallyComponents T) ∨
      rawCharge ≤ outputCtx.goodCount output.molecule + gain.ends.card + bad.card := by
    rcases budget with many | captured
    · exact Or.inl many
    · exact Or.inr (captured.trans (Nat.add_le_add_right corrected bad.card))
  exact ⟨legal, sound, subset, outputMeasurable, elementary, four, charge,
    corrected, budget, oldBudget, physical⟩

/-- On the SAME actual free output, the one original selected gain factor
pays both the corrected-good increase and the actual retained unary count.
An empty gain needs no separate case or additional count premise. -/
theorem q1217_actual_uniform_sparse_charge_single_gain
    (source : InitialGainMolecule) (target : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data target.data)
    (lowest : target.data.layers.bounds.ellLo = 1)
    {refinement : target.data.layers.Refinement} (empty : refinement.deleted = ∅)
    (ordered : ∀ a b, target.data.incidence.Parent a b →
      (refinement.thinLayer b).Le (refinement.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper target refinement gamma K) :
    let A := refinement.atomsThinIcc (layerSelectionLowestThin target.data.layers.bounds) sel.zetaU
    let F := generalCutOutputData target.data target.wellFormed A true
    let gain := q1217ActualOutputGain target.data target.wellFormed A
      (q1218ActualInitialGain trace source.gain) true
    ∀ {d : ℕ} (ctx : GoodnessContext d F.incidence)
      (output : OperationTree.State F.incidence (Definition94Variables d F.incidence))
      (_sound : output.molecule.Sound) (_positive : 0 < ctx.epsilon) (_small : ctx.epsilon ≤ 1),
    let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
    (q1217ActualRefinementGoodPositions gain ctx output).card ≤
      outputCtx.goodCount output.molecule + gain.ends.card ∧
    Real.rpow ctx.epsilon
        (proposition1217Gain d (outputCtx.goodCount output.molecule)
          (GoodnessContext.fourCount output.molecule)) * gain.factor d ctx.epsilon ≤
      Real.rpow ctx.epsilon
        (proposition1217Gain d (q1217ActualRefinementGoodPositions gain ctx output).card
          (GoodnessContext.fourCount output.molecule) +
            upsilon d / 2 * ((q1217HalfGainOnlyRetained source target trace sel).card : ℝ)) := by
  intro A F gain d ctx output sound positive small outputCtx
  refine ⟨q1217_corrected_good_count_le_single_gain
    (generalCutOutputData_wellFormed target.data target.wellFormed A true)
      gain ctx output sound, ?_⟩
  exact q1217_actual_free_corrected_good_unary_single_gain source target trace
    lowest empty ordered sel ctx output sound positive small
      (GoodnessContext.fourCount output.molecule)

end
end Boltzmann.HardSphere
