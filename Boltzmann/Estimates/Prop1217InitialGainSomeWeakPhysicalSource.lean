module

public import Boltzmann.Estimates.Prop1217InitialGainExactStoppingPhysicalSource
public import Boltzmann.Estimates.Prop1217InitialGainOptionTwoOriginalGain
public import Boltzmann.Estimates.Prop1213HalfUniformOriginalConstants
public import Boltzmann.Estimates.Prop1217ActualTallyOperation
public import Boltzmann.Estimates.Prop1217ActualPrefixTallyPhysical

/-!
# Actual corrected-source some-lower weak case

The original source produces the actual completed O-prefix, intrinsic thin
fibers, half selectors, lower-fiber forest, and literal Y. The weak-case
consumer builds its own whole-N tally, physical readers and legal operation.
No all-33A-good, target gain, source/fiber law or cutting-law premise is added.
This is a conditional branch of the original case split, not a proof of the
remaining nonweak branch or of the printed Reduction 1 exception procedure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators NNReal

private theorem boundary_index_map {a b : LayerBounds} (eq : a = b)
    (boundary : q1213Boundary a) :
    q1213BoundaryIndex (boundary.map (AtomLayer.cast eq)) = q1213BoundaryIndex boundary := by
  cases boundary <;> simp only [Option.map_none, Option.map_some, q1213BoundaryIndex, AtomLayer.val_cast]

private theorem boundary_count_prefix (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (boundary : q1213Boundary M.data.layers.bounds) :
    q1213BoundaryCount N (boundary.map (AtomLayer.cast trace.bounds_eq)) =
      q1213BoundaryCount M boundary := by
  unfold q1213BoundaryCount
  rw [← q1213_actual_prefix_boundary_lines M N trace boundary, Finset.card_map]

private theorem half_cutoff_preserved (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    {R : N.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds)
    (adjacent : q1213BoundaryIndex boundary + 1 = one.val)
    (crossing : K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) ≤
      (q1213BoundaryCount M boundary : ℝ))
    (later : ∀ other : q1213Boundary M.data.layers.bounds,
      q1213BoundaryIndex boundary < q1213BoundaryIndex other →
      (q1213BoundaryCount M other : ℝ) <
        K.cSeven⁻¹ ^ q1213BoundaryIndex other * ((M.definition71Rho : ℝ) / 2))
    (sel : q1213OriginalHalfUpper N R gamma K) :
    sel.layerOne = AtomLayer.cast trace.bounds_eq one := by
  let target := boundary.map (AtomLayer.cast trace.bounds_eq)
  let original := sel.boundary.map (AtomLayer.cast trace.bounds_eq.symm)
  have originalBack : original.map (AtomLayer.cast trace.bounds_eq) = sel.boundary := by
    cases h : sel.boundary with
    | none => simp only [original, h, Option.map_none]
    | some layer =>
      simp only [original, h, Option.map_some]
      apply congrArg some
      apply Subtype.ext
      simp only [AtomLayer.val_cast]
  have targetIndex : q1213BoundaryIndex target = q1213BoundaryIndex boundary :=
    boundary_index_map trace.bounds_eq boundary
  have originalIndex : q1213BoundaryIndex original = q1213BoundaryIndex sel.boundary :=
    boundary_index_map trace.bounds_eq.symm sel.boundary
  have targetCount : q1213BoundaryCount N target = q1213BoundaryCount M boundary :=
    boundary_count_prefix M N trace boundary
  have originalCount : q1213BoundaryCount N sel.boundary = q1213BoundaryCount M original := by
    rw [← originalBack]
    exact boundary_count_prefix M N trace original
  have rho := q1213_actual_prefix_original_rho M N trace forests
  have sameIndex : q1213BoundaryIndex sel.boundary = q1213BoundaryIndex boundary := by
    rcases lt_trichotomy (q1213BoundaryIndex sel.boundary) (q1213BoundaryIndex boundary) with h | h | h
    · have upper := sel.crossing_lt target (by simpa only [targetIndex] using h)
      rw [targetIndex, targetCount, rho] at upper
      exact False.elim ((not_lt_of_ge crossing) upper)
    · exact h
    · have upper := later original (by simpa only [originalIndex] using h)
      have lower := sel.crossing_ge
      rw [originalCount, rho] at lower
      rw [originalIndex] at upper
      exact False.elim ((not_lt_of_ge lower) upper)
  apply Subtype.ext
  have currentAdjacent := sel.adjacent
  rw [AtomLayer.val_cast]
  omega

/-- Produce the original actual prefix, thin selector and some-lower weak
cutting from corrected source data, with actual physical readers and no
all-good standing convention. -/
theorem q1217_initialGain_exists_actual_some_weak_physical_source
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (full : M.data.IsFull)
    {dimension particles : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory dimension particles} {tau : ℝ≥0}
    (realization : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (originalPresentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (nongrazing : ∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O →
      contactNormalVelocityScalar (gamma (realization.events.eventTime atom))
        (realization.segmentPieceEquiv (M.data.incidence.maximalOvSegmentOf
          (M.data.incidence.portEdge (originalPresentations atom).bottomFirst))).1.particle
        (realization.segmentPieceEquiv (M.data.incidence.maximalOvSegmentOf
          (M.data.incidence.portEdge (originalPresentations atom).bottomSecond))).1.particle ≠ 0)
    (K : LayerSelectionConstants) (reduction : q1213OriginalReduction M K)
    (positive : 0 < M.definition71Rho) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (top : 2 * K.cSeven ^ L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤
      K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
    ∃ (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds),
      q1213BoundaryIndex boundary + 1 = one.val ∧
      K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) ≤
        (q1213BoundaryCount M boundary : ℝ) ∧
      (∀ later : q1213Boundary M.data.layers.bounds,
        q1213BoundaryIndex boundary < q1213BoundaryIndex later →
        (q1213BoundaryCount M later : ℝ) <
          K.cSeven⁻¹ ^ q1213BoundaryIndex later * ((M.definition71Rho : ℝ) / 2)) ∧
    let chosen := Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl chosen.toList ∧
      N.data.IsFull ∧ N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) ∧
      (∀ line : M.data.incidence.Line, N.labels (trace.lineEquiv line) = M.labels line) ∧
    ∃ indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ,
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    ∃ (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
      (lower : q1213OriginalHalfLower sel),
      sel.layerOne = AtomLayer.cast trace.bounds_eq one ∧
      (lower.zetaD = none ↔ sel.layerOne.val = 1 ∨
        (q1213HalfVStar sel (layerSelectionLowestThin N.data.layers.bounds) : ℝ) ≤
          K.cFive⁻¹ * (sel.rhoSecond : ℝ)) ∧
    ∃ _empty : R.deleted = ∅, ∃ _ordered : ∀ a b, N.data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a),
    ∀ (lowerLayer : ThinLayer N.data.layers.bounds), lower.zetaD = some lowerLayer →
    ∀ (_six : 2 ≤ K.cSix),
    ∀ _fiveThin : 10 * ((L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive,
    ∀ _sixGrowth : 10 * K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) + 1 ≤ K.cSix,
    ∀ _sevenGrowth : 2 * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) ≤ K.cSeven,
    ∀ _hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix,
    ∀ (d : ℕ) (originalD : M.data.incidence.SplittingData d),
    ∀ (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily),
      (∀ atom, ((fun e => (originalD.x e, originalD.v e)), originalD.t) ∈
        (presentations atom).definition73RegularContactStateSet originalD.eps) →
    ∀ (cTwo cThree cFour cEight : ℝ),
      cThree = cTwo ^ 100 → cFour = cThree ^ 100 → K.cFive = cFour ^ 100 →
      max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo → K.cFive ≤ cEight →
      4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
        K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight →
      K.cTen = (cEight ^ 100) ^ 100 →
      K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100 →
    let D := q1218_actual_prefix_splittingData trace originalD
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let V := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    (G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) →
    cTwo⁻¹ * (lower.rhoThird : ℝ) ≤ (N.data.incidence.definition1216WeakDegeneracyCount D V : ℝ) →
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      let actual := q1217_actual_prefix_tally_splittingData trace originalD T
      actual.eps = originalD.eps ∧
      (∀ atom, actual.t atom = originalD.t (trace.retainedAtomEmbedding atom)) ∧
      (∀ atom, actual.layer atom = originalD.layer (trace.retainedAtomEmbedding atom)) ∧
      (∀ edge, (actual.x (trace.edgeMap edge), actual.v (trace.edgeMap edge)) =
        (originalD.x edge, originalD.v edge)) ∧
      (∀ port, (actual.x (N.data.incidence.portEdge port), actual.v (N.data.incidence.portEdge port)) =
        (originalD.x (M.data.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)),
          originalD.v (M.data.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)))) ∧
      (∀ e f : N.data.incidence.BottomEnd, actual.initialLink e.val f.val ↔
        originalD.initialLink ((q1218_actual_prefix_bottomEndEquiv trace).symm e).val
          ((q1218_actual_prefix_bottomEndEquiv trace).symm f).val) ∧
      (∀ A B, actual.precedesCut A B ↔ N.data.incidence.CutPrecedes
        (q1217StepsCutTree N.data.incidence T.steps) A B) ∧
      (∀ sa ∈ T.steps, ∀ p, actual.freeEndOrBondIn sa.2 p ↔
        N.data.incidence.portAtom p ∈ sa.2 ∧
          (N.data.incidence.piecePortForm sa.1 sa.2 p = .bond ∨
            N.data.incidence.piecePortForm sa.1 sa.2 p = .nonemptyEnd .free)) ∧
      proposition1217Equation1226 d (T.goodCount actual) T.fourCount cFour (lower.rhoThird : ℝ) ∧
      proposition1217Equation1211 d (T.goodCount actual) T.fourCount
        (((cEight ^ 100) ^ 100) ^ 100) (M.definition71Rho : ℝ) ∧
      (∀ (W : Type) (restriction : Set W),
        let tree := OperationTree.ofCuts N.data.incidence W (T.steps.map Prod.snd) 0
        let branch := OperationTree.branchOfCuts N.data.incidence W (T.steps.map Prod.snd) 0
        let state : OperationTree.State N.data.incidence W :=
          ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), restriction⟩
        tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
          branch.run state = ⟨q1217TallyComponents T, restriction⟩) := by
  obtain ⟨boundary, one, adjacent, crossing, later, _density, _next⟩ :=
    q1213_original_half_boundary_choice M member.1 K reduction positive seven ten L layerCap top
  let chosen := Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)
  obtain ⟨N, trace, completed, targetFull, count, labels, indices, empty, cap,
    partition, disjoint, ordered, unchosen, forests, components, criterion,
    bands, convex, zero, current, positiveFibers⟩ :=
    q1213_initialGain_exists_actual_selected_component_source M gain member full chosen
  let R := actualGlobalThinRefinement N.data N.wellFormed indices
  obtain ⟨sel⟩ := q1213_initialGain_actual_original_half_upper_exists M N gain member trace chosen count
    R empty cap K reduction positive seven ten L layerCap top thin
  have lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
  obtain ⟨lower⟩ := q1213_original_half_lower_exists lowest sel
  have sameCutoff := half_cutoff_preserved M N trace (fun layer => member.2.2.2.2.2.1.1 layer)
    boundary one adjacent crossing later sel
  have regular : N.data.incidence.IsRegular := N.data.incidence.isRegular_of_isFull targetFull
  have noTwo := q1218_actual_prefix_noTwo trace
    (q1218_original_realized_regular_noTwo realization originalPresentations nongrazing).2
  refine ⟨boundary, one, adjacent, crossing, later, N, trace, completed, targetFull,
    regular, noTwo, count, labels, indices, sel, lower, sameCutoff, lower.stopping, empty, ordered, ?_⟩
  intro lowerLayer selected six fiveThin sixGrowth sevenGrowth hierarchy d originalD presentations contact
    cTwo cThree cFour cEight threePower fourPower fivePower large eightOrder scale tenPower twelvePower
    D Y V G smallG weak
  have currentCap : N.data.layers.bounds.ellHi ≤ L := by rwa [← trace.bounds_eq]
  obtain ⟨numericConstants, _otherConstants⟩ := q1213_half_uniform_original_constants lowest L currentCap
    sel lower six fiveThin sixGrowth sevenGrowth hierarchy cEight eightOrder scale tenPower twelvePower
  have actualScale := (q1213_half_scale_uniform lowest L currentCap sel lower).trans scale
  have lowerOrder : lowerLayer.layer.val ≤ sel.layerOne.val := by
    have order := lower.below lowerLayer selected
    change lowerLayer.layer.val < sel.layerOne.val ∨
      (lowerLayer.layer.val = sel.layerOne.val ∧ lowerLayer.index < sel.thinIndex) at order
    omega
  let originalLayer := AtomLayer.cast trace.bounds_eq.symm lowerLayer.layer
  have selectedLayer : originalLayer ∈ chosen := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [originalLayer, sameCutoff, AtomLayer.val_cast] using lowerOrder
  have sameLayer : AtomLayer.cast trace.bounds_eq originalLayer = lowerLayer.layer := by
    apply Subtype.ext
    simp only [originalLayer, AtomLayer.val_cast]
  have forestLower : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin lowerLayer) := by
    have result := forests originalLayer selectedLayer lowerLayer.index
    rw [sameLayer] at result
    exact result
  have zeroClosed : ∀ layer : AtomLayer N.data.layers.bounds,
      N.data.incidence.tr129ZeroThinLayerClosed R layer := by
    intro layer
    have same : AtomLayer.cast trace.bounds_eq (AtomLayer.cast trace.bounds_eq.symm layer) = layer := by
      apply Subtype.ext
      simp only [AtomLayer.val_cast]
    have result := (zero (AtomLayer.cast trace.bounds_eq.symm layer)).1
    rw [same] at result
    exact result
  have yMiddle : Y ⊆ R.atomsThinIoo lowerLayer sel.zetaU :=
    proposition1213Y_subset R N.wellFormed.bondOrientation
      (q1213BoundaryLines N sel.boundary) sel.lineSet (some lowerLayer) sel.zetaU
  obtain ⟨T, start, noB, no44, _four, _singletons, tallyGain⟩ :=
    q1217_initialGain_option2_actual_half_original_gain M N gain member trace chosen count
      R empty cap ordered zeroClosed positiveFibers (fun layer => (zero layer).2) sel lower
      (by linarith) reduction numericConstants lowerLayer selected regular noTwo targetFull Y yMiddle forestLower
  obtain ⟨localGain, fullGain⟩ := tallyGain d D cTwo cThree cFour cEight
    threePower fourPower fivePower large eightOrder actualScale smallG weak
  obtain ⟨eps, clocks, layers, links, order, ports⟩ := q1217_actual_prefix_tally_readers trace originalD T
  obtain ⟨phase, portPhase⟩ := q1217_actual_prefix_tally_phase trace originalD T presentations contact
  refine ⟨T, start, noB, no44, eps, clocks, layers, phase, portPhase, links, order, ports,
    localGain, fullGain, ?_⟩
  intro W restriction
  simpa only [start] using q1217_actual_tally_operation W T restriction

end Boltzmann.HardSphere
