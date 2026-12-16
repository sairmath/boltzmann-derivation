module

public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorNonweakProfileTallies
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeak
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorNonweakProfileTalliesSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses

/-!
# Actual ThirtyThreeB lower no-weak certificates on produced profile cells

Select the genuine bounded-error SOME profile source once. Retain its
classifier, reference, prefix, tail, complete tally, numerical alternative,
physical readers, operation and whole-cell weak exclusions. For each actual
ThirtyThreeB step on every point of that same original cell, those exclusions
produce a literal zero weak-degeneracy count on the piece's own atoms.

The certificate uses the physical datum evaluated at that point and the
history of the same complete tally. Its epsilon, velocities and clocks are
exact readers. No count, no-weak, separation or successful-output hypothesis
is added. This source certificate precedes the final word occurrence and
physical restriction transport; it does not assert an arbitrary Output export.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem actual_33B_profile_weak_count_eq_zero
    {M : RawIncidence} {d : ℕ} (D : M.SplittingData d) (A : Finset M.Atom)
    (noAtom : ∀ a : M.Atom, a ∈ A → ¬ M.definition1216WeaklyDegenerateAtom D a)
    (noPair : ∀ a : M.Atom, a ∈ A → ∀ b : M.Atom, b ∈ A →
      ¬ M.definition1216WeaklyDegeneratePair D a b) :
    M.definition1216WeakDegeneracyCount D A = 0 := by
  have emptyAtoms : M.definition1216WeaklyDegenerateAtoms D A = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a member
    obtain ⟨inside, weak⟩ := definition1216_mem_weaklyDegenerateAtoms.mp member
    exact noAtom a inside weak
  have emptyPairs : M.definition1216WeaklyDegeneratePairs D A = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro pair member
    obtain ⟨⟨inside, _⟩, a, first, b, second, weak⟩ :=
      definition1216_mem_weaklyDegeneratePairs.mp member
    exact noPair a (inside first) b (inside second) weak
  unfold definition1216WeakDegeneracyCount
  simp only [emptyAtoms, emptyPairs, Finset.card_empty, Nat.zero_add]

/-- The actual bounded-error SOME source produces the lower no-weak datum
on the SAME code, reference, prefix, tail and complete tally. All existing
source output fields remain together as the first final certificate. The
last field supplies L equal to the actual piece atoms and the literal datum
with this same tally's history, for every point of the entire profile cell. -/
theorem q97_actual_thirtyThreeB_profile_source_lower_no_weak_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (one : AtomLayer M.data.layers.bounds) (trace : ODeletionPrefix M.data N.data)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom : N.data.incidence.Atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (forests : ∀ layer : AtomLayer M.data.layers.bounds, layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) → ∀ k : ℕ,
      N.data.incidence.IsForestIn N.wellFormed.bondOrientation
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩))
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
          (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (sameCutoff : sel.layerOne = AtomLayer.cast trace.bounds_eq one)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (reduction : q1213OriginalReduction M K)
    (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    let D := q1218_actual_prefix_splittingData trace originalD
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let originalV := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let band := generalCutOutputData N.data N.wellFormed A true
    let bandWf := generalCutOutputData_wellFormed N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let ports := generalCutOutputPortEquiv N.data N.wellFormed A true
    let bandD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let bandReader : Definition73AllEdgeRealAssociatedVariables d M.data.incidence →
        Definition73AllEdgeRealAssociatedVariables d band.incidence :=
      fun state => q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD
    let qualified : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
      {state | (∀ atom : M.data.incidence.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet originalD.eps) ∧
        ¬ ((G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) ∧
          cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
            (N.data.incidence.definition1216WeakDegeneracyCount
              (q1218_actual_prefix_splittingData trace (q1217PhysicalStateData originalD state))
              originalV : ℝ))}
    Measurable splitting.subCase ∧
      splitting.numCases = (32 : ℕ) ^ band.incidence.atomCount ∧
      splitting.numCases ≤ (32 : ℕ) ^ M.data.incidence.atomCount ∧
      (∀ code : Fin splitting.numCases,
        MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
          splitting.Part code state}) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∃! code : Fin splitting.numCases,
          state ∈ qualified ∧ splitting.Part code state) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∀ atom : band.incidence.Atom,
          bandReader state ∈
            (bandWf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
              originalD.eps) ∧
      ∀ code : Fin splitting.numCases,
        qualified ∩ {state | splitting.Part code state} = ∅ ∨
        ∃ reference : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
          reference ∈ qualified ∧ splitting.Part code reference ∧
          ∃ (prefixRun : band.incidence.proposition1217Run)
              (tail complete : band.incidence.proposition1217Tally),
            prefixRun.start = Finset.univ ∧ tail.start = prefixRun.remaining ∧
            complete.start = Finset.univ ∧ complete.steps = prefixRun.steps ++ tail.steps ∧
            complete.fourCount = prefixRun.fourCount + tail.fourCount ∧
            (prefixRun.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ prefixRun.steps →
              band.incidence.PieceIsTwo sa.1 sa.2 ∨ band.incidence.PieceIsThree sa.1 sa.2 ∨
              band.incidence.PieceIsFour sa.1 sa.2 ∨ band.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
            complete.fortyFourCount = 0 ∧
            let referenceD := q1217PhysicalStateData originalD reference
            let referencePrefixD := q1218_actual_prefix_splittingData trace referenceD
            let referenceBandD := p1218_actual_output_splittingData N.data N.wellFormed A true
              referencePrefixD
            let referenceActual := q1217_actual_tally_splittingData referenceBandD complete
            ((∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                band.incidence.IsGoodPiece sa.1 sa.2 referenceActual) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
              proposition1217Gain d
                (complete.steps.countP (fun sa => decide
                  (band.incidence.IsGoodPiece sa.1 sa.2 referenceActual ∨
                    band.incidence.PieceIsThirtyThreeA sa.1 sa.2))) complete.fourCount) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
                proposition1217Gain d complete.toproposition1217Run.thirtyThreeACount
                  complete.fourCount ∨
              (complete.fourCount : ℝ) ≤
                (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ +
                  upsilon d ^ (2 : ℕ) / 1000000) * (lower.rhoThird : ℝ)) ∧
            referenceActual.eps = originalD.eps ∧
            (∀ atom : band.incidence.Atom,
              referenceActual.t atom =
                reference.2 (trace.retainedAtomEmbedding (atoms atom).val)) ∧
            (∀ atom : band.incidence.Atom,
              referenceActual.layer atom =
                originalD.layer (trace.retainedAtomEmbedding (atoms atom).val)) ∧
            (∀ edge : band.incidence.Edge, (referenceActual.x edge, referenceActual.v edge) =
              p1218_actual_output_phase_reader N.data N.wellFormed A true d
                (fun edge => (referencePrefixD.x edge, referencePrefixD.v edge)) edge) ∧
            (∀ port : band.incidence.Port,
              (referenceActual.x (band.incidence.portEdge port),
                referenceActual.v (band.incidence.portEdge port)) =
                reference.1 (M.data.incidence.portEdge
                  (q1218_actual_prefix_portEmbedding trace (ports port).val))) ∧
            referenceActual.initialLink = referenceBandD.initialLink ∧
            (∀ B C : Finset band.incidence.Atom, referenceActual.precedesCut B C ↔
              band.incidence.CutPrecedes (q1217StepsCutTree band.incidence complete.steps) B C) ∧
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ complete.steps → ∀ port : band.incidence.Port,
                referenceActual.freeEndOrBondIn sa.2 port ↔
                  band.incidence.portAtom port ∈ sa.2 ∧
                  (band.incidence.piecePortForm sa.1 sa.2 port = .bond ∨
                    band.incidence.piecePortForm sa.1 sa.2 port = .nonemptyEnd .free)) ∧
            (∀ (W : Type) (restriction : Set W),
              let tree := OperationTree.ofCuts band.incidence W (complete.steps.map Prod.snd) 0
              let branch := OperationTree.branchOfCuts band.incidence W (complete.steps.map Prod.snd) 0
              let state : OperationTree.State band.incidence W :=
                ⟨CutMolecule.optional (CutComponent.remainderOf band.incidence Finset.univ), restriction⟩
              tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
                branch.run state = ⟨q1217TallyComponents complete, restriction⟩) ∧
            (let physical := q1217_actual_tally_splittingData bandD complete;
              physical.eps = bandD.eps ∧ physical.x = bandD.x ∧ physical.v = bandD.v ∧
                physical.t = bandD.t ∧ physical.initialLink = bandD.initialLink ∧
                  physical.layer = bandD.layer) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              ∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
                sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                  (∀ a : band.incidence.Atom, a ∈ sa.2 →
                    ¬ band.incidence.definition1216WeaklyDegenerateAtom
                      (q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete) a) ∧
                  (∀ a : band.incidence.Atom, a ∈ sa.2 →
                    ∀ b : band.incidence.Atom, b ∈ sa.2 →
                      ¬ band.incidence.definition1216WeaklyDegeneratePair
                        (q1217_actual_tally_splittingData
                          (q1217PhysicalStateData bandD (bandReader state)) complete) a b))) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              ∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
                sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                  ∃ L : Finset band.incidence.Atom, sa.2 ⊆ L ∧
                    ∃ pointD : band.incidence.SplittingData d,
                      pointD = q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete ∧
                      pointD.eps = originalD.eps ∧
                      (∀ edge : band.incidence.Edge,
                        pointD.v edge = ((bandReader state).1 edge).2) ∧
                      pointD.t = (bandReader state).2 ∧
                      band.incidence.definition1216WeakDegeneracyCount pointD L = 0) := by
  intro _D _Y _originalV _G _A band _bandWf _atoms _ports bandD bandReader _splitting _qualified
  obtain ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact,
      profileSources⟩ :=
    q1217_initialGain_nonweak_profile_tallies_of_source_clauses M N
      sourceLowest sourceClauseB sourceForests one trace
      budget R empty cap ordered forests zero positive sel lower sameCutoff regular noTwo
      full reduction seven numericConstants thinConstants lowerLayer selected d originalD
      presentations cTwo cThree cFour threePower fourPower fivePower large
  refine ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact, ?_⟩
  intro code
  rcases profileSources code with emptyCell | produced
  · exact Or.inl emptyCell
  · obtain ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
        prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44,
        originalCertificate⟩ := produced
    refine Or.inr ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
      prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44, ?_⟩
    intro _referenceD _referencePrefixD _referenceBandD _referenceActual
    have preservedCertificate := originalCertificate
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, wholeCellExclusion⟩ := originalCertificate
    refine ⟨preservedCertificate, ?_⟩
    intro state statePart sa inT shape
    let pointD := q1217_actual_tally_splittingData
      (q1217PhysicalStateData bandD (bandReader state)) complete
    obtain ⟨noAtom, noPair⟩ := wholeCellExclusion state statePart sa inT shape
    have noWeak : band.incidence.definition1216WeakDegeneracyCount pointD sa.2 = 0 :=
      actual_33B_profile_weak_count_eq_zero pointD sa.2 noAtom noPair
    exact ⟨sa.2, Finset.Subset.refl sa.2, pointD, rfl, rfl, fun _edge => rfl, rfl, noWeak⟩



/-- Convert the same actual atom and unordered-pair exclusions to literal zero.
This reader chooses no physical point, tally or support. -/
theorem q97_actual_profile_weak_count_eq_zero
    {M : RawIncidence} {d : ℕ} (D : M.SplittingData d) (A : Finset M.Atom)
    (noAtom : ∀ a : M.Atom, a ∈ A → ¬ M.definition1216WeaklyDegenerateAtom D a)
    (noPair : ∀ a : M.Atom, a ∈ A → ∀ b : M.Atom, b ∈ A →
      ¬ M.definition1216WeaklyDegeneratePair D a b) :
    M.definition1216WeakDegeneracyCount D A = 0 :=
  actual_33B_profile_weak_count_eq_zero D A noAtom noPair


end
end Boltzmann.HardSphere
