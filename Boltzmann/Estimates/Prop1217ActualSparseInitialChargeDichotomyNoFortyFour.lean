module

public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakChargedBand
public import Boltzmann.Estimates.Prop1217ActualSparseWitnessCells
public import Boltzmann.Estimates.Prop1217ActualRefinementChargeSurvival
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses

/-!
The actual no44 sparse-cell dichotomy used by the SAME sparse-before-owner
execution. These four original declarations retain their exact natural
point/cell and tally proof; no later source selector or refinement budget
is imported from the larger charged-physical-runs producer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem nonweak_sparse_count_le_context_good {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (D : M.SplittingData d) (T : M.proposition1217Tally) (ctx : GoodnessContext d M)
    (epsilon : ctx.epsilon = D.eps)
    (links : ∀ p q : M.Port, D.initialLink (M.portEdge p) (M.portEdge q) →
      LinksEdges ctx.links (M.portEdge p) (M.portEdge q))
    (layers : ∀ n : M.Atom, D.layer n = (ctx.layers.atomLayer n).val)
    (no44 : ∀ sa : Finset M.Atom × Finset M.Atom,
      sa ∈ T.steps → ¬ M.PieceIsFortyFour sa.1 sa.2)
    {k : ℕ} (code : q1217ActualSparseWitnessCode T k) (nonempty : ctx.restriction.Nonempty)
    (uniform : ∀ z ∈ ctx.restriction, q1217SparseWitnessAdmissible D T code z) :
    q1217SparseWitnessCount code ≤ ctx.goodCount (q1217TallyComponents T) := by
  let occupied := Finset.univ.filter (fun slot : Fin k => code slot ≠ none)
  have hasWitness (slot : occupied) :
      ∃ (step : T.steps.toFinset) (w : q1217GoodWitness M), code slot.val = some (step, w) := by
    have present : code slot.val ≠ none := (Finset.mem_filter.mp slot.property).2
    cases value : code slot.val with
    | none => exact (present value).elim
    | some pair => exact ⟨pair.1, pair.2, rfl⟩
  choose step witness selected using hasWitness
  have hasIndex (slot : occupied) :
      ∃ j : ℕ, j < T.steps.length ∧ T.steps[j]? = some (step slot).val := by
    obtain ⟨j, bound, value⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (step slot).property)
    exact ⟨j, bound, by rw [List.getElem?_eq_getElem bound, value]⟩
  choose position positionBound positionAt using hasIndex
  let indices := (List.range (q1217TallyComponents T).length).filter fun j =>
    decide (∃ X, (q1217TallyComponents T)[j]? = some X ∧
      ctx.IsGood ((q1217TallyComponents T).take j) X)
  have inIndices (slot : occupied) : position slot ∈ indices.toFinset := by
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr ?_, ?_⟩
    · simpa only [q1217TallyComponents, List.length_map] using positionBound slot
    · let sa := (step slot).val
      have excluded := no44 sa (List.mem_toFinset.mp (step slot).property)
      have good := q1217_actual_uniform_witness_good_except_fortyFour path acyclic regular D T ctx
        epsilon links layers (positionAt slot) excluded (witness slot) nonempty
        (fun z member => (uniform z member).2 slot.val (step slot) (witness slot) (selected slot))
      simp only [decide_eq_true_eq]
      refine ⟨(CutComponent.remainderOf M sa.1).piece sa.2, ?_, good⟩
      rw [q1217TallyComponents, List.getElem?_map, positionAt slot]
      rfl
  let embedding : occupied → indices.toFinset := fun slot => ⟨position slot, inIndices slot⟩
  have injective : Function.Injective embedding := by
    intro first second same
    have samePosition : position first = position second := congrArg Subtype.val same
    have firstAt := positionAt first
    rw [samePosition] at firstAt
    have sameStep : step first = step second :=
      Subtype.ext (Option.some.inj (firstAt.symm.trans (positionAt second)))
    obtain ⟨z, member⟩ := nonempty
    apply Subtype.ext
    apply (uniform z member).1 first.val second.val (step first) (witness first) (witness second)
      (selected first)
    rw [sameStep]
    exact selected second
  have bound := Fintype.card_le_of_injective embedding injective
  have finiteBound : occupied.card ≤ indices.toFinset.card := by
    simpa only [Fintype.card_coe] using bound
  have nodup : indices.Nodup := List.nodup_range.filter _
  rw [List.toFinset_card_of_nodup nodup] at finiteBound
  exact finiteBound


private theorem nonweak_every_actual_good_step_selected {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) {k : ℕ}
    (code : q1217ActualSparseWitnessCode T k)
    (point : Definition73AllEdgeRealAssociatedVariables d M)
    (admissible : q1217SparseWitnessAdmissible D T code point)
    (captured : T.goodCount
      (q1217_actual_tally_splittingData (q1217PhysicalStateData D point) T) ≤
      q1217SparseWitnessCount code)
    (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ T.steps)
    (good : M.IsGoodPiece sa.1 sa.2
      (q1217_actual_tally_splittingData (q1217PhysicalStateData D point) T)) :
    ∃ (slot : Fin k) (step : T.steps.toFinset) (w : q1217GoodWitness M),
      code slot = some (step, w) ∧ step.val = sa := by
  let nativeD := q1217_actual_tally_splittingData (q1217PhysicalStateData D point) T
  let occupied := Finset.univ.filter (fun slot : Fin k => code slot ≠ none)
  have hasWitness (slot : occupied) :
      ∃ (step : T.steps.toFinset) (w : q1217GoodWitness M),
        code slot.val = some (step, w) := by
    have present : code slot.val ≠ none := (Finset.mem_filter.mp slot.property).2
    cases value : code slot.val with
    | none => exact (present value).elim
    | some pair => exact ⟨pair.1, pair.2, rfl⟩
  choose step witness selected using hasWitness
  let selectedStep : occupied → (Finset M.Atom × Finset M.Atom) :=
    fun slot => (step slot).val
  have injective : Function.Injective selectedStep := by
    intro first second same
    have sameStep : step first = step second := Subtype.ext same
    apply Subtype.ext
    apply admissible.1 first.val second.val (step first) (witness first) (witness second)
      (selected first)
    rw [sameStep]
    exact selected second
  let actualGood := T.steps.toFinset.filter fun sb =>
    M.IsGoodPiece sb.1 sb.2 nativeD
  have selectedSubset : occupied.attach.image selectedStep ⊆ actualGood := by
    intro sb inImage
    obtain ⟨slot, _, rfl⟩ := Finset.mem_image.mp inImage
    apply Finset.mem_filter.mpr
    exact ⟨(step slot).property, q1217_good_of_witness _ _ nativeD (witness slot)
      (admissible.2 slot.val (step slot) (witness slot) (selected slot))⟩
  have selectedCard : (occupied.attach.image selectedStep).card = occupied.card := by
    rw [Finset.card_image_of_injective _ injective, Finset.card_attach]
  have goodCard : actualGood.card = T.goodCount nativeD := by
    have same : actualGood = (T.steps.filter (fun sb => decide
        (M.IsGoodPiece sb.1 sb.2 nativeD))).toFinset := by
      ext sb
      simp only [actualGood, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq]
    rw [same, List.toFinset_card_of_nodup
      (T.toproposition1217Run.steps_nodup.filter (fun sb => decide
        (M.IsGoodPiece sb.1 sb.2 nativeD))), ← List.countP_eq_length_filter]
    rfl
  have allSelected : occupied.attach.image selectedStep = actualGood := by
    apply Finset.eq_of_subset_of_card_le selectedSubset
    rw [selectedCard, goodCard]
    exact captured
  have inGood : sa ∈ actualGood :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr member, good⟩
  rw [← allSelected] at inGood
  obtain ⟨slot, _, same⟩ := Finset.mem_image.mp inGood
  exact ⟨slot.val, step slot, witness slot, selected slot, same⟩

private theorem nonweak_actual_initial_charge_le {data : MoleculeData} {d : ℕ}
    (path : data.incidence.LinePathWellFormed)
    (acyclic : data.incidence.ParentAcyclic) (regular : data.incidence.IsRegular)
    (gain : InitialGainSet data) (D : data.incidence.SplittingData d)
    (T : data.incidence.proposition1217Tally) (ctx : GoodnessContext d data.incidence)
    (epsilon : ctx.epsilon = D.eps)
    (links : ∀ p q : data.incidence.Port,
      D.initialLink (data.incidence.portEdge p) (data.incidence.portEdge q) →
      LinksEdges ctx.links (data.incidence.portEdge p) (data.incidence.portEdge q))
    (layers : ∀ n : data.incidence.Atom, D.layer n = (ctx.layers.atomLayer n).val)
    (no44 : ∀ sa : Finset data.incidence.Atom × Finset data.incidence.Atom,
      sa ∈ T.steps → ¬ data.incidence.PieceIsFortyFour sa.1 sa.2)
    {k : ℕ} (code : q1217ActualSparseWitnessCode T k)
    (point : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (pointMember : point ∈ ctx.restriction)
    (uniform : ∀ z ∈ ctx.restriction, q1217SparseWitnessAdmissible D T code z)
    (captured : T.goodCount
      (q1217_actual_tally_splittingData (q1217PhysicalStateData D point) T) ≤
      q1217SparseWitnessCount code) :
    T.steps.countP (fun sa => decide
      (data.incidence.IsGoodPiece sa.1 sa.2
        (q1217_actual_tally_splittingData (q1217PhysicalStateData D point) T) ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ≤
      (q1217ActualRefinementChargedPositions gain ctx
        ⟨q1217TallyComponents T, ctx.restriction⟩).card := by
  let nativeD := q1217_actual_tally_splittingData (q1217PhysicalStateData D point) T
  let rawCharged := T.steps.toFinset.filter fun sa =>
    data.incidence.IsGoodPiece sa.1 sa.2 nativeD ∨
      data.incidence.PieceIsThirtyThreeA sa.1 sa.2
  let indices := q1217ActualRefinementChargedPositions gain ctx
    ⟨q1217TallyComponents T, ctx.restriction⟩
  have hasIndex (step : rawCharged) :
      ∃ j : ℕ, j < T.steps.length ∧ T.steps[j]? = some step.val := by
    have member : step.val ∈ T.steps :=
      List.mem_toFinset.mp (Finset.mem_filter.mp step.property).1
    obtain ⟨j, bound, value⟩ := List.mem_iff_getElem.mp member
    exact ⟨j, bound, by rw [List.getElem?_eq_getElem bound, value]⟩
  choose position positionBound positionAt using hasIndex
  have inIndices (step : rawCharged) : position step ∈ indices := by
    dsimp only [indices, q1217ActualRefinementChargedPositions]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, ?_⟩
    · simpa only [q1217TallyComponents, List.length_map] using positionBound step
    · let sa := step.val
      have member : sa ∈ T.steps :=
        List.mem_toFinset.mp (Finset.mem_filter.mp step.property).1
      refine ⟨(CutComponent.remainderOf data.incidence sa.1).piece sa.2, ?_, ?_⟩
      · rw [q1217TallyComponents, List.getElem?_map, positionAt step]
        rfl
      · rcases (Finset.mem_filter.mp step.property).2 with good | pairA
        · obtain ⟨slot, chosenStep, witness, selected, same⟩ :=
            nonweak_every_actual_good_step_selected D T code point (uniform point pointMember)
              captured sa member good
          have excluded := no44 sa member
          have uniformWitness : ∀ z ∈ ctx.restriction,
              q1217GoodWitnessValid sa.1 sa.2
                (q1217_actual_tally_splittingData (q1217PhysicalStateData D z) T) witness := by
            intro z inRestriction
            have valid := (uniform z inRestriction).2 slot chosenStep witness selected
            simpa only [same] using valid
          have oldGood := q1217_actual_uniform_witness_good_except_fortyFour path acyclic regular D T ctx
            epsilon links layers (positionAt step) excluded witness
              ⟨point, pointMember⟩ uniformWitness
          exact Or.inl (InitialGainGoodness.Component.good_of_old gain ctx oldGood)
        · exact Or.inr
            ((CutComponent.piece_remainderOf_isThirtyThreeA_iff
              data.incidence path acyclic regular sa.1 sa.2).mpr pairA)
  let embedding : rawCharged → indices := fun step => ⟨position step, inIndices step⟩
  have injective : Function.Injective embedding := by
    intro first second same
    have samePosition : position first = position second := congrArg Subtype.val same
    have firstAt := positionAt first
    rw [samePosition] at firstAt
    exact Subtype.ext (Option.some.inj (firstAt.symm.trans (positionAt second)))
  have bound := Fintype.card_le_of_injective embedding injective
  have finiteBound : rawCharged.card ≤ indices.card := by
    simpa only [Fintype.card_coe] using bound
  have rawCard : rawCharged.card = T.steps.countP (fun sa => decide
      (data.incidence.IsGoodPiece sa.1 sa.2 nativeD ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) :=
    by
      have same : rawCharged = (T.steps.filter (fun sa => decide
          (data.incidence.IsGoodPiece sa.1 sa.2 nativeD ∨
            data.incidence.PieceIsThirtyThreeA sa.1 sa.2))).toFinset := by
        ext sa
        simp only [rawCharged, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
          decide_eq_true_eq]
      rw [same, List.toFinset_card_of_nodup
        (T.toproposition1217Run.steps_nodup.filter (fun sa => decide
          (data.incidence.IsGoodPiece sa.1 sa.2 nativeD ∨
            data.incidence.PieceIsThirtyThreeA sa.1 sa.2))),
        ← List.countP_eq_length_filter]
  rw [rawCard] at finiteBound
  exact finiteBound

/-- The SAME original sparse cell counts real B witnesses as good. Only
its actual no44 field is needed; no normal-only inventory is assumed. -/
theorem q1217_actual_sparse_initial_charge_dichotomy_no_fortyFour {data : MoleculeData} {d : ℕ}
    (path : data.incidence.LinePathWellFormed)
    (acyclic : data.incidence.ParentAcyclic) (regular : data.incidence.IsRegular)
    (gain : InitialGainSet data) (D : data.incidence.SplittingData d)
    (T : data.incidence.proposition1217Tally) (ctx : GoodnessContext d data.incidence)
    (epsilon : ctx.epsilon = D.eps)
    (links : ∀ p q : data.incidence.Port,
      D.initialLink (data.incidence.portEdge p) (data.incidence.portEdge q) →
      LinksEdges ctx.links (data.incidence.portEdge p) (data.incidence.portEdge q))
    (layers : ∀ n : data.incidence.Atom, D.layer n = (ctx.layers.atomLayer n).val)
    (no44 : ∀ sa : Finset data.incidence.Atom × Finset data.incidence.Atom,
      sa ∈ T.steps → ¬ data.incidence.PieceIsFortyFour sa.1 sa.2)
    (k : ℕ) (index : Fin (q1217ActualSparseWitnessSplitting D T k).numCases)
    (point : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (pointMember : point ∈ ctx.restriction)
    (cell : ∀ z ∈ ctx.restriction, (q1217ActualSparseWitnessSplitting D T k).Part index z) :
    k ≤ ctx.goodCount (q1217TallyComponents T) ∨
      T.steps.countP (fun sa => decide
        (data.incidence.IsGoodPiece sa.1 sa.2
          (q1217_actual_tally_splittingData (q1217PhysicalStateData D point) T) ∨
          data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ≤
        (q1217ActualRefinementChargedPositions gain ctx
          ⟨q1217TallyComponents T, ctx.restriction⟩).card := by
  let code := (Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index
  have uniform : ∀ z ∈ ctx.restriction, q1217SparseWitnessAdmissible D T code z := by
    intro z member
    exact q1217_actual_sparse_witness_part_admissible D T k index z (cell z member)
  have coverage := q1217_actual_sparse_witness_part_coverage D T k index point
    (cell point pointMember)
  have contextBound := nonweak_sparse_count_le_context_good path acyclic regular
    D T ctx epsilon links layers no44 code ⟨point, pointMember⟩ uniform
  rcases le_total k
      (T.goodCount (q1217_actual_tally_splittingData (q1217PhysicalStateData D point) T)) with
    large | small
  · left
    have occupied : k ≤ q1217SparseWitnessCount code := by
      simpa only [min_eq_left large] using coverage.1
    exact occupied.trans contextBound
  · right
    have captured : T.goodCount
        (q1217_actual_tally_splittingData (q1217PhysicalStateData D point) T) ≤
        q1217SparseWitnessCount code := by
      simpa only [min_eq_right small] using coverage.1
    exact nonweak_actual_initial_charge_le path acyclic regular gain D T ctx epsilon links layers
      no44 code point pointMember uniform captured

end
end Boltzmann.HardSphere
