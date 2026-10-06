module

public import Boltzmann.Estimates.Prop97ActualHalfNoneInitialChargeDensity
public import Boltzmann.Estimates.Prop1217ActualUniformWitnessGood
public import Boltzmann.Estimates.Prop1217ActualSparseContextGoodCount
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafFreeRefinementInputsSourceClauses

/-!
# SAME-tally initial charges on every actual half sparse cell

An empty initial restriction still pays the upstream inherited physical
count: its singleton witness context restricts to the empty context. A
nonempty raw cell either uses the existing underfilled physical readback
or its actual filled uniform witnesses. No final restriction is assumed
nonempty, and no tally, sparse code, refiner or program is selected here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem sourceData_link_iff (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (first second : data.incidence.BottomEnd) :
    (q97ActualFreeSparseSourceData data D).initialLink first.val second.val ↔
      Sym2.mk first second ∈ data.links.linkPairFinset := by
  constructor
  · rintro ⟨a, b, sameA, sameB, linked⟩
    have aEq : a = first := Subtype.ext sameA
    have bEq : b = second := Subtype.ext sameB
    simpa only [aEq, bEq] using linked
  · intro linked
    exact ⟨first, second, rfl, rfl, linked⟩

private theorem actual_free_metadata
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (A : Finset (word.target leaf.1).incidence.Atom) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let sourceD := q97ActualFreeSparseSourceData source.molecule.data originalD
    let nativeD := q1218_actual_prefix_splittingData (word.trace leaf.1) sourceD
    let freeD := p1218_actual_output_splittingData N wf A true nativeD
    F.incidence.IsRegular ∧ freeD.eps = epsilon ∧
      (∀ p q : F.incidence.Port,
        freeD.initialLink (F.incidence.portEdge p) (F.incidence.portEdge q) →
          LinksEdges F.links (F.incidence.portEdge p) (F.incidence.portEdge q)) ∧
      (∀ atom : F.incidence.Atom,
        freeD.layer atom = (F.layers.atomLayer atom).val) := by
  intro N wf F sourceD nativeD freeD
  have full : N.IsFull := (word.trace leaf.1).target_isFull input.full
  have regular : N.incidence.IsRegular := N.incidence.isRegular_of_isFull full
  refine ⟨generalCutOutputData_isRegular N wf A regular true, ?_, ?_, ?_⟩
  · change originalD.eps = epsilon
    exact originalEpsilon
  · have nativeLinks : ∀ e f : N.incidence.Edge, nativeD.initialLink e f →
        ∃ first second : N.incidence.BottomEnd, first.val = e ∧ second.val = f ∧
          Sym2.mk first second ∈ N.links.linkPairFinset := by
      rintro e f ⟨first, second, firstAt, secondAt, linked⟩
      refine ⟨first, second, firstAt, secondAt, ?_⟩
      apply (q1218_actual_prefix_splittingData_originalLinks (word.trace leaf.1) sourceD
        (sourceData_link_iff source.molecule.data originalD) first second).mp
      exact ⟨first, second, rfl, rfl, linked⟩
    intro p q linked
    exact q1217_actual_output_linksEdges N wf A true nativeD nativeLinks _ _ linked
  · have nativeLayers : ∀ atom : N.incidence.Atom,
        nativeD.layer atom = (N.layers.atomLayer atom).val := by
      intro atom
      change (source.molecule.data.layers.atomLayer
        ((word.trace leaf.1).retainedAtomEmbedding atom)).val = (N.layers.atomLayer atom).val
      obtain ⟨bounds, read⟩ := (word.trace leaf.1).atomLayer_retainedAtomEmbedding
      simpa only [AtomLayer.val_cast] using (congrArg Subtype.val (read atom)).symm
    exact q1217_actual_output_layer_reader N wf A true nativeD nativeLayers

private theorem empty_physical_count_le_charged
    {data : MoleculeData} {d : ℕ} (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (gain : InitialGainSet data)
    (D : data.incidence.SplittingData d) (epsilon : ℝ) (epsilonRead : D.eps = epsilon)
    (layers : ∀ atom : data.incidence.Atom, D.layer atom = (data.layers.atomLayer atom).val)
    (T : data.incidence.proposition1217Tally)
    (shapes : ∀ sa ∈ T.steps,
      data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (point : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let ctx : GoodnessContext d data.incidence := ⟨epsilon, ∅, data.links, data.layers⟩
    let actual := q1217_actual_tally_splittingData
      (q1217_inherited_link_splittingData (q1217PhysicalStateData D point) data.links) T
    T.steps.countP (fun sa => decide
      (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ≤
      (q1217ActualRefinementChargedPositions gain ctx
        ⟨q1217TallyComponents T, ∅⟩).card := by
  intro ctx nativeD
  have path := wf.linePathWellFormed
  have acyclic := wf.parentAcyclic
  let correctedCharged := T.steps.toFinset.filter fun sa =>
    InitialGainGoodness.Piece.IsGood gain nativeD sa.1 sa.2 ∨
      data.incidence.PieceIsThirtyThreeA sa.1 sa.2
  let indices := q1217ActualRefinementChargedPositions gain ctx
    ⟨q1217TallyComponents T, ctx.restriction⟩
  have sameContext :
      ({ ctx with restriction := ctx.restriction } : GoodnessContext d data.incidence) = ctx := by
    cases ctx
    rfl
  have oldComponent {i : ℕ} {sa : Finset data.incidence.Atom × Finset data.incidence.Atom}
      (member : sa ∈ T.steps) (atIndex : T.steps[i]? = some sa)
      (good : data.incidence.IsGoodPiece sa.1 sa.2 nativeD) :
      InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take i)
        ((CutComponent.remainderOf data.incidence sa.1).piece sa.2) := by
    let inherited := q1217_inherited_link_splittingData D data.links
    let singletonCtx : GoodnessContext d data.incidence :=
      ⟨epsilon, {point}, data.links, data.layers⟩
    obtain ⟨witness, valid⟩ := q1217_good_exists_witness sa.1 sa.2 nativeD good
    have uniform : ∀ z ∈ singletonCtx.restriction,
        q1217GoodWitnessValid sa.1 sa.2
          (q1217_actual_tally_splittingData (q1217PhysicalStateData inherited z) T) witness := by
      intro z memberZ
      have same : z = point := Set.mem_singleton_iff.mp memberZ
      subst z
      change q1217GoodWitnessValid sa.1 sa.2 nativeD witness
      exact valid
    have harmless := p1218_lower_finish_noExceptional (shapes sa member)
    have singletonGood := q1217_actual_uniform_witness_good wf.linePathWellFormed
      wf.parentAcyclic regular inherited T singletonCtx epsilonRead.symm
      (fun _ _ linked => linked) layers atIndex harmless.1 harmless.2 witness
      ⟨point, Set.mem_singleton point⟩ uniform
    have corrected := InitialGainGoodness.Component.good_of_old gain singletonCtx singletonGood
    exact q1217_actual_corrected_good_restrict (Set.empty_subset _) gain corrected
  have hasIndex (step : correctedCharged) :
      ∃ j : ℕ, j < T.steps.length ∧ T.steps[j]? = some step.val := by
    have member : step.val ∈ T.steps :=
      List.mem_toFinset.mp (Finset.mem_filter.mp step.property).1
    obtain ⟨j, bound, value⟩ := List.mem_iff_getElem.mp member
    exact ⟨j, bound, by rw [List.getElem?_eq_getElem bound, value]⟩
  choose position positionBound positionAt using hasIndex
  have inIndices (step : correctedCharged) : position step ∈ indices := by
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
      · rw [sameContext]
        rcases (Finset.mem_filter.mp step.property).2 with good | pairA
        · rcases good with oldGood | ⟨shape, marked⟩
          · exact Or.inl (oldComponent member (positionAt step) oldGood)
          · apply Or.inl
            apply Or.inr
            refine ⟨?_, ?_⟩
            · rcases shape with three | four
              · exact Or.inl ((CutComponent.piece_remainderOf_isThree_iff
                  data.incidence path acyclic regular sa.1 sa.2).mpr three)
              · exact Or.inr ((CutComponent.piece_remainderOf_isFour_iff
                  data.incidence path acyclic regular sa.1 sa.2).mpr four)
            · exact marked
        · exact Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff
            data.incidence path acyclic regular sa.1 sa.2).mpr pairA)
  let embedding : correctedCharged → indices := fun step => ⟨position step, inIndices step⟩
  have injective : Function.Injective embedding := by
    intro first second same
    have samePosition : position first = position second := congrArg Subtype.val same
    have firstAt := positionAt first
    rw [samePosition] at firstAt
    exact Subtype.ext (Option.some.inj (firstAt.symm.trans (positionAt second)))
  have bound := Fintype.card_le_of_injective embedding injective
  have finiteBound : correctedCharged.card ≤ indices.card := by
    simpa only [Fintype.card_coe] using bound
  have rawCard : correctedCharged.card = T.steps.countP (fun sa => decide
      (InitialGainGoodness.Piece.IsGood gain nativeD sa.1 sa.2 ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) := by
    have same : correctedCharged = (T.steps.filter (fun sa => decide
        (InitialGainGoodness.Piece.IsGood gain nativeD sa.1 sa.2 ∨
          data.incidence.PieceIsThirtyThreeA sa.1 sa.2))).toFinset := by
      ext sa
      simp only [correctedCharged, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq]
    rw [same, List.toFinset_card_of_nodup
      (T.toproposition1217Run.steps_nodup.filter (fun sa => decide
        (InitialGainGoodness.Piece.IsGood gain nativeD sa.1 sa.2 ∨
          data.incidence.PieceIsThirtyThreeA sa.1 sa.2))), ← List.countP_eq_length_filter]
  rw [rawCard] at finiteBound
  exact finiteBound

private theorem old_context_good_le_charged
    {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (mol : data.incidence.CutMolecule) :
    ctx.goodCount mol ≤
      (q1217ActualRefinementChargedPositions gain ctx ⟨mol, ctx.restriction⟩).card := by
  have subset : ctx.goodIndices mol ⊆
      q1217ActualRefinementChargedPositions gain ctx ⟨mol, ctx.restriction⟩ := by
    intro i member
    obtain ⟨inRange, X, atX, good⟩ := Finset.mem_filter.mp member
    apply Finset.mem_filter.mpr
    refine ⟨inRange, X, atX, Or.inl ?_⟩
    exact q1217_actual_corrected_good_restrict (Set.Subset.refl _) gain
      (InitialGainGoodness.Component.good_of_old gain ctx good)
  exact (ctx.goodCount_eq_card_goodIndices mol).trans_le (Finset.card_le_card subset)

/-- Empty initial support pays the SAME inherited physical density using
an arbitrary actual original full-chart datum, without a support witness. -/
theorem actual_half_none_empty_initial_charge_density
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (A : Finset (word.target leaf.1).incidence.Atom)
    (T : (generalCutOutputData (word.target leaf.1)
      (word.trace leaf.1).target_wellFormed A true).incidence.proposition1217Tally)
    (shapes : ∀ sa ∈ T.steps,
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsTwo sa.1 sa.2 ∨
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsThree sa.1 sa.2 ∨
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsFour sa.1 sa.2 ∨
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsThirtyThreeA sa.1 sa.2) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let _wfF := generalCutOutputData_wellFormed N wf A true
    let sourceD := q97ActualFreeSparseSourceData source.molecule.data originalD
    let nativeD := q1218_actual_prefix_splittingData (word.trace leaf.1) sourceD
    let _freeD := p1218_actual_output_splittingData N wf A true nativeD
    let gain := q1217ActualOutputGain N wf A (inheritedGain word leaf) true
    let ctx : GoodnessContext d F.incidence := ⟨epsilon, ∅, F.links, F.layers⟩
    ∀ b : ℝ,
      (∀ D : N.incidence.SplittingData d,
        let outputD := p1218_actual_output_splittingData N wf A true D
        let inherited := q1217_inherited_link_splittingData outputD F.links
        let actual := q1217_actual_tally_splittingData inherited T
        b ≤ (T.steps.countP (fun sa => decide
          (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
            F.incidence.PieceIsThirtyThreeA sa.1 sa.2)) : ℝ)) →
      b ≤ ((q1217ActualRefinementChargedPositions gain ctx
        ⟨q1217TallyComponents T, ∅⟩).card : ℝ) := by
  intro N wf F wfF sourceD nativeD freeD gain ctx b density
  obtain ⟨regularF, epsilonRead, _links, layers⟩ :=
    actual_free_metadata input word leaf originalD originalEpsilon A
  let originalZero : Definition73RealAssociatedVariables d source.molecule.data.incidence := 0
  let originalAll := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    input.full originalZero
  let point := q1217ActualOutputState N wf A true d
    ((word.trace leaf.1).stateTransport originalAll)
  let testedD := q1218_actual_prefix_splittingData (word.trace leaf.1)
    (q1217PhysicalStateData sourceD originalAll)
  have evaluated : p1218_actual_output_splittingData N wf A true testedD =
      q1217PhysicalStateData freeD point :=
    q1217_actual_prefix_output_physical_state_data (word.trace leaf.1) A true sourceD originalAll
  have densityAt := density testedD
  rw [evaluated] at densityAt
  have charged := empty_physical_count_le_charged wfF regularF gain freeD epsilon
    epsilonRead layers T shapes point
  exact densityAt.trans (by exact_mod_cast charged)

/-- The actual initial charge lower bound holds on every SAME raw sparse
cell, including an empty initial cell and a filled cell whose final CF
restriction is empty. Nonemptiness and score bounds are derived internally. -/
theorem actual_half_none_initial_charge_density_all_sparse_cells
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (A : Finset (word.target leaf.1).incidence.Atom) (k : ℕ)
    (T : (generalCutOutputData (word.target leaf.1)
      (word.trace leaf.1).target_wellFormed A true).incidence.proposition1217Tally)
    (shapes : ∀ sa ∈ T.steps,
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsTwo sa.1 sa.2 ∨
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsThree sa.1 sa.2 ∨
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsFour sa.1 sa.2 ∨
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsThirtyThreeA sa.1 sa.2) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let _wfF := generalCutOutputData_wellFormed N wf A true
    let sourceD := q97ActualFreeSparseSourceData source.molecule.data originalD
    let nativeD := q1218_actual_prefix_splittingData (word.trace leaf.1) sourceD
    let freeD := p1218_actual_output_splittingData N wf A true nativeD
    let gain := q1217ActualOutputGain N wf A (inheritedGain word leaf) true
    let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input word leaf)
    let R : Set (Definition94Variables d F.incidence) :=
      (q1217ActualOutputState N wf A true d ∘ (word.trace leaf.1).stateTransport) '' originalBase
    let splitting := q1217ActualSparseWitnessSplitting freeD T k
    let cell := fun index : Fin splitting.numCases => R ∩ {state | splitting.Part index state}
    let ctx := fun index : Fin splitting.numCases =>
      (⟨epsilon, cell index, F.links, F.layers⟩ : GoodnessContext d F.incidence)
    ∀ b : ℝ,
      (∀ D : N.incidence.SplittingData d,
        let outputD := p1218_actual_output_splittingData N wf A true D
        let inherited := q1217_inherited_link_splittingData outputD F.links
        let actual := q1217_actual_tally_splittingData inherited T
        b ≤ (T.steps.countP (fun sa => decide
          (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
            F.incidence.PieceIsThirtyThreeA sa.1 sa.2)) : ℝ)) →
      ∀ index : Fin splitting.numCases,
        min b (k : ℝ) ≤ ((q1217ActualRefinementChargedPositions gain (ctx index)
          ⟨q1217TallyComponents T, cell index⟩).card : ℝ) := by
  intro N wf F wfF sourceD nativeD freeD gain originalBase R splitting cell ctx b density index
  obtain ⟨regularF, epsilonRead, links, layers⟩ :=
    actual_free_metadata input word leaf originalD originalEpsilon A
  by_cases present : (cell index).Nonempty
  · obtain ⟨point, member⟩ := present
    let code := (Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index
    by_cases unfilled : q1217SparseWitnessCount code < k
    · have lower := actual_half_none_initial_charge_density_at_sparse_threshold
        input word leaf originalD originalEpsilon A k T shapes b density index unfilled point member
      exact (min_le_left _ _).trans lower
    · have upper := (q1217_actual_sparse_witness_part_coverage freeD T k index point member.2).2
      have filled : q1217SparseWitnessCount code = k := by
        change q1217SparseWitnessCount code ≤ k at upper
        omega
      have uniform : ∀ z ∈ cell index, q1217SparseWitnessAdmissible freeD T code z :=
        fun z belongs => q1217_actual_sparse_witness_part_admissible freeD T k index z belongs.2
      have oldGood := q1217_actual_sparse_count_le_context_good wfF.linePathWellFormed
        wfF.parentAcyclic regularF freeD T (ctx index) epsilonRead.symm links layers shapes code
        ⟨point, member⟩ uniform
      rw [filled] at oldGood
      have charged := old_context_good_le_charged gain (ctx index) (q1217TallyComponents T)
      have bound : k ≤ (q1217ActualRefinementChargedPositions gain (ctx index)
          ⟨q1217TallyComponents T, cell index⟩).card := oldGood.trans charged
      exact (min_le_right _ _).trans (by exact_mod_cast bound)
  · have empty : cell index = ∅ := Set.not_nonempty_iff_eq_empty.mp present
    have lower := actual_half_none_empty_initial_charge_density input word leaf
      originalD originalEpsilon A T shapes b density
    have same : (ctx index) = (⟨epsilon, ∅, F.links, F.layers⟩ : GoodnessContext d F.incidence) := by
      change (⟨epsilon, cell index, F.links, F.layers⟩ : GoodnessContext d F.incidence) = _
      rw [empty]
    have bound : b ≤ ((q1217ActualRefinementChargedPositions gain (ctx index)
        ⟨q1217TallyComponents T, cell index⟩).card : ℝ) := by
      rw [same, empty]
      exact lower
    exact (min_le_left _ _).trans bound

end
end Boltzmann.HardSphere.Proposition97Qualified
