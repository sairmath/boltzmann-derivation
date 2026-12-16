module

public import Boltzmann.Estimates.Prop1217ActualSparseStoppingCoverage
public import Boltzmann.Estimates.Prop1217ActualUniformWitnessGood
public import Boltzmann.Estimates.Prop1217ActualRefinementChargeSurvival
public import Boltzmann.Estimates.Prop1217ActualInheritedLinkReader

/-!
# Corrected initial charges on the same actual sparse cell

An unfilled actual sparse code covers every old-good step at the physical
point, with one witness valid throughout its cell. A marked Three/Four
step is corrected-good at its own component-list index without a new
physical witness. Map the union of these steps and raw 33A steps into
the SAME initial charged positions once, so overlapping charges are
counted only once. No tally, cell, refinement or profile is selected here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- One literal-position injection serves both metadata readers. The switch
changes only the input initial-link relation, never the sparse code or cell. -/
private theorem corrected_initial_charge_injection
    {data : MoleculeData} {d : ℕ}
    (path : data.incidence.LinePathWellFormed)
    (acyclic : data.incidence.ParentAcyclic) (regular : data.incidence.IsRegular)
    (gain : InitialGainSet data) (D : data.incidence.SplittingData d)
    (T : data.incidence.proposition1217Tally) (ctx : GoodnessContext d data.incidence)
    (epsilon : ctx.epsilon = D.eps)
    (links : ∀ p q : data.incidence.Port,
      D.initialLink (data.incidence.portEdge p) (data.incidence.portEdge q) →
      LinksEdges ctx.links (data.incidence.portEdge p) (data.incidence.portEdge q))
    (layers : ∀ n : data.incidence.Atom, D.layer n = (ctx.layers.atomLayer n).val)
    (shapes : ∀ sa ∈ T.steps,
      data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (k : ℕ) (index : Fin (q1217ActualSparseWitnessSplitting D T k).numCases)
    (unfilled : q1217SparseWitnessCount
      ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) < k)
    (point : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (pointMember : point ∈ ctx.restriction)
    (cell : ∀ z ∈ ctx.restriction, (q1217ActualSparseWitnessSplitting D T k).Part index z)
    (useInherited : Bool) :
    T.steps.countP (fun sa => decide
      (InitialGainGoodness.Piece.IsGood gain
        (q1217_actual_tally_splittingData (q1217PhysicalStateData
          (if useInherited then q1217_inherited_link_splittingData D ctx.links else D) point) T) sa.1 sa.2 ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ≤
      (q1217ActualRefinementChargedPositions gain ctx
        ⟨q1217TallyComponents T, ctx.restriction⟩).card := by
  let base := if useInherited then q1217_inherited_link_splittingData D ctx.links else D
  let nativeD := q1217_actual_tally_splittingData (q1217PhysicalStateData base point) T
  let correctedCharged := T.steps.toFinset.filter fun sa =>
    InitialGainGoodness.Piece.IsGood gain nativeD sa.1 sa.2 ∨
      data.incidence.PieceIsThirtyThreeA sa.1 sa.2
  let indices := q1217ActualRefinementChargedPositions gain ctx
    ⟨q1217TallyComponents T, ctx.restriction⟩
  have sameContext :
      ({ ctx with restriction := ctx.restriction } : GoodnessContext d data.incidence) = ctx := by
    cases ctx
    rfl
  have selected := (q1217_actual_sparse_witness_unfilled_cell_coverage
    D T k index unfilled point (cell point pointMember)).2
  have rawComponent {i : ℕ} {sa : Finset data.incidence.Atom × Finset data.incidence.Atom}
      (member : sa ∈ T.steps) (atIndex : T.steps[i]? = some sa)
      (good : data.incidence.IsGoodPiece sa.1 sa.2
        (q1217_actual_tally_splittingData (q1217PhysicalStateData D point) T)) :
      ctx.IsGood ((q1217TallyComponents T).take i)
        ((CutComponent.remainderOf data.incidence sa.1).piece sa.2) := by
    obtain ⟨slot, chosenStep, witness, chosen, same⟩ := selected sa member good
    have harmless := p1218_lower_finish_noExceptional (shapes sa member)
    have uniform : ∀ z ∈ ctx.restriction,
        q1217GoodWitnessValid sa.1 sa.2
          (q1217_actual_tally_splittingData (q1217PhysicalStateData D z) T) witness := by
      intro z inRestriction
      have valid := q1217_actual_sparse_witness_cell_uniform
        D T k index slot chosenStep witness chosen z (cell z inRestriction)
      simpa only [same] using valid
    exact q1217_actual_uniform_witness_good path acyclic regular D T ctx
      epsilon links layers atIndex harmless.1 harmless.2 witness
        ⟨point, pointMember⟩ uniform
  have inheritedComponent {i : ℕ}
      {sa : Finset data.incidence.Atom × Finset data.incidence.Atom}
      (member : sa ∈ T.steps) (atIndex : T.steps[i]? = some sa)
      (good : data.incidence.IsGoodPiece sa.1 sa.2
        (q1217_actual_tally_splittingData
          (q1217PhysicalStateData (q1217_inherited_link_splittingData D ctx.links) point) T)) :
      ctx.IsGood ((q1217TallyComponents T).take i)
        ((CutComponent.remainderOf data.incidence sa.1).piece sa.2) := by
    let inherited := q1217_inherited_link_splittingData D ctx.links
    have inheritedLinks : ∀ p q : data.incidence.Port,
        inherited.initialLink (data.incidence.portEdge p) (data.incidence.portEdge q) →
          LinksEdges ctx.links (data.incidence.portEdge p) (data.incidence.portEdge q) :=
      fun _ _ linked => linked
    rcases good with three | pairA | pairB | pairFortyFour | four
    · obtain ⟨n, singleton, degree, fixed, fixedAt, alternatives⟩ := three
      rcases alternatives with time | velocity | priorPosition | position | link | priorLink
      · exact rawComponent member atIndex
          (Or.inl ⟨n, singleton, degree, fixed, fixedAt, Or.inl time⟩)
      · exact rawComponent member atIndex
          (Or.inl ⟨n, singleton, degree, fixed, fixedAt, Or.inr (Or.inl velocity)⟩)
      · exact rawComponent member atIndex
          (Or.inl ⟨n, singleton, degree, fixed, fixedAt, Or.inr (Or.inr (Or.inl priorPosition))⟩)
      · exact rawComponent member atIndex
          (Or.inl ⟨n, singleton, degree, fixed, fixedAt,
            Or.inr (Or.inr (Or.inr (Or.inl position)))⟩)
      · obtain ⟨left, right, leftAt, rightAt, distinct, serial, linked⟩ := link
        let witness : q1217GoodWitness data.incidence := ⟨0, 4, n, n, n, fixed, left, right⟩
        have uniform : ∀ z ∈ ctx.restriction,
            q1217GoodWitnessValid sa.1 sa.2
              (q1217_actual_tally_splittingData (q1217PhysicalStateData inherited z) T) witness := by
          intro _ _
          exact ⟨singleton, degree, fixedAt, leftAt, rightAt, distinct, serial, linked⟩
        exact Or.inl (q1217_actual_uniform_witness_good_three path acyclic regular
          inherited T ctx epsilon inheritedLinks atIndex witness rfl ⟨point, pointMember⟩ uniform)
      · obtain ⟨left, free, old, right, prior, serial, linked⟩ := priorLink
        let witness : q1217GoodWitness data.incidence := ⟨0, 5, n, old, n, fixed, left, right⟩
        have uniform : ∀ z ∈ ctx.restriction,
            q1217GoodWitnessValid sa.1 sa.2
              (q1217_actual_tally_splittingData (q1217PhysicalStateData inherited z) T) witness := by
          intro _ _
          exact ⟨singleton, degree, fixedAt, free, prior, serial, linked⟩
        exact Or.inl (q1217_actual_uniform_witness_good_three path acyclic regular
          inherited T ctx epsilon inheritedLinks atIndex witness rfl ⟨point, pointMember⟩ uniform)
    · exact rawComponent member atIndex (Or.inr (Or.inl pairA))
    · exact rawComponent member atIndex (Or.inr (Or.inr (Or.inl pairB)))
    · exact rawComponent member atIndex (Or.inr (Or.inr (Or.inr (Or.inl pairFortyFour))))
    · obtain ⟨n, singleton, degree, alternatives⟩ := four
      rcases alternatives with velocity | priorPosition | position | link | priorLink
      · exact rawComponent member atIndex
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, singleton, degree, Or.inl velocity⟩))))
      · exact rawComponent member atIndex
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, singleton, degree, Or.inr (Or.inl priorPosition)⟩))))
      · exact rawComponent member atIndex
          (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨n, singleton, degree, Or.inr (Or.inr (Or.inl position))⟩))))
      · obtain ⟨left, right, leftAt, rightAt, distinct, serial, linked⟩ := link
        let witness : q1217GoodWitness data.incidence := ⟨4, 3, n, n, n, left, left, right⟩
        have uniform : ∀ z ∈ ctx.restriction,
            q1217GoodWitnessValid sa.1 sa.2
              (q1217_actual_tally_splittingData (q1217PhysicalStateData inherited z) T) witness := by
          intro _ _
          exact ⟨singleton, degree, leftAt, rightAt, distinct, serial, linked⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr
          (q1217_actual_uniform_witness_good_four path acyclic regular
            inherited T ctx epsilon inheritedLinks atIndex witness rfl ⟨point, pointMember⟩ uniform))))
      · obtain ⟨left, free, old, right, prior, linked⟩ := priorLink
        let witness : q1217GoodWitness data.incidence := ⟨4, 4, n, old, n, left, left, right⟩
        have uniform : ∀ z ∈ ctx.restriction,
            q1217GoodWitnessValid sa.1 sa.2
              (q1217_actual_tally_splittingData (q1217PhysicalStateData inherited z) T) witness := by
          intro _ _
          exact ⟨singleton, degree, free, prior, linked⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr
          (q1217_actual_uniform_witness_good_four path acyclic regular
            inherited T ctx epsilon inheritedLinks atIndex witness rfl ⟨point, pointMember⟩ uniform))))
  have oldComponent {i : ℕ} {sa : Finset data.incidence.Atom × Finset data.incidence.Atom}
      (member : sa ∈ T.steps) (atIndex : T.steps[i]? = some sa)
      (good : data.incidence.IsGoodPiece sa.1 sa.2 nativeD) :
      ctx.IsGood ((q1217TallyComponents T).take i)
        ((CutComponent.remainderOf data.incidence sa.1).piece sa.2) := by
    cases useInherited with
    | false => exact rawComponent member atIndex good
    | true => exact inheritedComponent member atIndex good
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
          · exact Or.inl (InitialGainGoodness.Component.good_of_old gain ctx
              (oldComponent member (positionAt step) oldGood))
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

/-- The SAME raw sparse cell also charges the inherited-link physical union.
Static link alternatives are support-wide good at their own component index;
all other alternatives use the existing cell-uniform raw witness. -/
theorem q1217_actual_sparse_inherited_corrected_initial_charge_count
    {data : MoleculeData} {d : ℕ}
    (path : data.incidence.LinePathWellFormed)
    (acyclic : data.incidence.ParentAcyclic) (regular : data.incidence.IsRegular)
    (gain : InitialGainSet data) (D : data.incidence.SplittingData d)
    (T : data.incidence.proposition1217Tally) (ctx : GoodnessContext d data.incidence)
    (epsilon : ctx.epsilon = D.eps)
    (links : ∀ p q : data.incidence.Port,
      D.initialLink (data.incidence.portEdge p) (data.incidence.portEdge q) →
      LinksEdges ctx.links (data.incidence.portEdge p) (data.incidence.portEdge q))
    (layers : ∀ n : data.incidence.Atom, D.layer n = (ctx.layers.atomLayer n).val)
    (shapes : ∀ sa ∈ T.steps,
      data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (k : ℕ) (index : Fin (q1217ActualSparseWitnessSplitting D T k).numCases)
    (unfilled : q1217SparseWitnessCount
      ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) < k)
    (point : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (pointMember : point ∈ ctx.restriction)
    (cell : ∀ z ∈ ctx.restriction, (q1217ActualSparseWitnessSplitting D T k).Part index z) :
    T.steps.countP (fun sa => decide
      (InitialGainGoodness.Piece.IsGood gain
        (q1217_actual_tally_splittingData
          (q1217_inherited_link_splittingData (q1217PhysicalStateData D point) ctx.links) T) sa.1 sa.2 ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ≤
      (q1217ActualRefinementChargedPositions gain ctx
        ⟨q1217TallyComponents T, ctx.restriction⟩).card := by
  exact corrected_initial_charge_injection path acyclic regular gain D T ctx epsilon links layers shapes
    k index unfilled point pointMember cell true

/-- Below the actual sparse capacity, the corrected physical good-or-33A
union injects into the initial charged positions of this SAME tally and
support. Old-good steps use the published cell-uniform witness; static
marked Three/Four steps use their own literal component at that index. -/
theorem q1217_actual_sparse_corrected_initial_charge_count
    {data : MoleculeData} {d : ℕ}
    (path : data.incidence.LinePathWellFormed)
    (acyclic : data.incidence.ParentAcyclic) (regular : data.incidence.IsRegular)
    (gain : InitialGainSet data) (D : data.incidence.SplittingData d)
    (T : data.incidence.proposition1217Tally) (ctx : GoodnessContext d data.incidence)
    (epsilon : ctx.epsilon = D.eps)
    (links : ∀ p q : data.incidence.Port,
      D.initialLink (data.incidence.portEdge p) (data.incidence.portEdge q) →
      LinksEdges ctx.links (data.incidence.portEdge p) (data.incidence.portEdge q))
    (layers : ∀ n : data.incidence.Atom, D.layer n = (ctx.layers.atomLayer n).val)
    (shapes : ∀ sa ∈ T.steps,
      data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (k : ℕ) (index : Fin (q1217ActualSparseWitnessSplitting D T k).numCases)
    (unfilled : q1217SparseWitnessCount
      ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) < k)
    (point : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (pointMember : point ∈ ctx.restriction)
    (cell : ∀ z ∈ ctx.restriction, (q1217ActualSparseWitnessSplitting D T k).Part index z) :
    T.steps.countP (fun sa => decide
      (InitialGainGoodness.Piece.IsGood gain
        (q1217_actual_tally_splittingData (q1217PhysicalStateData D point) T) sa.1 sa.2 ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ≤
      (q1217ActualRefinementChargedPositions gain ctx
        ⟨q1217TallyComponents T, ctx.restriction⟩).card := by
  exact corrected_initial_charge_injection path acyclic regular gain D T ctx epsilon links layers shapes
    k index unfilled point pointMember cell false

end
end Boltzmann.HardSphere
