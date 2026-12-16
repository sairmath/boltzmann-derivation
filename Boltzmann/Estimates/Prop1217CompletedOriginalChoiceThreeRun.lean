module

public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceThreeNumeric
public import Boltzmann.Estimates.Prop1217ActualFreeChoiceThreeContextReflection
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeTallyReplay

/-!
# Original component Run from the same completed Choice3 tally

The original physical pair fiber generates the actual free tally. Replay
that tally's literal step list on its original input, upgrade every pair to
its actual ThirtyThreeA shape, and reflect its contextual good witnesses
to the same original physical point. The original family is bounded by
this Run's contextual good count with the unchanged Gamma loss. Both raw
and component normal classifications are produced for SELECT assembly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The actual completed component and original pair fiber produce one
literal original Run with its exact Four cost, normal shapes and contextual
credit. The native operation witness belongs to the same generating tally. -/
theorem q1217_completed_original_component_choice_three_run
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (chosen : Finset (AtomLayer M.data.layers.bounds)) (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (layer : AtomLayer M.data.layers.bounds) (present : layer ∈ chosen)
    (component : N.data.incidence.BondComponent
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d) (agree : D.AgreesOnSegments) :
    let A := N.data.incidence.componentOfClass
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)) component
    let F := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let point : Definition94Variables d F.incidence :=
      ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
    let nativeCtx : GoodnessContext d F.incidence := ⟨nativeD.eps, {point}, F.links, F.layers⟩
    let sourcePoint : Definition94Variables d N.data.incidence := ((fun e => (D.x e, D.v e)), D.t)
    let sourceCtx : GoodnessContext d N.data.incidence :=
      ⟨D.eps, {sourcePoint}, N.data.links, N.data.layers⟩
    ∀ family : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
      (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A) →
      (∀ pr ∈ family,
        N.data.incidence.definition124IsStronglyDegenerate N.data.layers D pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
        sourceCtx.ChoiceThreePortPair pr.1 pr.2) →
      (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) →
      ∃ (T : F.incidence.proposition1217Tally) (R : N.data.incidence.proposition1217Run),
        T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
        T.fourCount ≤ 1 ∧ GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount ∧
        R.start = Finset.univ ∧ R.remaining = Finset.univ \ A ∧
        R.steps = T.steps.map
          (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ∧
        R.fourCount = T.fourCount ∧ R.fourCount ≤ 1 ∧
        (∀ sa ∈ R.steps, sa.2 ⊆ A) ∧
        (∀ sa ∈ R.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
          N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
          N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ sa ∈ R.steps,
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsTwo ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThree ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsFour ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThirtyThreeA) ∧
        nativeCtx.goodCount (q1217TallyComponents T) ≤
          sourceCtx.goodCount (R.steps.map (fun sa =>
            (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) ∧
        family.card ≤ sourceCtx.goodCount (R.steps.map (fun sa =>
          (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) +
            2 * parameters.recollisionCap + 2 ∧
        (let tree := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let branch := OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let state : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
           ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), {point}⟩
         tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
           branch.run state = ⟨q1217TallyComponents T, {point}⟩) := by
  classical
  intro A F atoms decode nativeD point nativeCtx sourcePoint sourceCtx family inside evidence apart
  obtain ⟨T, start, noB, no44, fourBound, contextFour, count, operation⟩ :=
    q1217_completed_original_component_choice_three_numeric M N member chosen trace completed
      layer present component regular full noTwo D agree family inside evidence apart
  let wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have regF := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  have nativeShapes : ∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
      F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
      F.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases T.elementary sa member with two | three | four | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      by_contra notA
      exact (List.countP_eq_zero.mp noB sa member) (decide_eq_true ⟨pair, notA⟩)
    · exact ((List.countP_eq_zero.mp no44 sa member) (decide_eq_true bad)).elim
  have coarseShapes : ∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
      F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
      F.incidence.PieceIsThirtyThree sa.1 sa.2 := by
    intro sa member
    rcases nativeShapes sa member with two | three | four | pairA
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · exact Or.inr (Or.inr (Or.inr pairA.1))
  obtain ⟨R, rStart, rEnd, recorded, rFour, _coarseOriginalShapes, cuts⟩ :=
    p1218_actual_free_tally_original_run N.data N.wellFormed regular A T start coarseShapes
  let original := N.data.incidence
  let sourceState := fun V : Finset F.incidence.Atom => Finset.univ \ (A \ V.image decode)
  have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
  have nativeState (V : Finset F.incidence.Atom) :
      (Finset.univ.filter (fun a : F.incidence.Atom => decode a ∉ A \ V.image decode)) = V := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected,
      true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have degree (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (a : F.incidence.Atom) (member : a ∈ sa.2) :
      original.pieceDegree (sourceState sa.1) (sa.2.image decode) (decode a) =
        F.incidence.pieceDegree sa.1 sa.2 a := by
    rw [original.pieceDegree_eq_degreeIn N.wellFormed.linePathWellFormed regular
        (Finset.mem_image.mpr ⟨a, member, rfl⟩),
      F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF member]
    have read := p1218_actual_free_output_degree_sdiff N.data N.wellFormed A
      (A \ sa.1.image decode) Finset.sdiff_subset a
    rw [nativeState sa.1] at read
    exact read.symm
  have originalShapes : ∀ sa ∈ R.steps, original.PieceIsTwo sa.1 sa.2 ∨
      original.PieceIsThree sa.1 sa.2 ∨ original.PieceIsFour sa.1 sa.2 ∨
      original.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rw [recorded] at member
    obtain ⟨old, nativeMember, rfl⟩ := List.mem_map.mp member
    rcases nativeShapes old nativeMember with two | three | four | pairA
    · obtain ⟨a, singleton, atTwo⟩ := two
      have member : a ∈ old.2 := by rw [singleton]; simp
      have survives : decode a ∉ A \ old.1.image decode := by
        intro removed
        exact (Finset.mem_sdiff.mp removed).2
          (Finset.mem_image.mpr ⟨a, T.piece_subset old nativeMember member, rfl⟩)
      have nativeAt : F.incidence.PieceIsTwoAt old.1 {a} a := by
        simpa only [singleton] using atTwo
      have read := p1218_actual_free_twoAt N.data N.wellFormed regular A
        (A \ old.1.image decode) Finset.sdiff_subset a survives
      rw [nativeState old.1] at read
      apply Or.inl
      refine ⟨decode a, ?_, ?_⟩
      · change old.2.image decode = {decode a}
        rw [singleton, Finset.image_singleton]
      · simpa only [singleton, Finset.image_singleton] using read nativeAt
    · obtain ⟨a, singleton, value⟩ := three
      have member : a ∈ old.2 := by rw [singleton]; simp
      apply Or.inr ∘ Or.inl
      refine ⟨decode a, ?_, (degree old a member).trans value⟩
      change old.2.image decode = {decode a}
      rw [singleton, Finset.image_singleton]
    · obtain ⟨a, singleton, value⟩ := four
      have member : a ∈ old.2 := by rw [singleton]; simp
      apply Or.inr ∘ Or.inr ∘ Or.inl
      refine ⟨decode a, ?_, (degree old a member).trans value⟩
      change old.2.image decode = {decode a}
      rw [singleton, Finset.image_singleton]
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      have read := p1218_actual_free_thirtyThreeA N.data N.wellFormed regular A
        (A \ old.1.image decode) Finset.sdiff_subset old.2
      rw [nativeState old.1] at read
      exact read (T.piece_subset old nativeMember) pairA
  have componentShapes : ∀ sa ∈ R.steps,
      ((CutComponent.remainderOf original sa.1).piece sa.2).IsTwo ∨
      ((CutComponent.remainderOf original sa.1).piece sa.2).IsThree ∨
      ((CutComponent.remainderOf original sa.1).piece sa.2).IsFour ∨
      ((CutComponent.remainderOf original sa.1).piece sa.2).IsThirtyThreeA := by
    intro sa member
    rcases originalShapes sa member with two | three | four | pairA
    · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff original
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr two)
    · exact Or.inr (Or.inl ((CutComponent.piece_remainderOf_isThree_iff original
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr three))
    · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff original
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr four)))
    · exact Or.inr (Or.inr (Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff original
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr pairA)))
  obtain ⟨_nonempty, convex, _connected⟩ := q1217_original_layer_component_geometry
    N.data N.wellFormed (AtomLayer.cast trace.bounds_eq layer) component
  have reflected := (q1217_actual_free_choice_three_context_reflection
    N.data N.wellFormed regular A convex D T noB no44).2
  have credit : nativeCtx.goodCount (q1217TallyComponents T) ≤
      sourceCtx.goodCount (R.steps.map (fun sa => (CutComponent.remainderOf original sa.1).piece sa.2)) := by
    simpa only [recorded, List.map_map, Function.comp_def] using reflected
  refine ⟨T, R, start, noB, no44, fourBound, contextFour, rStart, rEnd, recorded,
    rFour, rFour.trans_le fourBound, cuts, originalShapes, componentShapes, credit, ?_, operation⟩
  exact count.trans (Nat.add_le_add_right
    (Nat.add_le_add_right credit (2 * parameters.recollisionCap)) 2)

end Boltzmann.HardSphere
