module

public import Boltzmann.Estimates.Prop1217SourceChoiceThreeActualFree
public import Boltzmann.Estimates.Prop1217OriginalPrimitivePairComponent
public import Boltzmann.Estimates.Prop1217ActualFreePhysicalSegmentConstant
public import Boltzmann.Estimates.Prop1217ActualTallyShapeContext
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpShapes

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem up_components {M : RawIncidence} (T : M.proposition1217Tally)
    (steps : List (UpState M × Finset M.Atom))
    (recorded : T.steps = M.proposition1218UpCutSteps steps) :
    q1217TallyComponents T = M.upRunPieces steps := by
  rw [q1217TallyComponents, recorded]
  clear recorded T
  induction steps with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨st, A⟩ := entry
      by_cases empty : A = ∅
      · subst A
        rw [p1218_upCutSteps_cons_empty, upRunPieces, ite_eq_left rfl]
        exact ih
      · rw [p1218_upCutSteps_cons_nonempty st empty rest, List.map_cons,
          upRunPieces, ite_eq_right empty, ih]

/-- The actual free output of an original restricted-layer component
runs Choice3 with the original physical pair evidence. Its contextual gain,
Four cost and rank identity refer to the very same complete tally. -/
theorem q1217_original_component_choice_three_tally
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (full : data.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (layer : AtomLayer data.layers.bounds)
    (component : data.incidence.BondComponent (data.layers.atomsAt layer))
    {d : ℕ} (D : data.incidence.SplittingData d) (agree : D.AgreesOnSegments) :
    let A := data.incidence.componentOfClass (data.layers.atomsAt layer) component
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData data wf A true D
    let point : Definition94Variables d F.incidence :=
      ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, {point}, F.links, F.layers⟩
    let sourcePoint : Definition94Variables d data.incidence := ((fun e => (D.x e, D.v e)), D.t)
    ∀ (family : Finset (F.incidence.Atom × F.incidence.Atom)),
      (∀ pr ∈ family,
        data.incidence.definition124IsStronglyDegenerate data.layers D (decode pr.1) (decode pr.2) ∧
        data.incidence.PrimitivePair data.layers (decode pr.1) (decode pr.2) ∧
        (GoodnessContext.mk D.eps {sourcePoint} data.links data.layers :
          GoodnessContext d data.incidence).ChoiceThreePortPair (decode pr.1) (decode pr.2)) →
      (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) →
      ∃ (steps : List (UpState F.incidence × Finset F.incidence.Atom))
        (fin : UpState F.incidence) (T : F.incidence.proposition1217Tally),
        F.incidence.ToyUpRun F.incidence.initialUpState steps fin ∧ fin.remaining = ∅ ∧
        T.start = Finset.univ ∧ T.steps = F.incidence.proposition1218UpCutSteps steps ∧
        q1217TallyComponents T = F.incidence.upRunPieces steps ∧
        (OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
          (F.incidence.upRunCuts steps) 0).Legal (baseState F.incidence {point}) ∧
        ((OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
          (F.incidence.upRunCuts steps) 0).run (baseState F.incidence {point})).molecule =
            q1217TallyComponents T ∧
        ctx.OnlyGoodNormalBad (q1217TallyComponents T) ∧
        T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
        T.fourCount = F.incidence.toyUpCount F.incidence.PieceIsFour steps ∧
        T.fourCount ≤ 1 ∧ GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount ∧
        family.card ≤ ctx.goodCount (q1217TallyComponents T) +
          2 * (F.incidence.toyUpCount F.incidence.PieceIsTwo steps +
            F.incidence.toyUpCount F.incidence.PieceIsThirtyThree steps + T.fourCount) ∧
        (T.fourCount : ℤ) -
          ((F.incidence.toyUpCount F.incidence.PieceIsTwo steps : ℤ) +
            (F.incidence.toyUpCount F.incidence.PieceIsThirtyThree steps : ℤ)) =
          ((Finset.univ : Finset F.incidence.Atom).card : ℤ) - (F.incidence.bondCount : ℤ) := by
  intro A F atoms decode nativeD point ctx sourcePoint family evidence disjoint
  obtain ⟨nonempty, convex, connected⟩ := q1217_original_layer_component_geometry data wf layer component
  let wfF := generalCutOutputData_wellFormed data wf A true
  have regF := generalCutOutputData_isRegular data wf A regular true
  have fullF := ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf A full
  have noTwoF := p1218_actual_output_noTwoOvSegments data wf noTwo A true
  have noTop : F.incidence.NoCTopFixedEnd := fun p _ _ =>
    (F.incidence.isFull_iff_no_fixedEnd).mp fullF (F.incidence.portEdge p)
  have wholeNonempty : (Finset.univ : Finset F.incidence.Atom).Nonempty := by
    obtain ⟨a, member⟩ := nonempty
    exact ⟨atoms.symm ⟨a, by simpa using member⟩, Finset.mem_univ _⟩
  have certificates : ∀ pr ∈ family, ctx.ChoiceThreePortPair pr.1 pr.2 := by
    intro pr member
    obtain ⟨strong, primitive, certificate⟩ := evidence pr member
    exact q1217_source_choice_three_actual_free data wf regular full A convex D
      pr.1 pr.2 strong primitive certificate
  obtain ⟨steps, fin, trace, terminal, legal, output, _elementary, count, fourBound,
      _contextFourBound, rank⟩ := F.incidence.prop125_choice3_ports wfF.linePathWellFormed
        wfF.parentAcyclic regF wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts noTwoF
        fullF noTop connected wholeNonempty nativeD.eps {point}
        (q1217_actual_free_physical_segment_constant data wf A D agree) F.links F.layers family
        certificates disjoint
  have invariant := F.incidence.toyUp_initial_invariant
  have mono := F.incidence.monoProperty_initialUpState noTop
  obtain ⟨T, start, recorded, four, _good⟩ := proposition1218_upRun_exists_tally
    wfF.linePathWellFormed wfF.parentAcyclic regF wfF.atomsHaveTwoTopPorts
    wfF.atomsHaveTwoBottomPorts noTwoF trace invariant mono terminal
  have components := up_components T steps recorded
  have exclusions := proposition1218_upRun_tally_noExceptional wfF.linePathWellFormed
    wfF.parentAcyclic regF wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts
    noTwoF trace invariant mono recorded
  have shapes : ∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
      F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
      F.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases T.elementary sa member with two | three | four | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      by_contra notA
      exact (exclusions sa member).1 ⟨pair, notA⟩
    · exact ((exclusions sa member).2 bad).elim
  obtain ⟨noB, no44⟩ := q1217_actual_tally_allowed_shape_counts T shapes
  refine ⟨steps, fin, T, trace, terminal, start, recorded, components, legal,
    output.trans components.symm,
    q1217_actual_tally_only_good_normal_bad wfF.linePathWellFormed wfF.parentAcyclic regF T ctx shapes,
    noB, no44, four, four.trans_le fourBound,
    q1217_actual_tally_context_four_count wfF.linePathWellFormed wfF.parentAcyclic regF T, ?_, ?_⟩
  · rw [components, four]
    exact count
  · rw [four]
    exact rank

end Boltzmann.HardSphere
