module

public import Boltzmann.Estimates.Prop1217ActualUpForestSegmentTally
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedRunReplay
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedUDGeometry
public import Boltzmann.Molecule.Cutting.Prop1218StageFourActualFixedUp

/-!
# The actual retained fixed forest runs UP and decodes on its original source

The actual fixed output is constructed from the displayed current carrier.
Its forest and no-top condition are derived from that original carrier.
One UP trace supplies the complete native tally and first-segment shapes;
literal replay yields the original complete tally with unchanged Four cost.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Construct and replay UP on the same actual retained forest, preserving
its exact cut list and original full-component Four budget. The first-cut
shape belongs to this execution, not to a separately chosen tally. -/
theorem q1217_actual_fixed_forest_up_replay
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed) (S : Finset data.incidence.Atom)
    (forest : data.incidence.IsForestIn hbond S)
    (sourceNoTop : data.incidence.NoCTopFixedEndIn S S) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    ∃ (steps : List (UpState fixed.incidence × Finset fixed.incidence.Atom))
        (fin : UpState fixed.incidence) (nativeT : fixed.incidence.proposition1217Tally)
        (T : data.incidence.proposition1217Tally),
      fixed.incidence.ToyUpRun fixed.incidence.initialUpState steps fin ∧ fin.remaining = ∅ ∧
      nativeT.start = Finset.univ ∧ nativeT.steps = fixed.incidence.proposition1218UpCutSteps steps ∧
      nativeT.thirtyThreeBCount = 0 ∧ nativeT.fortyFourCount = 0 ∧
      T.start = S ∧ T.steps = nativeT.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
      T.fourCount = nativeT.fourCount ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      T.fourCount ≤ (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
          data.incidence.degreeIn Finset.univ a = 4) ∧
          data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ sa ∈ nativeT.steps, ∀ e : fixed.incidence.BottomEnd,
        fixed.incidence.edgeForm e.val ≠ .emptyEnd →
        (∀ p : fixed.incidence.Port, fixed.incidence.SameMaximalOvSegment e.val (fixed.incidence.portEdge p) →
          fixed.incidence.edgeForm (fixed.incidence.portEdge p) ≠ .nonemptyEnd .fixed) →
        fixed.incidence.SegmentIntact sa.1 e.val → (sa.2 ∩ fixed.incidence.segmentAtoms e.val).Nonempty →
        fixed.incidence.PieceIsThree sa.1 sa.2 ∨ fixed.incidence.PieceIsFour sa.1 sa.2 ∨
          fixed.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
  intro fixed atoms decode
  let M := data.incidence
  let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
  let ports := generalCutOutputPortEquiv data wf Sᶜ false
  have regularFixed := generalCutOutputData_isRegular data wf Sᶜ regular false
  have noTwoFixed := p1218_actual_output_noTwoOvSegments data wf noTwo Sᶜ false
  have selected (a : fixed.incidence.Atom) : decode a ∈ S := by simpa using (atoms a).property
  have whole : (Finset.univ.filter (fun a : fixed.incidence.Atom => decode a ∈ S)) = Finset.univ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, selected]
  have nativeForest : fixed.incidence.IsForestIn wfFixed.linePathWellFormed.bondOrientation Finset.univ := by
    have inherited := p1218_actual_fixed_forest data wf regular hbond S S forest
    change fixed.incidence.IsForestIn wfFixed.linePathWellFormed.bondOrientation
      (Finset.univ.filter (fun a => decode a ∈ S)) at inherited
    rwa [whole] at inherited
  obtain ⟨corr, owner, form, sameC, _, _, _, _⟩ :=
    p1218_stageFour_fixed_state_port_correspondence data wf regular S
  obtain ⟨kind, literalOwner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  have nativeNoTop : fixed.incidence.NoCTopFixedEnd := by
    intro p pKind pSide isFixed
    have literalKind : M.atomKind (M.portAtom (ports p).val) = .C := by
      rw [literalOwner, ← kind]
      exact pKind
    have originalKind : M.atomKind (M.portAtom (corr p).val) = .C := by
      rw [owner, ← kind]
      exact pKind
    have originalSide : M.portSide (corr p).val = .top := (sameC p literalKind).2.symm.trans pSide
    exact sourceNoTop (corr p).val (corr p).property originalKind originalSide ((form p).symm.trans isFixed)
  obtain ⟨steps, fin, nativeT, trace, terminal, start, recorded, noB, no44, nativeBound, firstShapes⟩ :=
    q1217_exists_up_forest_segment_tally wfFixed.linePathWellFormed wfFixed.parentAcyclic regularFixed
      wfFixed.atomsHaveTwoTopPorts wfFixed.atomsHaveTwoBottomPorts noTwoFixed
      wfFixed.linePathWellFormed.bondOrientation nativeForest nativeNoTop
  have excluded := proposition1218_upRun_tally_noExceptional wfFixed.linePathWellFormed
    wfFixed.parentAcyclic regularFixed wfFixed.atomsHaveTwoTopPorts wfFixed.atomsHaveTwoBottomPorts
    noTwoFixed trace fixed.incidence.p1210_upInvariant_initialUpState
    (fixed.incidence.monoProperty_initialUpState nativeNoTop) recorded
  have nativeShapes : ∀ sa ∈ nativeT.steps,
      fixed.incidence.PieceIsTwo sa.1 sa.2 ∨ fixed.incidence.PieceIsThree sa.1 sa.2 ∨
        fixed.incidence.PieceIsFour sa.1 sa.2 ∨ fixed.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases nativeT.elementary sa member with two | three | four | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      by_contra notA
      exact (excluded sa member).1 ⟨pair, notA⟩
    · exact False.elim ((excluded sa member).2 bad)
  obtain ⟨R, rStart, rEnd, rSteps, rFour, rShapes⟩ :=
    p1218_actual_fixed_run_original_run data wf regular S nativeT.toproposition1217Run start nativeShapes
  have nativeEmpty : nativeT.remaining = ∅ := nativeT.complete
  have complete : R.remaining = ∅ := by rw [rEnd, nativeEmpty, Finset.image_empty]
  let T : M.proposition1217Tally := { toproposition1217Run := R, complete := complete }
  have rNoB : T.thirtyThreeBCount = 0 := by
    change R.steps.countP (fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simp only [decide_eq_true_eq]
    exact (p1218_lower_finish_noExceptional (rShapes sa member)).1
  have rNo44 : T.fortyFourCount = 0 := by
    change R.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simp only [decide_eq_true_eq]
    exact (p1218_lower_finish_noExceptional (rShapes sa member)).2
  refine ⟨steps, fin, nativeT, T, trace, terminal, start, recorded, noB, no44,
    rStart, rSteps, rFour, rNoB, rNo44, ?_, rShapes, firstShapes⟩
  exact rFour.le.trans (nativeBound.trans (p1218_actual_fixed_full_components_card_le data wf regular S))

end Boltzmann.HardSphere
