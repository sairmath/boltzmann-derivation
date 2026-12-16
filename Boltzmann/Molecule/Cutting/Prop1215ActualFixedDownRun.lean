module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourActualFixedDown

/-!
# Actual fixed DOWN block with its original full-component charge

The source no-bottom condition on the selected carrier supplies the native
condition. Construct one counted DOWN execution and serialize that same
execution on the actual fixed output. Its Four cost is charged only to
original whole-state full components contained in the selected carrier.
No unique boundary, fullness of the whole carrier or assumed cost is needed.
This is the actual fixed-side block used in physical Option 1 composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Source no-bottom geometry constructs the actual fixed DOWN tally,
with its counted execution and original full-component budget. -/
theorem q1215_actual_fixed_down_tally_of_noBottom
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (A : Finset data.incidence.Atom)
    (sourceNoBottom : data.incidence.NoCBottomFixedEndIn A A) :
    let fixed := generalCutOutputData data wf Aᶜ false
    let st0 : DownState fixed.incidence := ⟨Finset.univ, ∅, ∅⟩
    ∃ (fin : DownState fixed.incidence) (t f p : ℕ)
        (tally : fixed.incidence.proposition1217Tally),
      fixed.incidence.DownCountedRun st0 fin t f p ∧ fin.remaining = ∅ ∧
      tally.start = Finset.univ ∧ tally.fourCount = f ∧
      tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
      f ≤ (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
          data.incidence.degreeIn Finset.univ a = 4) ∧
        data.incidence.toyBondComponentAtoms Finset.univ c ⊆ A)).card := by
  classical
  let M := data.incidence
  let fixed := generalCutOutputData data wf Aᶜ false
  let wfFixed := generalCutOutputData_wellFormed data wf Aᶜ false
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ false
  let ports := generalCutOutputPortEquiv data wf Aᶜ false
  let st0 : DownState fixed.incidence := ⟨Finset.univ, ∅, ∅⟩
  obtain ⟨corr, owner, form, sameC, _, _, _, _⟩ :=
    p1218_stageFour_fixed_state_port_correspondence data wf regular A
  obtain ⟨kind, literalOwner, _, _, _⟩ :=
    p1218_actual_output_literal_decoders data wf Aᶜ false
  have noBottom : fixed.incidence.NoCBottomFixedEndIn Finset.univ Finset.univ := by
    intro p _ pKind pSide isFixed
    have literalKind : M.atomKind (M.portAtom (ports p).val) = .C := by
      rw [literalOwner, ← kind]
      exact pKind
    have originalKind : M.atomKind (M.portAtom (corr p).val) = .C := by
      rw [owner, ← kind]
      exact pKind
    have originalSide : M.portSide (corr p).val = .bottom :=
      (sameC p literalKind).2.symm.trans pSide
    have nativeFixed : fixed.incidence.edgeForm (fixed.incidence.portEdge p) =
        .nonemptyEnd .fixed := (fixed.incidence.portForm_univ p).symm.trans isFixed
    have originalFixed : M.portForm A (corr p).val = .nonemptyEnd .fixed :=
      (form p).symm.trans nativeFixed
    exact sourceNoBottom (corr p).val (corr p).property originalKind originalSide originalFixed
  have regularFixed : fixed.incidence.IsRegular :=
    generalCutOutputData_isRegular data wf Aᶜ regular false
  have noTwoFixed : fixed.incidence.NoTwoOvSegments :=
    p1218_actual_output_noTwoOvSegments data wf noTwo Aᶜ false
  have invariant : fixed.incidence.DownInvariant st0 := by
    refine ⟨by simp [st0], Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro a anchor
    simp [st0] at anchor
  have mono : fixed.incidence.MonoDownProperty st0 := by
    constructor
    · intro p member
      simp [st0] at member
    · intro p _ pKind pSide isFixed
      exact noBottom p (Finset.mem_univ _) pKind pSide isFixed
  obtain ⟨fin, t, f, p, run, empty⟩ :=
    fixed.incidence.downExists_countedRun wfFixed.linePathWellFormed wfFixed.parentAcyclic
      regularFixed wfFixed.atomsHaveTwoTopPorts wfFixed.atomsHaveTwoBottomPorts st0 invariant mono
  have allStates : ∀ st : DownState fixed.incidence, fixed.incidence.DownReaches st0 st →
      fixed.incidence.DownInvariant st ∧ fixed.incidence.MonoDownProperty st := by
    intro st reach
    exact fixed.incidence.monoDownProperty_downReaches wfFixed.linePathWellFormed
      wfFixed.parentAcyclic regularFixed wfFixed.atomsHaveTwoTopPorts
      wfFixed.atomsHaveTwoBottomPorts reach invariant mono
  have shapes : ∀ (st next : DownState fixed.incidence) (B : Finset fixed.incidence.Atom),
      fixed.incidence.DownReaches st0 st → fixed.incidence.DownStep st B next → B.Nonempty →
        fixed.incidence.PieceIsElementary st.remaining B ∧
        ¬ fixed.incidence.PieceIsFortyFour st.remaining B ∧
        ¬ fixed.incidence.PieceIsThirtyThreeB st.remaining B := by
    intro st next B reach step nonempty
    obtain ⟨inv, mon⟩ := allStates st reach
    exact ⟨fixed.incidence.d122a_downStep_pieceIsElementary wfFixed.linePathWellFormed
        wfFixed.parentAcyclic regularFixed wfFixed.atomsHaveTwoTopPorts
        wfFixed.atomsHaveTwoBottomPorts noTwoFixed step inv mon nonempty,
      fixed.incidence.d122a_downStep_not_pieceIsFortyFour wfFixed.linePathWellFormed
        wfFixed.parentAcyclic regularFixed wfFixed.atomsHaveTwoTopPorts
        wfFixed.atomsHaveTwoBottomPorts noTwoFixed step inv mon nonempty,
      fixed.incidence.d122a_downStep_not_pieceIsThirtyThreeB wfFixed.linePathWellFormed
        wfFixed.parentAcyclic regularFixed wfFixed.atomsHaveTwoTopPorts
        wfFixed.atomsHaveTwoBottomPorts noTwoFixed step inv mon nonempty⟩
  have trace := fixed.incidence.downTrace_of_countedRun wfFixed.linePathWellFormed regularFixed run
  obtain ⟨R, start, finish, count, excluded⟩ := p1218_downTrace_elementary_run st0
    (fun st reach => (allStates st reach).1) shapes trace Relation.ReflTransGen.refl
  let tally : fixed.incidence.proposition1217Tally :=
    { toproposition1217Run := R
      complete := finish.trans empty }
  have nativeBound := fixed.incidence.p1218_downTrace_count_le_full_components
    wfFixed.linePathWellFormed wfFixed.parentAcyclic regularFixed wfFixed.atomsHaveTwoTopPorts
    wfFixed.atomsHaveTwoBottomPorts trace invariant mono
  have bound : f ≤ (Finset.univ.filter (fun c : M.BondComponent Finset.univ =>
      (∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4) ∧
      M.toyBondComponentAtoms Finset.univ c ⊆ A)).card := by
    apply le_trans ?_ (p1218_actual_fixed_full_components_card_le data wf regular A)
    simpa only [st0, Finset.subset_univ, and_true] using nativeBound
  refine ⟨fin, t, f, p, tally, run, empty, start, count, ?_, ?_, bound⟩
  · change R.steps.countP (fun sa => decide (fixed.incidence.PieceIsThirtyThreeB sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excluded sa member).2
  · change R.steps.countP (fun sa => decide (fixed.incidence.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excluded sa member).1

end Boltzmann.Molecule.RawIncidence
