module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFixedUp
public import Boltzmann.Molecule.Cutting.Prop1218StageFourActualFixedDown
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpShapes

/-!
# Stage 4 UP on the actual standalone fixed output

A full subset with a unique outgoing boundary bond supplies the native
no-top condition on its actual fixed output. One terminating UP execution
produces the complete tally with its exact ordered cuts and counters. The
actual free complement is strictly smaller and remains separately available.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- A nonempty original subset with the source no-top condition produces
a complete tally on its actual fixed output. The tally records the same
native UP cuts and counters, charged to original full components inside A. -/
theorem p1218_actual_fixed_up_tally_of_noTop
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {A : Finset data.incidence.Atom}
    (nonempty : A.Nonempty) (sourceNoTop : data.incidence.NoCTopFixedEndIn A A) :
    let fixed := generalCutOutputData data wf Aᶜ false
    let free := generalCutOutputData data wf Aᶜ true
    let st0 : UpState fixed.incidence := ⟨Finset.univ, ∅, ∅⟩
    Fintype.card free.incidence.Atom = Aᶜ.card ∧
      Fintype.card free.incidence.Atom < Fintype.card data.incidence.Atom ∧
    ∃ (steps : List (UpState fixed.incidence × Finset fixed.incidence.Atom))
        (fin : UpState fixed.incidence) (tally : fixed.incidence.proposition1217Tally),
      fixed.incidence.ToyUpRun st0 steps fin ∧ fin.remaining = ∅ ∧
      tally.start = Finset.univ ∧ tally.steps = fixed.incidence.proposition1218UpCutSteps steps ∧
      tally.fourCount = fixed.incidence.toyUpCount fixed.incidence.PieceIsFour steps ∧
      tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
      tally.fourCount ≤ (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
          data.incidence.degreeIn Finset.univ a = 4) ∧
        data.incidence.toyBondComponentAtoms Finset.univ c ⊆ A)).card ∧
      ∀ (d : ℕ) (D : fixed.incidence.SplittingData d),
        tally.goodCount D =
          fixed.incidence.toyUpCount (fun S B => fixed.incidence.IsGoodPiece S B D) steps := by
  classical
  let M := data.incidence
  let fixed := generalCutOutputData data wf Aᶜ false
  let wfFixed := generalCutOutputData_wellFormed data wf Aᶜ false
  let ports := generalCutOutputPortEquiv data wf Aᶜ false
  let st0 : UpState fixed.incidence := ⟨Finset.univ, ∅, ∅⟩
  obtain ⟨corr, owner, form, sameC, _, _, _, _⟩ :=
    p1218_stageFour_fixed_state_port_correspondence data wf regular A
  obtain ⟨kind, literalOwner, _, _, _⟩ :=
    p1218_actual_output_literal_decoders data wf Aᶜ false
  have noTop : fixed.incidence.NoCTopFixedEndIn Finset.univ Finset.univ := by
    intro p _ pKind pSide isFixed
    have literalKind : M.atomKind (M.portAtom (ports p).val) = .C := by
      rw [literalOwner, ← kind]
      exact pKind
    have originalKind : M.atomKind (M.portAtom (corr p).val) = .C := by
      rw [owner, ← kind]
      exact pKind
    have originalSide : M.portSide (corr p).val = .top :=
      (sameC p literalKind).2.symm.trans pSide
    have nativeFixed : fixed.incidence.edgeForm (fixed.incidence.portEdge p) =
        .nonemptyEnd .fixed := (fixed.incidence.portForm_univ p).symm.trans isFixed
    have originalFixed : M.portForm A (corr p).val = .nonemptyEnd .fixed :=
      (form p).symm.trans nativeFixed
    exact sourceNoTop (corr p).val (corr p).property originalKind originalSide originalFixed
  have regularFixed : fixed.incidence.IsRegular :=
    generalCutOutputData_isRegular data wf Aᶜ regular false
  have noTwoFixed : fixed.incidence.NoTwoOvSegments :=
    p1218_actual_output_noTwoOvSegments data wf noTwo Aᶜ false
  have invariant : fixed.incidence.UpInvariant st0 :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun a equal => False.elim ((Finset.singleton_ne_empty a) equal.symm)⟩
  have mono : fixed.incidence.MonoProperty st0 := by
    constructor
    · intro p member
      simp only [st0, Finset.empty_sdiff, Finset.notMem_empty] at member
    · simpa only [st0, Finset.empty_sdiff, Finset.sdiff_empty] using noTop
  obtain ⟨fin, reach, empty⟩ :=
    fixed.incidence.exists_terminal_upRun wfFixed.parentAcyclic st0 invariant
  obtain ⟨steps, trace⟩ := fixed.incidence.toyUpRun_of_upReaches reach
  obtain ⟨tally, start, recorded, four, good⟩ := proposition1218_upRun_exists_tally
    wfFixed.linePathWellFormed wfFixed.parentAcyclic regularFixed wfFixed.atomsHaveTwoTopPorts
    wfFixed.atomsHaveTwoBottomPorts noTwoFixed trace invariant mono empty
  obtain ⟨no33B, no44⟩ := proposition1218_upRun_tally_exceptionalCounts_eq_zero
    wfFixed.linePathWellFormed wfFixed.parentAcyclic regularFixed wfFixed.atomsHaveTwoTopPorts
    wfFixed.atomsHaveTwoBottomPorts noTwoFixed trace invariant mono recorded
  have nativeBound := fixed.incidence.toyUpTrace_count_le_full_components
    wfFixed.linePathWellFormed wfFixed.parentAcyclic regularFixed wfFixed.atomsHaveTwoTopPorts
    wfFixed.atomsHaveTwoBottomPorts trace.upTrace invariant mono
  have bound : tally.fourCount ≤ (Finset.univ.filter (fun c : M.BondComponent Finset.univ =>
      (∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4) ∧
      M.toyBondComponentAtoms Finset.univ c ⊆ A)).card := by
    rw [four]
    apply le_trans ?_ (p1218_actual_fixed_full_components_card_le data wf regular A)
    simpa only [st0, Finset.subset_univ, and_true] using nativeBound
  obtain ⟨card, shrink⟩ := p1218_fixedCut_free_remainder_card data wf A nonempty
  exact ⟨card, shrink, steps, fin, tally, trace, empty, start, recorded, four, no33B, no44, bound, good⟩

/-- The outgoing Stage 4 source produces the same complete native UP tally
and original full-component charge as the source no-top producer. -/
theorem p1218_stageFour_actual_fixed_up_tally_four_bound
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    {A : Finset data.incidence.Atom}
    (full : data.incidence.r106IsFullIn Finset.univ A)
    {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    (outgoing : hbond.parentAtom e ∈ A) :
    let fixed := generalCutOutputData data wf Aᶜ false
    let free := generalCutOutputData data wf Aᶜ true
    let st0 : UpState fixed.incidence := ⟨Finset.univ, ∅, ∅⟩
    Fintype.card free.incidence.Atom = Aᶜ.card ∧
      Fintype.card free.incidence.Atom < Fintype.card data.incidence.Atom ∧
    ∃ (steps : List (UpState fixed.incidence × Finset fixed.incidence.Atom))
        (fin : UpState fixed.incidence) (tally : fixed.incidence.proposition1217Tally),
      fixed.incidence.ToyUpRun st0 steps fin ∧ fin.remaining = ∅ ∧
      tally.start = Finset.univ ∧ tally.steps = fixed.incidence.proposition1218UpCutSteps steps ∧
      tally.fourCount = fixed.incidence.toyUpCount fixed.incidence.PieceIsFour steps ∧
      tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
      tally.fourCount ≤ (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
          data.incidence.degreeIn Finset.univ a = 4) ∧
        data.incidence.toyBondComponentAtoms Finset.univ c ⊆ A)).card ∧
      ∀ (d : ℕ) (D : fixed.incidence.SplittingData d),
        tally.goodCount D =
          fixed.incidence.toyUpCount (fun S B => fixed.incidence.IsGoodPiece S B D) steps := by
  obtain ⟨nonempty, _, sourceNoTop⟩ := p1218_stageFour_outgoing_noTop
    wf.linePathWellFormed wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
    (Finset.subset_univ A) full boundary outgoing
  exact p1218_actual_fixed_up_tally_of_noTop data wf regular noTwo nonempty sourceNoTop

/-- The original Stage 4 outgoing producer, retaining its public interface. -/
theorem p1218_stageFour_actual_fixed_up_tally
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    {A : Finset data.incidence.Atom}
    (full : data.incidence.r106IsFullIn Finset.univ A)
    {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    (outgoing : hbond.parentAtom e ∈ A) :
    let fixed := generalCutOutputData data wf Aᶜ false
    let free := generalCutOutputData data wf Aᶜ true
    let st0 : UpState fixed.incidence := ⟨Finset.univ, ∅, ∅⟩
    Fintype.card free.incidence.Atom = Aᶜ.card ∧
      Fintype.card free.incidence.Atom < Fintype.card data.incidence.Atom ∧
    ∃ (steps : List (UpState fixed.incidence × Finset fixed.incidence.Atom))
        (fin : UpState fixed.incidence) (tally : fixed.incidence.proposition1217Tally),
      fixed.incidence.ToyUpRun st0 steps fin ∧ fin.remaining = ∅ ∧
      tally.start = Finset.univ ∧ tally.steps = fixed.incidence.proposition1218UpCutSteps steps ∧
      tally.fourCount = fixed.incidence.toyUpCount fixed.incidence.PieceIsFour steps ∧
      tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
      ∀ (d : ℕ) (D : fixed.incidence.SplittingData d),
        tally.goodCount D =
          fixed.incidence.toyUpCount (fun S B => fixed.incidence.IsGoodPiece S B D) steps := by
  classical
  obtain ⟨card, shrink, steps, fin, tally, trace, empty, start, recorded, four, no33B, no44, _, good⟩ :=
    p1218_stageFour_actual_fixed_up_tally_four_bound data wf regular noTwo full boundary outgoing
  exact ⟨card, shrink, steps, fin, tally, trace, empty, start, recorded, four, no33B, no44, good⟩

end Boltzmann.Molecule.RawIncidence
