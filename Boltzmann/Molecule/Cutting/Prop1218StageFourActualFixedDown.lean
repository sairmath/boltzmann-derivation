module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFixedDown
public import Boltzmann.Molecule.Cutting.Prop1218SelectPartStandaloneTally
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedFullComponents
public import Boltzmann.Molecule.Cutting.Prop1218DownFullComponents

/-!
# Stage 4 DOWN on the actual standalone fixed output

The unique incoming boundary bond and fullness supply the initial native
DOWN conditions. The resulting tally serializes that same counted execution
on the constructed fixed output. The constructed free complement has its
literal atom cardinality and is strictly smaller than the source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Cutting a nonempty set as fixed leaves a strictly smaller actual free
output; its atoms are exactly the original complementary atoms. -/
theorem p1218_fixedCut_free_remainder_card
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (nonempty : A.Nonempty) :
    let free := generalCutOutputData data wf Aᶜ true
    Fintype.card free.incidence.Atom = Aᶜ.card ∧
      Fintype.card free.incidence.Atom < Fintype.card data.incidence.Atom := by
  classical
  let free := generalCutOutputData data wf Aᶜ true
  let atoms : free.incidence.Atom ≃ {a : data.incidence.Atom // a ∈ Aᶜ} :=
    (generalCutOutputAtomEquiv data wf Aᶜ true).trans
      (Equiv.subtypeEquivRight (fun a => by simp))
  have count : Fintype.card free.incidence.Atom = Aᶜ.card :=
    (Fintype.card_congr atoms).trans (Fintype.card_coe _)
  refine ⟨count, ?_⟩
  rw [count, Finset.card_compl]
  have positive := Finset.card_pos.mpr nonempty
  have bounded := Finset.card_le_univ A
  omega

/-- Fullness and a unique incoming boundary bond produce DOWN and a complete
elementary tally on the actual fixed output, with the exact native Four
counter and no ThirtyThreeB or FortyFour pieces. The other actual output
is the strictly smaller free complement for the next Stage 4 step. -/
theorem p1218_stageFour_actual_fixed_down_tally_four_bound
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    {A : Finset data.incidence.Atom}
    (full : data.incidence.r106IsFullIn Finset.univ A)
    {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    (incoming : hbond.childAtom e ∈ A) :
    let fixed := generalCutOutputData data wf Aᶜ false
    let free := generalCutOutputData data wf Aᶜ true
    let st0 : DownState fixed.incidence := ⟨Finset.univ, ∅, ∅⟩
    Fintype.card free.incidence.Atom = Aᶜ.card ∧
      Fintype.card free.incidence.Atom < Fintype.card data.incidence.Atom ∧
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
  obtain ⟨nonempty, _, sourceNoBottom⟩ := p1218_stageFour_incoming_noBottom
    wf.linePathWellFormed wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
    (Finset.subset_univ A) full boundary incoming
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
  obtain ⟨card, shrink⟩ := p1218_fixedCut_free_remainder_card data wf A nonempty
  refine ⟨card, shrink, fin, t, f, p, tally, run, empty, start, count, ?_, ?_, bound⟩
  · change R.steps.countP (fun sa => decide (fixed.incidence.PieceIsThirtyThreeB sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excluded sa member).2
  · change R.steps.countP (fun sa => decide (fixed.incidence.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excluded sa member).1

/-- The original Stage 4 incoming producer, retaining its public interface. -/
theorem p1218_stageFour_actual_fixed_down_tally
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    {A : Finset data.incidence.Atom}
    (full : data.incidence.r106IsFullIn Finset.univ A)
    {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    (incoming : hbond.childAtom e ∈ A) :
    let fixed := generalCutOutputData data wf Aᶜ false
    let free := generalCutOutputData data wf Aᶜ true
    let st0 : DownState fixed.incidence := ⟨Finset.univ, ∅, ∅⟩
    Fintype.card free.incidence.Atom = Aᶜ.card ∧
      Fintype.card free.incidence.Atom < Fintype.card data.incidence.Atom ∧
    ∃ (fin : DownState fixed.incidence) (t f p : ℕ)
        (tally : fixed.incidence.proposition1217Tally),
      fixed.incidence.DownCountedRun st0 fin t f p ∧ fin.remaining = ∅ ∧
      tally.start = Finset.univ ∧ tally.fourCount = f ∧
      tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 := by
  classical
  obtain ⟨card, shrink, fin, t, f, p, tally, run, empty, start, count, no33B, no44, _⟩ :=
    p1218_stageFour_actual_fixed_down_tally_four_bound data wf regular noTwo full boundary incoming
  exact ⟨card, shrink, fin, t, f, p, tally, run, empty, start, count, no33B, no44⟩

end Boltzmann.Molecule.RawIncidence
