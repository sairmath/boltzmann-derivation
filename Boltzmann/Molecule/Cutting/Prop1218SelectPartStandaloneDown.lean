module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeDegree
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputNoTwo
public import Boltzmann.Molecule.Cutting.Prop122DownOne
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeFreeCutDown
public import Boltzmann.Molecule.Definition83GeneralCutOutputRegular

/-!
# Counted DOWN on the actual standalone SELECT output

The original canonical SELECT part supplies the no-bottom-fixed-end and
degree regime on its literal second standalone free output. Its initial
remaining set is the whole actual atom carrier. Existing native DOWN then
produces a counted terminating execution and preserves its invariants at
every reachable state. No native initial-state certificate is requested.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem standalone_output_owner (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) :
    let F := generalCutOutputData data wf A side
    let atoms := generalCutOutputAtomEquiv data wf A side
    let ports := generalCutOutputPortEquiv data wf A side
    ∀ p : F.incidence.Port,
      data.incidence.portAtom (ports p).val = (atoms (F.incidence.portAtom p)).val := by
  let R := generalCutOutputRealization data wf A side
  change ∀ p : (generalCutOutputData data wf A side).incidence.Port,
    (R.portEquiv.symm p).atom.val =
      (R.atomEquiv.symm ((generalCutOutputData data wf A side).incidence.portAtom p)).val
  intro p
  apply congrArg Subtype.val
  apply R.atomEquiv.injective
  rw [← R.portAtom_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The canonical SELECT source produces counted native DOWN on each
actual second standalone free part, terminating with empty remainder. -/
theorem p1218_selectPart_standalone_countedRun
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    {U : data.incidence.proposition1217UD}
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond U)
    {Y : Finset data.incidence.Atom} {family : Finset (Finset data.incidence.Atom)} {n : ℕ}
    (output : data.incidence.proposition1218StageThreeSelectOutput U Y family n)
    {A : Finset data.incidence.Atom} (part : A ∈ family) :
    let F := generalCutOutputData data wf U.stateᶜ false
    let wfF := generalCutOutputData_wellFormed data wf U.stateᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    let st0 : DownState G.incidence := ⟨Finset.univ, ∅, ∅⟩
    (∀ a : G.incidence.Atom, G.incidence.degreeIn Finset.univ a = 3 ∨
      G.incidence.degreeIn Finset.univ a = 4) ∧
    ∃ (fin : DownState G.incidence) (t f p : ℕ),
      G.incidence.DownCountedRun st0 fin t f p ∧ G.incidence.DownTrace st0 fin f ∧
      fin.remaining = ∅ ∧
      (∀ st : DownState G.incidence, G.incidence.DownReaches st0 st →
        G.incidence.DownInvariant st ∧ G.incidence.MonoDownProperty st) ∧
      (∀ (st next : DownState G.incidence) (B : Finset G.incidence.Atom),
        G.incidence.DownReaches st0 st → G.incidence.DownStep st B next → B.Nonempty →
          G.incidence.PieceIsElementary st.remaining B ∧
          ¬ G.incidence.PieceIsFortyFour st.remaining B ∧
          ¬ G.incidence.PieceIsThirtyThreeB st.remaining B) := by
  classical
  let M := data.incidence
  let F := generalCutOutputData data wf U.stateᶜ false
  let wfF := generalCutOutputData_wellFormed data wf U.stateᶜ false
  let atomsF := generalCutOutputAtomEquiv data wf U.stateᶜ false
  let portsF := generalCutOutputPortEquiv data wf U.stateᶜ false
  let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
  let G := generalCutOutputData F wfF T true
  let wfG := generalCutOutputData_wellFormed F wfF T true
  let atomsG := generalCutOutputAtomEquiv F wfF T true
  let portsG := generalCutOutputPortEquiv F wfF T true
  let st0 : DownState G.incidence := ⟨Finset.univ, ∅, ∅⟩
  have unionLower : family.biUnion id ⊆ U.lower := by
    obtain ⟨_, _, _, _, _, _, _, _, contained, _, _, _⟩ := output
    exact contained.trans (p1218_componentHull_subset U.state U.lower
      (M.proposition1218StageTwoZ U.state U.lower Y ∪ Y))
  have partLower : A ⊆ U.lower := by
    intro a member
    exact unionLower (Finset.mem_biUnion.mpr ⟨A, part, member⟩)
  have inside : A ⊆ U.state := partLower.trans (proposition1217_lower_subset_state U)
  obtain ⟨atoms, ports, decode, kind, owner, form, sameC, _, _⟩ :=
    p1218_stageFour_second_free_port_correspondence data wf regular U.state A inside
  have ownerF := standalone_output_owner data wf U.stateᶜ false
  have ownerG := standalone_output_owner F wfF T true
  have literalOwner (p : G.incidence.Port) :
      M.portAtom (portsF (portsG p).val).val = (atoms (G.incidence.portAtom p)).val :=
    (ownerF (portsG p).val).trans
      ((congrArg (fun a => (atomsF a).val) (ownerG p)).trans (decode _).symm)
  have noBottom : G.incidence.NoCBottomFixedEndIn Finset.univ Finset.univ := by
    intro p _ pKind pSide fixed
    have literalKind : M.atomKind (M.portAtom (portsF (portsG p).val).val) = .C := by
      rw [literalOwner, ← kind (G.incidence.portAtom p)]
      exact pKind
    have originalKind : M.atomKind (M.portAtom (ports p).val) = .C := by
      rw [owner, ← kind (G.incidence.portAtom p)]
      exact pKind
    have originalSide : M.portSide (ports p).val = .bottom :=
      (sameC p literalKind).2.symm.trans pSide
    have nativeFixed : G.incidence.edgeForm (G.incidence.portEdge p) = .nonemptyEnd .fixed :=
      (G.incidence.portForm_univ p).symm.trans fixed
    have pieceFixed : M.piecePortForm U.state A (ports p).val = .nonemptyEnd .fixed :=
      (CutComponent.piece_remainderOf_portForm M wf.linePathWellFormed wf.parentAcyclic
        regular U.state A (ports p).property).symm.trans ((form p).symm.trans nativeFixed)
    have member : (ports p).val ∈ M.fixedPiecePortsAt U.state A (atoms (G.incidence.portAtom p)).val :=
      (M.mem_fixedPiecePortsAt _ _ _ _).mpr ⟨owner p, pieceFixed⟩
    rw [M.fixedPiecePortsAt_eq wf.linePathWellFormed regular
      (atoms (G.incidence.portAtom p)).property] at member
    have originalFixed := ((M.mem_fixedPortsIn _ _ _).mp member).2
    exact canonical.2.2 (ports p).val (partLower (ports p).property)
      originalKind originalSide originalFixed
  have degrees : ∀ a : G.incidence.Atom, G.incidence.degreeIn Finset.univ a = 3 ∨
      G.incidence.degreeIn Finset.univ a = 4 := by
    intro a
    have exactDegree : G.incidence.degreeIn Finset.univ a =
        M.degreeIn U.state (atomsF (atomsG a).val).val :=
      p1218_stageFour_second_free_degree data wf regular U.state A inside a
    have originalMember : (atomsF (atomsG a).val).val ∈ A := by
      have selected : (atomsG a).val ∈ T := by simpa using (atomsG a).property
      exact (Finset.mem_filter.mp selected).2
    have lower := proposition1218_lower_degree_three_le_of_canonical wf.linePathWellFormed
      wf.parentAcyclic regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
      canonical (partLower originalMember)
    change 3 ≤ M.degreeIn U.state (atomsF (atomsG a).val).val at lower
    have total := M.degreeIn_add_card_fixedPortsIn wf.atomsHaveTwoTopPorts
      wf.atomsHaveTwoBottomPorts U.state (atomsF (atomsG a).val).val
    rw [exactDegree]
    omega
  have regularF : F.incidence.IsRegular :=
    generalCutOutputData_isRegular data wf U.stateᶜ regular false
  have regularG : G.incidence.IsRegular := generalCutOutputData_isRegular F wfF T regularF true
  have noTwoF : F.incidence.NoTwoOvSegments :=
    p1218_actual_output_noTwoOvSegments data wf noTwo U.stateᶜ false
  have noTwoG : G.incidence.NoTwoOvSegments :=
    p1218_actual_output_noTwoOvSegments F wfF noTwoF T true
  have invariant : G.incidence.DownInvariant st0 := by
    refine ⟨by simp [st0], Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro a anchor
    simp [st0] at anchor
  have mono : G.incidence.MonoDownProperty st0 := by
    constructor
    · intro p member
      simp [st0] at member
    · intro p _ pKind pSide fixed
      exact noBottom p (Finset.mem_univ _) pKind pSide fixed
  obtain ⟨fin, t, f, p, run, empty⟩ :=
    G.incidence.downExists_countedRun wfG.linePathWellFormed wfG.parentAcyclic regularG
      wfG.atomsHaveTwoTopPorts wfG.atomsHaveTwoBottomPorts st0 invariant mono
  have allStates : ∀ st : DownState G.incidence, G.incidence.DownReaches st0 st →
      G.incidence.DownInvariant st ∧ G.incidence.MonoDownProperty st := by
    intro st reach
    exact G.incidence.monoDownProperty_downReaches wfG.linePathWellFormed wfG.parentAcyclic
      regularG wfG.atomsHaveTwoTopPorts wfG.atomsHaveTwoBottomPorts reach invariant mono
  refine ⟨degrees, fin, t, f, p, run,
    G.incidence.downTrace_of_countedRun wfG.linePathWellFormed regularG run,
    empty, allStates, ?_⟩
  intro st next B reach step nonempty
  obtain ⟨inv, mon⟩ := allStates st reach
  exact ⟨G.incidence.d122a_downStep_pieceIsElementary wfG.linePathWellFormed wfG.parentAcyclic
      regularG wfG.atomsHaveTwoTopPorts wfG.atomsHaveTwoBottomPorts noTwoG step inv mon nonempty,
    G.incidence.d122a_downStep_not_pieceIsFortyFour wfG.linePathWellFormed wfG.parentAcyclic
      regularG wfG.atomsHaveTwoTopPorts wfG.atomsHaveTwoBottomPorts noTwoG step inv mon nonempty,
    G.incidence.d122a_downStep_not_pieceIsThirtyThreeB wfG.linePathWellFormed wfG.parentAcyclic
      regularG wfG.atomsHaveTwoTopPorts wfG.atomsHaveTwoBottomPorts noTwoG step inv mon nonempty⟩

end Boltzmann.Molecule.RawIncidence
