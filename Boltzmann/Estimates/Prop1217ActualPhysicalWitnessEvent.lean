module

public import Boltzmann.Estimates.Prop1217ActualOutputStateMeasurability
public import Boltzmann.Estimates.Prop1217ActualWitnessPorts
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePorts
public import Boltzmann.Molecule.Definition814GeneralCutRegularKernelReconstruction
public import Boltzmann.Molecule.ComponentRestrictionContactCovariance
public import Boltzmann.Molecule.Definition812GeneralCutOutputFactors

/-!
# Original physical witness coordinates on the actual retained piece

Construct the original retained-piece port correspondence together with
its physical phase law. Broken O serial exchanges preserve the full phase
on the SAME original regular-contact state. Both cuts use their actual
output readers; no target alignment or phase equality is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors
open OvSegment OvSegment.GeneralCutRaw OvSegment.GeneralCutLinePath
open OvSegment.GeneralCutPhaseReader OvSegment.GeneralCutRegularContactSupport
open OvSegment.GeneralCutOriginalFactors OvSegment.GeneralCutRegularKernelReconstruction

noncomputable section

private theorem output_phase_port (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (contact : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (port : (generalCutOutputData data wf selection side).incidence.Port) :
    (q1217ActualOutputState data wf selection side d state).1
      ((generalCutOutputData data wf selection side).incidence.portEdge port) =
      state.1 (data.incidence.portEdge (generalCutOutputPortEquiv data wf selection side port).val) := by
  let R := generalCutOutputRealization data wf selection side
  have incident : (generalCutOutputData data wf selection side).incidence.portEdge port =
      R.edgeEquiv (R.portEquiv.symm port).edge := by
    simpa only [Equiv.apply_symm_apply] using R.portEdge_map (R.portEquiv.symm port)
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d state.1
    (R.edgeEquiv.symm ((generalCutOutputData data wf selection side).incidence.portEdge port)).val = _
  rw [incident, Equiv.symm_apply_apply]
  exact congrFun (generalCutPhaseReader_port_function_of_regularContact
    wf.linePathWellFormed selection d wf.parentAcyclic presentations epsilon state contact)
      (generalCutOutputPortEquiv data wf selection side port).val

private theorem output_contact (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (contact : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
      wf.parentAcyclic selection presentations
    ∀ atom, q1217ActualOutputState data wf selection side d state ∈
      (generalCutOutputBranchPresentationFamily data wf selection side whole atom).definition73RegularContactStateSet epsilon := by
  dsimp only
  intro atom
  have wholeContact := generalCutOriginalState_regularContact wf.linePathWellFormed
    wf.parentAcyclic selection d presentations epsilon state contact
  exact ((generalCutOutputRealization data wf selection side).definition73RegularContactStateSet_pullback_iff
    (generalCutOutputBranchPresentationFamily data wf selection side
      (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection presentations) atom)
    (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection presentations
      (generalCutOutputAtomEquiv data wf selection side atom).val)
    (generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d state.1, state.2)
    epsilon).mpr (wholeContact _)

private theorem fixed_physical_ports
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (S : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wellFormed Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wellFormed Sᶜ false
    let ports := generalCutOutputPortEquiv data wellFormed Sᶜ false
    ∃ correspondence : F.incidence.Port ≃
        {p : M.Port // M.portAtom p ∈ S},
      (∀ p, M.portAtom (correspondence p).1 =
        (atoms (F.incidence.portAtom p)).1) ∧
      (∀ p, F.incidence.edgeForm (F.incidence.portEdge p) =
        M.portForm S (correspondence p).1) ∧
      (∀ p, M.atomKind (M.portAtom (ports p).1) = .C →
        (correspondence p).1 = (ports p).1 ∧
        F.incidence.portSide p = M.portSide (correspondence p).1) ∧
      (∀ p, M.SegmentIntact S (M.portEdge (ports p).1) →
        (correspondence p).1 = (ports p).1) ∧
      (∀ p, F.incidence.edgeForm (F.incidence.portEdge p) = .bond →
        (correspondence p).1 = (ports p).1) ∧
      (∀ p q, F.incidence.SerialPortsAt p q ↔
        M.SerialPortsAt (correspondence p).1 (correspondence q).1) ∧
      (∀ p, (correspondence p).1 = (ports p).1 ∨
        M.SerialPortsAt (ports p).1 (correspondence p).1) ∧
      (∀ (d : ℕ) (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
        (state : Definition73AllEdgeRealAssociatedVariables d M),
        (∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
        ∀ p, (q1217ActualOutputState data wellFormed Sᶜ false d state).1
          (F.incidence.portEdge p) = state.1 (M.portEdge (correspondence p).val)) := by
  obtain ⟨corr, owner, form, sameC, intact, bond, serial, samePair⟩ :=
    p1218_stageFour_fixed_state_port_correspondence data wellFormed regular S
  refine ⟨corr, owner, form, sameC, intact, bond, serial, samePair, ?_⟩
  intro d presentations epsilon state contact p
  rw [output_phase_port data wellFormed Sᶜ false d presentations epsilon state contact p]
  rcases samePair p with literal | paired
  · rw [literal]
  · cases kind : data.incidence.atomKind
        (data.incidence.portAtom (generalCutOutputPortEquiv data wellFormed Sᶜ false p).val) with
    | C => rw [(sameC p kind).1]
    | O =>
        exact wellFormed.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
          presentations epsilon state contact (data.incidence.sameMaximalOvSegment_of_serialPortsAt kind paired)

/-- The actual two-cut retained piece keeps its original witness ports,
forms and serial tests, and reads their genuine original phases. -/
theorem q1217_actual_retained_piece_physical_ports
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let portsF := generalCutOutputPortEquiv data wf Sᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    let atomsG := generalCutOutputAtomEquiv F wfF T true
    let portsG := generalCutOutputPortEquiv F wfF T true
    ∃ (atoms : G.incidence.Atom ≃ {a : M.Atom // a ∈ A})
      (ports : G.incidence.Port ≃ {p : M.Port // M.portAtom p ∈ A}),
      (∀ a, (atoms a).val = (atomsF (atomsG a).val).val) ∧
      (∀ a, G.incidence.atomKind a = M.atomKind (atoms a).val) ∧
      (∀ p, M.portAtom (ports p).val = (atoms (G.incidence.portAtom p)).val) ∧
      (∀ p, G.incidence.edgeForm (G.incidence.portEdge p) =
        ((CutComponent.remainderOf M S).piece A).portForm (ports p).val) ∧
      (∀ p, M.atomKind (M.portAtom (portsF (portsG p).val).val) = .C →
        (ports p).val = (portsF (portsG p).val).val ∧
        G.incidence.portSide p = M.portSide (ports p).val) ∧
      (∀ p, M.SegmentIntact S (M.portEdge (portsF (portsG p).val).val) →
        (ports p).val = (portsF (portsG p).val).val) ∧
      (∀ p q, G.incidence.SerialPortsAt p q ↔
        M.SerialPortsAt (ports p).val (ports q).val) ∧
      (∀ (d : ℕ) (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
        (state : Definition73AllEdgeRealAssociatedVariables d M),
        (∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
        ∀ p, (q1217ActualOutputState F wfF T true d
          (q1217ActualOutputState data wf Sᶜ false d state)).1
          (G.incidence.portEdge p) = state.1 (M.portEdge (ports p).val)) := by
  classical
  let M := data.incidence
  let F := generalCutOutputData data wf Sᶜ false
  let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
  let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
  let portsF := generalCutOutputPortEquiv data wf Sᶜ false
  let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
  let G := generalCutOutputData F wfF T true
  let atomsG := generalCutOutputAtomEquiv F wfF T true
  let portsG := generalCutOutputPortEquiv F wfF T true
  obtain ⟨corr, owner, form, sameC, sameIntact, _, paired, samePair, physical⟩ :=
    fixed_physical_ports data wf regular S
  obtain ⟨kindF, _, _, _, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  obtain ⟨kindG, ownerG, formG, sideG, pairG⟩ := p1218_actual_output_literal_decoders F wfF T true
  have decodedInjective : Function.Injective (fun a : F.incidence.Atom =>
      (atomsF a).val) := fun _ _ equal => atomsF.injective (Subtype.ext equal)
  have pieceForm (p : F.incidence.Port) :
      ((CutComponent.whole F.incidence).piece T).portForm p =
        ((CutComponent.remainderOf M S).piece A).portForm (corr p).val := by
    let current := (CutComponent.whole F.incidence).piece T
    let original := (CutComponent.remainderOf M S).piece A
    have currentPreserved : ¬ current.dead (F.incidence.portEdge p) := by
      exact fun broken => broken (F.incidence.segmentIntact_univ _)
    by_cases intact : M.SegmentIntact S (M.portEdge (portsF p).val)
    · have literal : (corr p).val = (portsF p).val := sameIntact p intact
      have oldIntact : M.SegmentIntact S (M.portEdge (corr p).val) := by
        rw [literal]
        exact intact
      have originalPreserved : ¬ original.dead (M.portEdge (corr p).val) :=
        fun broken => broken oldIntact
      have sees (a : F.incidence.Atom) :
          F.incidence.SeesAtom p a ↔ M.SeesAtom (corr p).val (atomsF a).val := by
        rw [literal]
        exact p1218_stageFour_fixed_state_intact_sees_iff data wf S p a intact
      have continuation : current.Continues p ↔ original.Continues (corr p).val := by
        constructor
        · rintro ⟨a, selected, different, visible⟩
          have member : (atomsF a).val ∈ A := (Finset.mem_filter.mp selected).2
          refine ⟨(atomsF a).val, member, ?_, (sees a).mp visible⟩
          intro equal
          apply different
          apply decodedInjective
          exact equal.trans (owner p)
        · rintro ⟨a, selected, different, visible⟩
          have retained : decide (a ∈ Sᶜ) = false := by simpa using inside selected
          let lifted := atomsF.symm ⟨a, retained⟩
          have decoded : (atomsF lifted).val = a :=
            congrArg Subtype.val (atomsF.apply_symm_apply ⟨a, retained⟩)
          refine ⟨lifted, ?_, ?_, (sees lifted).mpr ?_⟩
          · apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_univ _, by rw [decoded]; exact selected⟩
          · intro equal
            apply different
            calc
              a = (atomsF lifted).val := decoded.symm
              _ = (atomsF (F.incidence.portAtom p)).val :=
                congrArg (fun b => (atomsF b).val) equal
              _ = M.portAtom (corr p).val := (owner p).symm
          · rwa [decoded]
      have inherited : F.incidence.edgeForm (F.incidence.portEdge p) =
          M.edgeForm (M.portEdge (corr p).val) :=
        (form p).trans (M.portForm_of_intact oldIntact)
      by_cases continues : current.Continues p
      · exact (current.portForm_of_continues currentPreserved continues).trans
          (original.portForm_of_continues originalPreserved
            (continuation.mp continues)).symm
      · rw [current.portForm_of_outer currentPreserved continues,
          original.portForm_of_outer originalPreserved
            (fun h => continues (continuation.mpr h))]
        unfold CutComponent.outerForm
        rw [inherited]
    · have broken : ¬ M.SegmentIntact S (M.portEdge (corr p).val) := by
        rcases samePair p with literal | serial
        · rwa [literal]
        · cases kind : M.atomKind (M.portAtom (portsF p).val) with
          | C =>
              rw [(sameC p kind).1]
              exact intact
          | O =>
              exact fun h => intact ((M.segmentIntact_congr S
                (M.sameMaximalOvSegment_of_serialPortsAt kind serial)).mpr h)
      have inherited : F.incidence.edgeForm (F.incidence.portEdge p) =
          CutComponent.brokenForm M (corr p).val := by
        rw [form p]
        change M.portForm S (corr p).val = CutComponent.brokenForm M (corr p).val
        simp only [RawIncidence.portForm, broken, ite_false, CutComponent.brokenForm]
      obtain ⟨status, endForm⟩ : ∃ status,
          F.incidence.edgeForm (F.incidence.portEdge p) = .nonemptyEnd status := by
        rw [inherited]
        unfold CutComponent.brokenForm
        split_ifs <;> exact ⟨_, rfl⟩
      have noContinuation : ¬ current.Continues p := by
        rintro ⟨a, _, _, visible⟩
        exact F.incidence.not_seesAtom_of_nonemptyEnd wfF.linePathWellFormed
          endForm a visible
      rw [current.portForm_of_outer currentPreserved noContinuation,
        original.portForm_of_dead broken]
      unfold CutComponent.outerForm
      rw [endForm]
      exact endForm.symm.trans inherited
  let restrictedAtoms : {a : F.incidence.Atom // decide (a ∈ T) = true} ≃
      {a : {a : M.Atom // decide (a ∈ Sᶜ) = false} // a.val ∈ A} :=
    atomsF.subtypeEquiv (fun a => by simp [T])
  let atoms : G.incidence.Atom ≃ {a : M.Atom // a ∈ A} :=
    atomsG.trans (restrictedAtoms.trans
      (Equiv.subtypeSubtypeEquivSubtype (fun selected => by simpa using inside selected)))
  let restrictedPorts :
      {p : F.incidence.Port // decide (F.incidence.portAtom p ∈ T) = true} ≃
      {p : {p : M.Port // M.portAtom p ∈ S} // M.portAtom p.val ∈ A} :=
    corr.subtypeEquiv (fun p => by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      rw [show M.portAtom (corr p).val = (atomsF (F.incidence.portAtom p)).val from owner p])
  let ports : G.incidence.Port ≃ {p : M.Port // M.portAtom p ∈ A} :=
    portsG.trans (restrictedPorts.trans
      (Equiv.subtypeSubtypeEquivSubtype (fun selected => inside selected)))
  have atomsValue (a : G.incidence.Atom) :
      (atoms a).val = (atomsF (atomsG a).val).val := rfl
  have portsValue (p : G.incidence.Port) : (ports p).val = (corr (portsG p).val).val := rfl
  refine ⟨atoms, ports, atomsValue, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact (kindG a).trans (kindF (atomsG a).val)
  · intro p
    rw [portsValue, owner, atomsValue, ← ownerG]
  · intro p
    rw [portsValue]
    have selected : F.incidence.portAtom (portsG p).val ∈ T := by
      have property := (portsG p).property
      simpa using property
    exact (formG p).trans
      ((p1218_selectedCut_actual_port_form F.incidence wfF.linePathWellFormed
        wfF.parentAcyclic T selected).trans (pieceForm (portsG p).val))
  · intro p kind
    rw [portsValue]
    exact ⟨(sameC (portsG p).val kind).1,
      (sideG p).trans (sameC (portsG p).val kind).2⟩
  · intro p intact
    rw [portsValue]
    exact sameIntact (portsG p).val intact
  · intro p q
    rw [portsValue, portsValue]
    exact (pairG p q).trans (paired (portsG p).val (portsG q).val)
  · intro d presentations epsilon state contact p
    let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
      wf.parentAcyclic Sᶜ presentations
    let family := generalCutOutputBranchPresentationFamily data wf Sᶜ false whole
    have contactF := output_contact data wf Sᶜ false d presentations epsilon state contact
    rw [output_phase_port F wfF T true d family epsilon
      (q1217ActualOutputState data wf Sᶜ false d state) contactF p]
    exact physical d presentations epsilon state contact (portsG p).val

/-- The four physical alternatives expressed in actual owned ports.
The O clauses retain the nonserial conditions relative to the actual fixed port. -/
def q1217ThreePortEvent {N : RawIncidence} {d : ℕ}
    (atom : N.Atom) (fixed : N.Port) (r radius tstar : ℝ) (center : Position d)
    (state : Definition73AllEdgeRealAssociatedVariables d N) : Prop :=
  |state.2 atom - tstar| ≤ r ∨
    (∃ p q : N.Port, N.portAtom p = atom ∧ N.portAtom q = atom ∧ p ≠ q ∧
      (N.atomKind atom = .O → ¬ N.SerialPortsAt p q) ∧
      ‖(state.1 (N.portEdge p)).2 - (state.1 (N.portEdge q)).2‖ ≤ r) ∨
    (∃ p : N.Port, N.portAtom p = atom ∧ p ≠ fixed ∧
      (N.atomKind atom = .O → ¬ N.SerialPortsAt p fixed) ∧
      ‖(state.1 (N.portEdge p)).1 - center‖ ≤ radius) ∨
    (∃ p q : N.Port, N.portAtom p = atom ∧ N.portAtom q = atom ∧ p ≠ q ∧
      (N.atomKind atom = .O → ¬ N.SerialPortsAt p q) ∧
      ‖(state.1 (N.portEdge p)).1 - (state.1 (N.portEdge q)).1‖ ≤ radius)

private theorem transport_three_witness
    {M N : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (S A : Finset M.Atom)
    (atoms : N.Atom ≃ {a : M.Atom // a ∈ A})
    (ports : N.Port ≃ {p : M.Port // M.portAtom p ∈ A})
    (owners : ∀ p, M.portAtom (ports p).val = (atoms (N.portAtom p)).val)
    (forms : ∀ p, N.edgeForm (N.portEdge p) =
      ((CutComponent.remainderOf M S).piece A).portForm (ports p).val)
    (serial : ∀ p q, N.SerialPortsAt p q ↔ M.SerialPortsAt (ports p).val (ports q).val)
    (kinds : ∀ a, N.atomKind a = M.atomKind (atoms a).val)
    {d : ℕ} (D : M.SplittingData d) (T : M.proposition1217Tally)
    (w : q1217GoodWitness M) (kind : w.kind = 0)
    (source : Definition73AllEdgeRealAssociatedVariables d M)
    (target : Definition73AllEdgeRealAssociatedVariables d N)
    (phases : ∀ p, target.1 (N.portEdge p) = source.1 (M.portEdge (ports p).val))
    (times : ∀ a, target.2 a = source.2 (atoms a).val)
    (valid : q1217GoodWitnessValid S A
      (q1217_actual_tally_splittingData (q1217PhysicalStateData D source) T) w)
    (linkPosition : ∀ e f, D.initialLink e f →
      dist (source.1 e).1 (source.1 f).1 ≤ D.epsOneMinusUpsilon) :
    ∃ (atom : N.Atom) (fixed : N.Port),
      (atoms atom).val = w.first ∧ (ports fixed).val = w.fixed ∧
      N.portAtom fixed = atom ∧ N.edgeForm (N.portEdge fixed) = .nonemptyEnd .fixed ∧
      q1217ThreePortEvent atom fixed D.epsUpsilon D.epsOneMinusUpsilon
        (source.2 w.second) (source.1 (M.portEdge w.right)).1 target := by
  rcases w with ⟨kindCode, branch, n, old, third, fixed, left, right⟩
  dsimp only at kind
  subst kindCode
  obtain ⟨singleton, _degree, fixedAt, alternative⟩ := valid
  have member : n ∈ A := by rw [singleton]; simp
  let atom := atoms.symm ⟨n, member⟩
  have atomRead : (atoms atom).val = n := congrArg Subtype.val (atoms.apply_symm_apply _)
  let lift (p : M.Port) (atAtom : M.portAtom p = n) : N.Port :=
    ports.symm ⟨p, atAtom ▸ member⟩
  have read (p : M.Port) (atAtom : M.portAtom p = n) :
      (ports (lift p atAtom)).val = p := congrArg Subtype.val (ports.apply_symm_apply _)
  have owner (p : M.Port) (atAtom : M.portAtom p = n) :
      N.portAtom (lift p atAtom) = atom := by
    apply atoms.injective
    apply Subtype.ext
    rw [← owners, read p atAtom, atAtom, atomRead]
  have phase (p : M.Port) (atAtom : M.portAtom p = n) :
      target.1 (N.portEdge (lift p atAtom)) = source.1 (M.portEdge p) := by
    rw [phases, read p atAtom]
  have nativeKind : N.atomKind atom = M.atomKind n := by rw [kinds, atomRead]
  have distinct (p q : M.Port) (hp : M.portAtom p = n) (hq : M.portAtom q = n)
      (different : p ≠ q) : lift p hp ≠ lift q hq := by
    intro equal
    exact different ((read p hp).symm.trans ((congrArg (fun r => (ports r).val) equal).trans (read q hq)))
  have nonserial (p q : M.Port) (hp : M.portAtom p = n) (hq : M.portAtom q = n)
      (apart : M.atomKind n = .O → ¬ M.SerialPortsAt p q) :
      N.atomKind atom = .O → ¬ N.SerialPortsAt (lift p hp) (lift q hq) := by
    intro isO joined
    have oldPair := (serial (lift p hp) (lift q hq)).mp joined
    rw [read p hp, read q hq] at oldPair
    exact apart (nativeKind.symm.trans isO) oldPair
  have fixedPort := q1217_actual_witness_fixed_port path acyclic regular S A member fixedAt
  have fixedForm : N.edgeForm (N.portEdge (lift fixed fixedAt.1)) = .nonemptyEnd .fixed := by
    rw [forms, read fixed fixedAt.1]
    exact fixedPort.1.2
  refine ⟨atom, lift fixed fixedAt.1, atomRead, read fixed fixedAt.1,
    owner fixed fixedAt.1, fixedForm, ?_⟩
  have pair (p q : M.Port) (hp : M.portAtom p = n) (hq : M.portAtom q = n)
      (different : M.portEdge p ≠ M.portEdge q)
      (apart : M.atomKind n = .O → ¬ M.SerialPortsAt p q)
      (f : PhasePoint d → Position d) (r : ℝ)
      (close : dist (f (source.1 (M.portEdge p))) (f (source.1 (M.portEdge q))) ≤ r) :
      ∃ p q : N.Port, N.portAtom p = atom ∧ N.portAtom q = atom ∧ p ≠ q ∧
        (N.atomKind atom = .O → ¬ N.SerialPortsAt p q) ∧
        ‖f (target.1 (N.portEdge p)) - f (target.1 (N.portEdge q))‖ ≤ r := by
    refine ⟨lift p hp, lift q hq, owner p hp, owner q hq,
      distinct p q hp hq (fun same => different (congrArg M.portEdge same)),
      nonserial p q hp hq apart, ?_⟩
    rw [phase p hp, phase q hq]
    simpa only [dist_eq_norm] using close
  have external (p : M.Port) (free : M.PieceFreeEndAt S A n p)
      (apart : M.atomKind n = .O → ¬ M.SerialPortsAt p fixed)
      (close : dist (source.1 (M.portEdge p)).1 (source.1 (M.portEdge right)).1 ≤ D.epsOneMinusUpsilon) :
      ∃ p : N.Port, N.portAtom p = atom ∧ p ≠ lift fixed fixedAt.1 ∧
        (N.atomKind atom = .O → ¬ N.SerialPortsAt p (lift fixed fixedAt.1)) ∧
        ‖(target.1 (N.portEdge p)).1 - (source.1 (M.portEdge right)).1‖ ≤ D.epsOneMinusUpsilon := by
    have different : p ≠ fixed := by
      intro equal
      have incompatible := free.2
      rw [equal, fixedAt.2] at incompatible
      cases incompatible
    refine ⟨lift p free.1, owner p free.1,
      distinct p fixed free.1 fixedAt.1 different,
      nonserial p fixed free.1 fixedAt.1 apart, ?_⟩
    rw [phase p free.1]
    simpa only [dist_eq_norm] using close
  change q1217ThreePortEvent atom (lift fixed fixedAt.1) D.epsUpsilon D.epsOneMinusUpsilon
    (source.2 old) (source.1 (M.portEdge right)).1 target
  fin_cases branch
  · left
    rw [times, atomRead]
    exact alternative.2
  · rcases alternative with ⟨first, second, different, apart, close⟩
    exact Or.inr (Or.inl (pair left right first.1 second.1 different apart Prod.snd _ close))
  · rcases alternative with ⟨free, _prior, apart, close⟩
    exact Or.inr (Or.inr (Or.inl (external left free (fun hO => (apart hO).1) close)))
  · rcases alternative with ⟨first, second, different, apart, close⟩
    exact Or.inr (Or.inr (Or.inr (pair left right first.1 second.1 different apart Prod.fst _ close)))
  · rcases alternative with ⟨first, second, different, apart, linked⟩
    exact Or.inr (Or.inr (Or.inr (pair left right first.1 second.1 different apart Prod.fst _
      (linkPosition _ _ linked))))
  · rcases alternative with ⟨free, _prior, apart, linked⟩
    exact Or.inr (Or.inr (Or.inl (external left free (fun hO => (apart hO).1)
      (linkPosition _ _ linked))))

/-- Consume the SAME original tally witness on the literal two-cut output.
The link-to-distance hypothesis is exactly the remaining physical link
support obligation; it is not inferred from arbitrary raw Link well-formedness. -/
theorem q1217_actual_retained_piece_three_witness_event
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let selection := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF selection true
    ∃ (atoms : G.incidence.Atom ≃ {a : M.Atom // a ∈ A})
      (ports : G.incidence.Port ≃ {p : M.Port // M.portAtom p ∈ A}),
      (∀ a, (atoms a).val = (atomsF (generalCutOutputAtomEquiv F wfF selection true a).val).val) ∧
      ∀ (d : ℕ) (D : M.SplittingData d) (T : M.proposition1217Tally)
        (w : q1217GoodWitness M), w.kind = 0 →
        ∀ (presentations : M.Definition73AtomBranchPresentationFamily)
          (state : Definition73AllEdgeRealAssociatedVariables d M),
          (∀ a, state ∈ (presentations a).definition73RegularContactStateSet D.eps) →
          q1217GoodWitnessValid S A
            (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) w →
          (∀ e f, D.initialLink e f → dist (state.1 e).1 (state.1 f).1 ≤ D.epsOneMinusUpsilon) →
          ∃ (atom : G.incidence.Atom) (fixed : G.incidence.Port),
            (atoms atom).val = w.first ∧ (ports fixed).val = w.fixed ∧
            G.incidence.portAtom fixed = atom ∧
            G.incidence.edgeForm (G.incidence.portEdge fixed) = .nonemptyEnd .fixed ∧
            q1217ThreePortEvent atom fixed D.epsUpsilon D.epsOneMinusUpsilon
              (state.2 w.second) (state.1 (M.portEdge w.right)).1
              (q1217ActualOutputState F wfF selection true d
                (q1217ActualOutputState data wf Sᶜ false d state)) := by
  dsimp only
  obtain ⟨atoms, ports, atomRead, kinds, owners, forms, _sameC, _intact, serial, physical⟩ :=
    q1217_actual_retained_piece_physical_ports data wf regular S A inside
  refine ⟨atoms, ports, atomRead, ?_⟩
  intro d D T w kind presentations state contact valid linkPosition
  exact transport_three_witness wf.linePathWellFormed wf.parentAcyclic regular S A
    atoms ports owners forms serial kinds D T w kind state _
    (physical d presentations D.eps state contact)
    (fun a => by
      change state.2 (generalCutOutputAtomEquiv data wf Sᶜ false
        (generalCutOutputAtomEquiv _ _ _ true a).val).val = state.2 (atoms a).val
      rw [atomRead]) valid linkPosition

end

end Boltzmann.HardSphere
