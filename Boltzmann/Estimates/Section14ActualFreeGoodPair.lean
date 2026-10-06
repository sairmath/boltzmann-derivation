module

public import Boltzmann.Molecule.Section14ActualFixedPortWitness
public import Boltzmann.Estimates.Prop1217ActualNativeFreePairShapes
public import Boltzmann.Molecule.Cutting.Definition94Toy

/-!
# A selected original good 33A piece is good in its actual free output

Lift the given original ports through the actual free-output bijection.
The selected-cut form law supplies their native fixed forms. The actual
phase reader, original contact support, literal clocks and layers retain
all four Definition 9.4(3b) alternatives on the SAME image restriction.
This is the free-leaf step of Section 14's good-pair transport.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open OvSegment.GeneralCutOriginalFactors OvSegment.GeneralCutPhaseReader
open OvSegment.GeneralCutRegularContactSupport GeneralCutOutputRegular
noncomputable section

/-- The actual free output of a selected good 33A piece retains its full
goodness on the literal original-contact image support. -/
theorem section14_actual_free_good_thirtyThreeA (data : MoleculeData)
    (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) {d : ℕ} (epsilon : ℝ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d data.incidence))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    let M := data.incidence
    let F := generalCutOutputData data wf A true
    let read := fun state : Definition94Variables d M => generalCutOutputState data wf A true
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic A state)
    let original : GoodnessContext d M := ⟨epsilon, support, data.links, data.layers⟩
    let native : GoodnessContext d F.incidence := ⟨epsilon, read '' support, F.links, F.layers⟩
    original.IsGoodThirtyThreeA ((CutComponent.remainderOf M Finset.univ).piece A) →
      native.IsGoodThirtyThreeA ((CutComponent.remainderOf F.incidence Finset.univ).piece Finset.univ) := by
  intro M F read original native good
  let atoms := generalCutOutputAtomEquiv data wf A true
  let ports := generalCutOutputPortEquiv data wf A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  let nativeWf := generalCutOutputData_wellFormed data wf A true
  have nativeRegular := generalCutOutputData_isRegular data wf A regular true
  have oldShape := (CutComponent.piece_remainderOf_isThirtyThreeA_iff M
    wf.linePathWellFormed wf.parentAcyclic regular Finset.univ A).mp good.1
  have nativeShape := q1217_actual_native_free_thirtyThreeA data wf regular A oldShape
  obtain ⟨_, x, y, different, pair, e1, e2, fixed1, owner1, fixed2, owner2, alternative⟩ := good
  change A = {x, y} at pair
  have xMember : x ∈ A := by rw [pair]; simp
  have yMember : y ∈ A := by rw [pair]; simp
  let a := atoms.symm ⟨x, decide_eq_true xMember⟩
  let b := atoms.symm ⟨y, decide_eq_true yMember⟩
  have aDecoded : decode a = x := congrArg Subtype.val (atoms.apply_symm_apply _)
  have bDecoded : decode b = y := congrArg Subtype.val (atoms.apply_symm_apply _)
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  have ab : a ≠ b := fun equal => different (aDecoded.symm.trans ((congrArg decode equal).trans bDecoded))
  have nativePair : (Finset.univ : Finset F.incidence.Atom) = {a, b} := by
    ext atom
    have member : decode atom ∈ A := of_decide_eq_true (atoms atom).property
    rw [pair] at member
    rcases Finset.mem_insert.mp member with first | second
    · have equal := injective (first.trans aDecoded.symm)
      simp only [equal, Finset.mem_univ, Finset.mem_insert, true_or]
    · have equal := injective ((Finset.mem_singleton.mp second).trans bDecoded.symm)
      simp only [equal, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, or_true]
  have select (a : F.incidence.Atom) (q : M.Port) (owner : M.portAtom q = decode a)
      (oldFixed : ((CutComponent.remainderOf M Finset.univ).piece A).IsFixedPort q) :
      ∃ p : F.incidence.Port,
        F.incidence.portAtom p = a ∧
        ((CutComponent.remainderOf F.incidence Finset.univ).piece Finset.univ).IsFixedPort p ∧
        ∀ state ∈ support, (read state).1 (F.incidence.portEdge p) = state.1 (M.portEdge q) := by
    have selected : M.portAtom q ∈ A := owner.symm ▸ of_decide_eq_true (atoms a).property
    let p := ports.symm ⟨q, decide_eq_true selected⟩
    have decoded : (ports p).val = q := congrArg Subtype.val (ports.apply_symm_apply _)
    have pOwner : F.incidence.portAtom p = a := by
      apply injective
      have owners := (p1218_actual_output_literal_decoders data wf A true).2.1 p
      change M.portAtom (ports p).val = decode (F.incidence.portAtom p) at owners
      rw [decoded] at owners
      exact owners.symm.trans owner
    have fixedForm : F.incidence.edgeForm (F.incidence.portEdge p) = .nonemptyEnd .fixed := by
      have form := (p1218_actual_output_literal_decoders data wf A true).2.2.1 p
      have selectedForm := p1218_selectedCut_actual_port_form M wf.linePathWellFormed wf.parentAcyclic A selected
      change F.incidence.edgeForm (F.incidence.portEdge p) =
        (OvSegment.GeneralCutLinePath.generalCutIncidence wf.linePathWellFormed wf.parentAcyclic A).edgeForm
          ((OvSegment.GeneralCutLinePath.generalCutIncidence wf.linePathWellFormed wf.parentAcyclic A).portEdge (ports p).val) at form
      rw [decoded] at form
      exact form.trans (selectedForm.trans oldFixed.2)
    refine ⟨p, pOwner, ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [CutComponent.piece_remainderOf_portForm F.incidence nativeWf.linePathWellFormed
        nativeWf.parentAcyclic nativeRegular Finset.univ Finset.univ (Finset.mem_univ _),
        F.incidence.piecePortForm_of_inside (F.incidence.segmentIntact_univ _) (F.incidence.segmentIntact_univ _)]
      exact fixedForm
    · intro state member
      let R := generalCutOutputRealization data wf A true
      have edge : R.edgeEquiv.symm (F.incidence.portEdge p) = (R.portEquiv.symm p).edge := by
        apply R.edgeEquiv.injective
        rw [← R.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic A d state.1
        (R.edgeEquiv.symm (F.incidence.portEdge p)).val = _
      rw [edge]
      have phase := congrFun (generalCutPhaseReader_port_function_of_regularContact
        wf.linePathWellFormed A d wf.parentAcyclic presentations epsilon state (contacts state member)) (ports p).val
      change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic A d state.1
        ((OvSegment.GeneralCutLinePath.generalCutIncidence wf.linePathWellFormed wf.parentAcyclic A).portEdge
          (ports p).val) = state.1 (M.portEdge q)
      rw [decoded]
      simpa only [decoded] using phase
  obtain ⟨p1, pOwner1, pFixed1, phase1⟩ := select a e1 (owner1.trans aDecoded.symm) fixed1
  obtain ⟨p2, pOwner2, pFixed2, phase2⟩ := select b e2 (owner2.trans bDecoded.symm) fixed2
  refine ⟨(CutComponent.piece_remainderOf_isThirtyThreeA_iff F.incidence
    nativeWf.linePathWellFormed nativeWf.parentAcyclic nativeRegular Finset.univ Finset.univ).mpr nativeShape,
    a, b, ab, nativePair, p1, p2, pFixed1, pOwner1, pFixed2, pOwner2, ?_⟩
  rcases alternative with positions | velocities | times | layers
  · refine Or.inl ?_
    rintro _ ⟨state, member, rfl⟩
    change nearThreshold d epsilon ≤ dist ((read state).1 (F.incidence.portEdge p1)).1
      ((read state).1 (F.incidence.portEdge p2)).1
    rw [phase1 state member, phase2 state member]
    exact positions state member
  · refine Or.inr (Or.inl ?_)
    rintro _ ⟨state, member, rfl⟩
    change nearThreshold d epsilon ≤ dist ((read state).1 (F.incidence.portEdge p1)).2
      ((read state).1 (F.incidence.portEdge p2)).2
    rw [phase1 state member, phase2 state member]
    exact velocities state member
  · refine Or.inr (Or.inr (Or.inl ?_))
    rintro _ ⟨state, member, rfl⟩
    change farThreshold d epsilon ≤ |state.2 (decode a) - state.2 (decode b)|
    rw [aDecoded, bDecoded]
    exact times state member
  · refine Or.inr (Or.inr (Or.inr ?_))
    intro same
    apply layers
    apply Subtype.ext
    have values := congrArg Subtype.val same
    change (data.layers.atomLayer (decode a)).val = (data.layers.atomLayer (decode b)).val at values
    simpa only [aDecoded, bDecoded] using values

end
end Boltzmann.HardSphere
