module

public import Boltzmann.Molecule.Section14ActualFixedThreePhase
public import Boltzmann.Estimates.Prop1217ActualFixedPairShapes
public import Boltzmann.Molecule.Cutting.Definition94Toy

/-!
# Original good 33A pieces remain good in the actual fixed output

The restriction is the image of the SAME original support under the
actual cut-state reader. Native fixed ports are chosen from the actual
three degrees; their variables are identified with the prescribed
original good witnesses. All four Definition 9.4(3b) alternatives survive,
including the literal signed clocks and inherited atom layers.
This is the fixed-step consumer needed for Section 14 good-count transport.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open OvSegment.GeneralCutOriginalFactors GeneralCutOutputRegular
noncomputable section

private theorem fixed_iff {M : RawIncidence} (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (S A : Finset M.Atom) (p : M.Port) (inside : M.portAtom p ∈ A) :
    ((CutComponent.remainderOf M S).piece A).IsFixedPort p ↔
      M.portForm S p = .nonemptyEnd .fixed := by
  have same := congrArg (fun ports : Finset M.Port => p ∈ ports)
    (M.fixedPiecePortsAt_eq path regular (S := S) inside)
  have forms : M.piecePortForm S A p = .nonemptyEnd .fixed ↔
      M.portForm S p = .nonemptyEnd .fixed := by
    simpa only [M.mem_fixedPiecePortsAt, M.mem_fixedPortsIn, true_and] using same.to_iff
  simp only [CutComponent.IsFixedPort, CutComponent.piece_atoms, inside, true_and]
  rw [CutComponent.piece_remainderOf_portForm M path acyclic regular S A inside]
  exact forms

/-- Original Definition 9.4(3b) yields native goodness on the actual image
support after an arbitrary later deletion in the retained fixed output. -/
theorem section14_actual_fixed_good_thirtyThreeA (data : MoleculeData)
    (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) {d : ℕ} (epsilon : ℝ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d data.incidence))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun a => decode a ∉ D)
    let read := fun state : Definition94Variables d M => generalCutOutputState data wf Sᶜ false
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic Sᶜ state)
    let original : GoodnessContext d M := ⟨epsilon, support, data.links, data.layers⟩
    let native : GoodnessContext d F.incidence := ⟨epsilon, read '' support, F.links, F.layers⟩
    ∀ B : Finset F.incidence.Atom, B ⊆ V →
      original.IsGoodThirtyThreeA ((CutComponent.remainderOf M (S \ D)).piece (B.image decode)) →
      native.IsGoodThirtyThreeA ((CutComponent.remainderOf F.incidence V).piece B) := by
  intro M F atoms decode V read original native B contained good
  let nativeWf := generalCutOutputData_wellFormed data wf Sᶜ false
  have nativeRegular := generalCutOutputData_isRegular data wf Sᶜ regular false
  have oldShape := (CutComponent.piece_remainderOf_isThirtyThreeA_iff M
    wf.linePathWellFormed wf.parentAcyclic regular (S \ D) (B.image decode)).mp good.1
  have nativeShape := (q1217_actual_fixed_thirtyThreeA_iff data wf regular S D B contained).mpr oldShape
  obtain ⟨_, x, y, different, pair, e1, e2, fixed1, owner1, fixed2, owner2, alternative⟩ := good
  change B.image decode = {x, y} at pair
  have xMember : x ∈ B.image decode := by rw [pair]; simp
  have yMember : y ∈ B.image decode := by rw [pair]; simp
  obtain ⟨a, aMember, aDecoded⟩ := Finset.mem_image.mp xMember
  obtain ⟨b, bMember, bDecoded⟩ := Finset.mem_image.mp yMember
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  have ab : a ≠ b := fun equal => different (aDecoded.symm.trans ((congrArg decode equal).trans bDecoded))
  have nativePair : B = {a, b} := by
    apply Finset.image_injective injective
    rw [pair, Finset.image_insert, Finset.image_singleton, aDecoded, bDecoded]
  have select (a : F.incidence.Atom) (member : a ∈ B) (q : M.Port)
      (owner : M.portAtom q = decode a)
      (oldFixed : ((CutComponent.remainderOf M (S \ D)).piece (B.image decode)).IsFixedPort q) :
      ∃ p : F.incidence.Port,
        F.incidence.portAtom p = a ∧
        ((CutComponent.remainderOf F.incidence V).piece B).IsFixedPort p ∧
        ∀ state ∈ support, (read state).1 (F.incidence.portEdge p) = state.1 (M.portEdge q) := by
    have degree := F.incidence.pieceDegree_eq_three_of_pieceIsThirtyThree nativeShape.1 a member
    rw [F.incidence.pieceDegree_eq_degreeIn nativeWf.linePathWellFormed nativeRegular member] at degree
    have count := F.incidence.degreeIn_add_card_fixedPortsIn nativeWf.atomsHaveTwoTopPorts
      nativeWf.atomsHaveTwoBottomPorts V a
    change F.incidence.degreeIn V a = 3 at degree
    change F.incidence.degreeIn V a + (F.incidence.fixedPortsIn V a).card = 4 at count
    obtain ⟨p, singleton⟩ := Finset.card_eq_one.mp (by omega : (F.incidence.fixedPortsIn V a).card = 1)
    have fixedP : p ∈ F.incidence.fixedPortsIn V a := by rw [singleton]; exact Finset.mem_singleton_self _
    obtain ⟨pOwner, pFixed⟩ := (F.incidence.mem_fixedPortsIn _ _ _).mp fixedP
    have inPiece : F.incidence.portAtom p ∈ B := pOwner.symm ▸ member
    have decoded : M.portAtom (generalCutOutputPortEquiv data wf Sᶜ false p).val = decode a := by
      have owners := (p1218_actual_output_literal_decoders data wf Sᶜ false).2.1 p
      change M.portAtom (generalCutOutputPortEquiv data wf Sᶜ false p).val =
        decode (F.incidence.portAtom p) at owners
      rwa [pOwner] at owners
    have oldInside : M.portAtom q ∈ B.image decode := owner.symm ▸ Finset.mem_image.mpr ⟨a, member, rfl⟩
    have oldForm := (fixed_iff wf.linePathWellFormed wf.parentAcyclic regular
      (S \ D) (B.image decode) q oldInside).mp oldFixed
    have oldDegree := M.pieceDegree_eq_three_of_pieceIsThirtyThree oldShape.1 (M.portAtom q) oldInside
    rw [M.pieceDegree_eq_degreeIn wf.linePathWellFormed regular oldInside] at oldDegree
    have survives : M.portAtom (generalCutOutputPortEquiv data wf Sᶜ false p).val ∉ D := by
      rw [decoded]
      exact (Finset.mem_filter.mp (contained member)).2
    refine ⟨p, pOwner, (fixed_iff nativeWf.linePathWellFormed nativeWf.parentAcyclic
      nativeRegular V B p inPiece).mpr pFixed, ?_⟩
    intro state memberState
    exact section14_actual_degree_three_fixed_phase data wf regular S D p survives pFixed q
      (owner.trans decoded.symm) oldForm oldDegree d presentations epsilon state (contacts state memberState)
  obtain ⟨p1, pOwner1, pFixed1, phase1⟩ := select a aMember e1 (owner1.trans aDecoded.symm) fixed1
  obtain ⟨p2, pOwner2, pFixed2, phase2⟩ := select b bMember e2 (owner2.trans bDecoded.symm) fixed2
  refine ⟨(CutComponent.piece_remainderOf_isThirtyThreeA_iff F.incidence
    nativeWf.linePathWellFormed nativeWf.parentAcyclic nativeRegular V B).mpr nativeShape,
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
