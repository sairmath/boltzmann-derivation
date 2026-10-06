module

public import Boltzmann.Estimates.Prop1217ActualTerminalComponentShapes
public import Boltzmann.Molecule.Cutting.Definition94Toy
public import Boltzmann.Molecule.ComponentRestrictionBranchPresentation

/-!
# The atom-bearing actual terminal of a good 33A leaf stays good

The existing leaf connectivity argument retains both atoms whenever the
complete-component restriction has an atom. Literal restriction maps then
preserve the fixed ports, their phases, signed clocks and physical layers.
The support is the image of the SAME source restriction. Empty components
remain in the terminal carrier and are not assigned good-pair witnesses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ComponentRestrictionConstruction GeneralCutOutputRegular
noncomputable section

/-- Every atom-bearing complete restriction of a whole good 33A leaf has
actual Definition 9.4(3b) goodness on the literal restricted support. -/
theorem section14_actual_component_good_thirtyThreeA
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (regular : source.incidence.IsRegular) (nonempty : Nonempty target.incidence.Atom)
    {d : ℕ} (epsilon : ℝ) (support : Set (Definition94Variables d source.incidence)) :
    let original : GoodnessContext d source.incidence := ⟨epsilon, support, source.links, source.layers⟩
    let read := R.pullbackAllEdgeRealAssociatedState (d := d)
    let native : GoodnessContext d target.incidence := ⟨epsilon, read '' support, target.links, target.layers⟩
    original.IsGoodThirtyThreeA ((CutComponent.remainderOf source.incidence Finset.univ).piece Finset.univ) →
      native.IsGoodThirtyThreeA ((CutComponent.remainderOf target.incidence Finset.univ).piece Finset.univ) := by
  intro original read native good
  let M := source.incidence
  let N := target.incidence
  let decode := fun a : N.Atom => (R.atomEquiv.symm a).val
  have oldShape := (CutComponent.piece_remainderOf_isThirtyThreeA_iff M
    R.sourceWellFormed.linePathWellFormed R.sourceWellFormed.parentAcyclic regular Finset.univ Finset.univ).mp good.1
  have allAtoms := q1217_actual_component_allowed_all_atoms R (Or.inr (Or.inr (Or.inr oldShape))) nonempty
  have nativeShape := q1217_actual_component_thirtyThreeA R regular allAtoms oldShape
  have nativeRegular := isRegular_of_componentRestriction R regular
  obtain ⟨_, x, y, different, pair, e1, e2, fixed1, owner1, fixed2, owner2, alternative⟩ := good
  change (Finset.univ : Finset M.Atom) = {x, y} at pair
  let a := R.atomEquiv ⟨x, allAtoms x⟩
  let b := R.atomEquiv ⟨y, allAtoms y⟩
  have aDecoded : decode a = x := congrArg Subtype.val (R.atomEquiv.symm_apply_apply _)
  have bDecoded : decode b = y := congrArg Subtype.val (R.atomEquiv.symm_apply_apply _)
  have injective : Function.Injective decode := fun _ _ equal => R.atomEquiv.symm.injective (Subtype.ext equal)
  have ab : a ≠ b := fun equal => different (aDecoded.symm.trans ((congrArg decode equal).trans bDecoded))
  have nativePair : (Finset.univ : Finset N.Atom) = {a, b} := by
    ext atom
    have member : decode atom ∈ ({x, y} : Finset M.Atom) := pair ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp member with first | second
    · have equal := injective (first.trans aDecoded.symm)
      simp only [equal, Finset.mem_univ, Finset.mem_insert, true_or]
    · have equal := injective ((Finset.mem_singleton.mp second).trans bDecoded.symm)
      simp only [equal, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, or_true]
  have select (a : N.Atom) (q : M.Port) (owner : M.portAtom q = decode a)
      (oldFixed : ((CutComponent.remainderOf M Finset.univ).piece Finset.univ).IsFixedPort q) :
      ∃ p : N.Port, N.portAtom p = a ∧
        ((CutComponent.remainderOf N Finset.univ).piece Finset.univ).IsFixedPort p ∧
        ∀ state : Definition94Variables d M, (read state).1 (N.portEdge p) = state.1 (M.portEdge q) := by
    let retained := portAtRetainedAtom components (R.atomEquiv.symm a) q owner
    let p := R.portEquiv retained
    have pOwner : N.portAtom p = a := by
      rw [R.portAtom_map]
      have atom : retained.atom = R.atomEquiv.symm a := Subtype.ext owner
      rw [atom, Equiv.apply_symm_apply]
    have originalForm : M.edgeForm (M.portEdge q) = .nonemptyEnd .fixed := by
      have form := oldFixed.2
      rw [CutComponent.piece_remainderOf_portForm M R.sourceWellFormed.linePathWellFormed
        R.sourceWellFormed.parentAcyclic regular Finset.univ Finset.univ (Finset.mem_univ _),
        M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)] at form
      exact form
    have nativeForm : N.edgeForm (N.portEdge p) = .nonemptyEnd .fixed := by
      rw [R.portEdge_map, R.edgeForm_map]
      exact originalForm
    refine ⟨p, pOwner, ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [CutComponent.piece_remainderOf_portForm N R.targetWellFormed.linePathWellFormed
        R.targetWellFormed.parentAcyclic nativeRegular Finset.univ Finset.univ (Finset.mem_univ _),
        N.piecePortForm_of_inside (N.segmentIntact_univ _) (N.segmentIntact_univ _)]
      exact nativeForm
    · intro state
      change state.1 (R.edgeEquiv.symm (N.portEdge (R.portEquiv retained))).val = _
      rw [R.portEdge_map, Equiv.symm_apply_apply]
      rfl
  obtain ⟨p1, pOwner1, pFixed1, phase1⟩ := select a e1 (owner1.trans aDecoded.symm) fixed1
  obtain ⟨p2, pOwner2, pFixed2, phase2⟩ := select b e2 (owner2.trans bDecoded.symm) fixed2
  refine ⟨(CutComponent.piece_remainderOf_isThirtyThreeA_iff N
    R.targetWellFormed.linePathWellFormed R.targetWellFormed.parentAcyclic nativeRegular Finset.univ Finset.univ).mpr nativeShape,
    a, b, ab, nativePair, p1, p2, pFixed1, pOwner1, pFixed2, pOwner2, ?_⟩
  rcases alternative with positions | velocities | times | layers
  · refine Or.inl ?_
    rintro _ ⟨state, member, rfl⟩
    change nearThreshold d epsilon ≤ dist ((read state).1 (N.portEdge p1)).1 ((read state).1 (N.portEdge p2)).1
    rw [phase1 state, phase2 state]
    exact positions state member
  · refine Or.inr (Or.inl ?_)
    rintro _ ⟨state, member, rfl⟩
    change nearThreshold d epsilon ≤ dist ((read state).1 (N.portEdge p1)).2 ((read state).1 (N.portEdge p2)).2
    rw [phase1 state, phase2 state]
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
    have layer (atom : N.Atom) : (target.layers.atomLayer atom).val = (source.layers.atomLayer (decode atom)).val := by
      have mapped := congrArg Subtype.val (R.atomLayer_map (R.atomEquiv.symm atom))
      simpa only [Equiv.apply_symm_apply, AtomLayer.val_cast] using mapped
    rw [layer a, layer b, aDecoded, bDecoded] at values
    exact values

end
end Boltzmann.HardSphere
