module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedLaterGeometry
public import Boltzmann.Molecule.Cutting.Prop1218StageOneCleanup

/-!
# The actual retained fixed-output partition of a current UD state

The literal original atom labels partition the whole native output of
cutting the complement of the current state as free. Current ov-parenthood
is equivalent under this decoder; local UD directions, degrees and C-top
fixed ends therefore transfer without assuming a whole original state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Whole-state ov-parenthood between actual fixed-output atoms is exactly
original current-state ov-parenthood under their literal atom decoder. -/
theorem p1218_actual_fixed_ovParent_iff
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S : Finset data.incidence.Atom) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    ∀ a b : fixed.incidence.Atom,
      fixed.incidence.OvParentIn Finset.univ a b ↔
        data.incidence.OvParentIn S (atoms a).val (atoms b).val := by
  classical
  intro fixed atoms a b
  let ports := generalCutOutputPortEquiv data wf Sᶜ false
  obtain ⟨_, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  have injective : Function.Injective (fun a : fixed.incidence.Atom => (atoms a).val) :=
    fun _ _ equal => atoms.injective (Subtype.ext equal)
  constructor
  · rintro ⟨p, pOwner, bottom, _, distinct, sees⟩
    refine ⟨(ports p).val, (owner p).trans (congrArg (fun a => (atoms a).val) pOwner),
      (sides p).symm.trans bottom, ?_, ?_, ?_⟩
    · have law := p1218_actual_fixed_live_seesAtom data wf regular S ∅ p b
        (by simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true];
            exact fun _ _ => Finset.mem_univ _) sees
      simpa only [Finset.sdiff_empty] using law.1
    · exact fun equal => distinct (injective equal)
    · have law := p1218_actual_fixed_live_seesAtom data wf regular S ∅ p b
        (by simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true];
            exact fun _ _ => Finset.mem_univ _) sees
      exact law.2
  · rintro ⟨p, pOwner, bottom, intact, distinct, sees⟩
    have selected : decide (data.incidence.portAtom p ∈ Sᶜ) = false := by
      rw [pOwner]
      exact (atoms a).property
    let native := ports.symm ⟨p, selected⟩
    have decoded : (ports native).val = p := congrArg Subtype.val (ports.apply_symm_apply _)
    have nativeOwner : fixed.incidence.portAtom native = a := by
      apply injective
      exact (owner native).symm.trans ((congrArg data.incidence.portAtom decoded).trans pOwner)
    refine ⟨native, nativeOwner, (sides native).trans ((congrArg data.incidence.portSide decoded).trans bottom),
      ?_, ?_, ?_⟩
    · intro a _
      exact Finset.mem_univ a
    · intro equal
      exact distinct (congrArg (fun a => (atoms a).val) equal)
    · apply (p1218_stageFour_fixed_state_intact_sees_iff data wf S native b
        (by change data.incidence.SegmentIntact S (data.incidence.portEdge (ports native).val)
            rwa [decoded])).mpr
      change data.incidence.SeesAtom (ports native).val (atoms b).val
      rw [decoded]
      exact sees

/-- The native retained output carries exactly the original current
upper and lower labels; its state is its whole native atom carrier. -/
noncomputable def p1218_actual_fixed_partition
    (data : MoleculeData) (wf : data.WellFormed)
    (U : data.incidence.proposition1217UD) :
    (generalCutOutputData data wf U.stateᶜ false).incidence.proposition1217UD := by
  let atoms := generalCutOutputAtomEquiv data wf U.stateᶜ false
  exact {
    state := Finset.univ
    upper := Finset.univ.filter (fun a => (atoms a).val ∈ U.upper)
    lower := Finset.univ.filter (fun a => (atoms a).val ∈ U.lower)
    union_eq := by
      ext a
      have retained : (atoms a).val ∈ U.state := by simpa using (atoms a).property
      have union : (atoms a).val ∈ U.upper ∪ U.lower := by
        simpa only [U.union_eq] using retained
      simpa only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true] using Finset.mem_union.mp union
    disjoint_parts := Finset.disjoint_left.mpr (fun a upper lower =>
      Finset.disjoint_left.mp U.disjoint_parts
        (Finset.mem_filter.mp upper).2 (Finset.mem_filter.mp lower).2) }

/-- The same retained output has the current original degrees, no reverse
parent, no upper C-top fixed end, and no degree-two atom in either layer. -/
theorem p1218_actual_fixed_partition_local_invariants
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {hbond : data.incidence.BondOrientationWellFormed}
    (U : data.incidence.proposition1217UD)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper) :
    let F := generalCutOutputData data wf U.stateᶜ false
    let atoms := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let W := p1218_actual_fixed_partition data wf U
    (∀ a : F.incidence.Atom,
      F.incidence.degreeIn W.state a = data.incidence.degreeIn U.state (atoms a).val) ∧
    (∀ a ∈ W.lower, ∀ b ∈ W.upper, ¬ F.incidence.Parent a b) ∧
    F.incidence.NoCTopFixedEndIn W.state W.upper ∧
    (∀ a ∈ W.upper, F.incidence.degreeIn W.state a ≠ 2) ∧
    (∀ a ∈ W.lower, F.incidence.degreeIn W.state a ≠ 2) := by
  intro F atoms W
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf U.stateᶜ false
  have upper (a : F.incidence.Atom) : a ∈ W.upper ↔ (atoms a).val ∈ U.upper := by
    change a ∈ Finset.univ.filter (fun b => (atoms b).val ∈ U.upper) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have lower (a : F.incidence.Atom) : a ∈ W.lower ↔ (atoms a).val ∈ U.lower := by
    change a ∈ Finset.univ.filter (fun b => (atoms b).val ∈ U.lower) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have degree (a : F.incidence.Atom) :
      F.incidence.degreeIn W.state a = M.degreeIn U.state (atoms a).val := by
    change F.incidence.degreeIn Finset.univ a = M.degreeIn U.state (atoms a).val
    have law := p1218_actual_fixed_degree_sdiff data wf regular U.state ∅ a (Finset.notMem_empty _)
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
  obtain ⟨kind, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf U.stateᶜ false
  have direction : ∀ a ∈ W.lower, ∀ b ∈ W.upper, ¬ F.incidence.Parent a b := by
    intro a ha b hb parent
    have different : b ≠ a := by
      intro same
      exact Finset.disjoint_left.mp W.disjoint_parts (same ▸ hb) ha
    obtain ⟨e, bond, up, low⟩ := parent
    obtain ⟨p, pOwner, pSide, pEdge⟩ := (F.incidence.edgeAtAtomOnSide_iff _ _ _).mp up
    have native : F.incidence.OvParentIn Finset.univ a b :=
      ⟨p, pOwner, pSide, fun _ _ => Finset.mem_univ _, different,
        Or.inl ⟨pSide, e, low, by rw [pEdge]⟩⟩
    exact p1218_not_ovParentIn_lower_upper wf.linePathWellFormed ud.2.2.2.2
      ((lower a).mp ha) ((upper b).mp hb)
      ((p1218_actual_fixed_ovParent_iff data wf regular U.state a b).mp native)
  have nativeNoTop : F.incidence.NoCTopFixedEndIn W.state W.upper := by
    intro p member pKind pSide fixed
    have inUpper : M.portAtom (ports p).val ∈ U.upper := by
      rw [owner]
      exact (upper _).mp member
    have isC : M.atomKind (M.portAtom (ports p).val) = .C := by
      rw [owner, ← kind]
      exact pKind
    have law := p1218_actual_fixed_cPort_fixed_sdiff_iff data wf U.state ∅ p (Finset.notMem_empty _) isC
    have original : M.portForm U.state (ports p).val = .nonemptyEnd .fixed := by
      apply (show F.incidence.portForm W.state p = .nonemptyEnd .fixed ↔ _ from ?_).mp fixed
      change F.incidence.portForm Finset.univ p = .nonemptyEnd .fixed ↔ _
      simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
    exact noTop (ports p).val inUpper isC ((sides p).symm.trans pSide) original
  refine ⟨degree, direction, nativeNoTop, ?_, ?_⟩
  · intro a member
    rw [degree]
    exact ud.2.2.1 _ ((upper a).mp member)
  · intro a member
    rw [degree]
    exact ud.2.2.2.1 _ ((lower a).mp member)

end Boltzmann.Molecule.RawIncidence
