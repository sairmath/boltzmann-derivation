module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeForest
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOutputVisibility
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectProper

/-!
# Lower ov-properness on the actual Stage 4 free complement

Literal visibility, owner and side laws identify whole-state ov-parenthood
between retained native atoms with original ov-parenthood. Hence a native
short ov-path in the lower layer gives the same short original path.
Degrees are unchanged and the actual lower forest was proved separately,
so the source lower ov-proper condition passes to the new carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- Whole-state ov-parenthood between actual free-output atoms is exactly
original ov-parenthood under their literal atom decoder. -/
theorem p1218_actual_free_ovParent_iff
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    ∀ a b : free.incidence.Atom,
      free.incidence.OvParentIn Finset.univ a b ↔
        data.incidence.OvParentIn Finset.univ (atoms a).val (atoms b).val := by
  classical
  intro free atoms a b
  let ports := generalCutOutputPortEquiv data wf A true
  obtain ⟨_, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf A true
  have injective : Function.Injective (fun a : free.incidence.Atom => (atoms a).val) :=
    fun _ _ equal => atoms.injective (Subtype.ext equal)
  constructor
  · rintro ⟨p, pOwner, bottom, _, distinct, sees⟩
    refine ⟨(ports p).val, (owner p).trans (congrArg (fun a => (atoms a).val) pOwner),
      (sides p).symm.trans bottom, ?_, ?_, ?_⟩
    · intro a _
      exact Finset.mem_univ a
    · exact fun equal => distinct (injective equal)
    · exact (p1218_actual_free_output_seesAtom_iff data wf A p b).mp sees
  · rintro ⟨p, pOwner, bottom, _, distinct, sees⟩
    have selected : decide (data.incidence.portAtom p ∈ A) = true := by
      rw [pOwner]
      exact (atoms a).property
    let native := ports.symm ⟨p, selected⟩
    have decoded : (ports native).val = p := congrArg Subtype.val (ports.apply_symm_apply _)
    have nativeOwner : free.incidence.portAtom native = a := by
      apply injective
      exact (owner native).symm.trans ((congrArg data.incidence.portAtom decoded).trans pOwner)
    refine ⟨native, nativeOwner, (sides native).trans ((congrArg data.incidence.portSide decoded).trans bottom),
      ?_, ?_, ?_⟩
    · intro a _
      exact Finset.mem_univ a
    · intro equal
      exact distinct (congrArg (fun a => (atoms a).val) equal)
    · apply (p1218_actual_free_output_seesAtom_iff data wf A native b).mpr
      change data.incidence.SeesAtom (ports native).val (atoms b).val
      rw [decoded]
      exact sees

/-- The source lower ov-proper condition survives on the literal lower
partition of the actual free complement after a unique-boundary fixed cut. -/
theorem p1218_stageFour_free_lower_proper
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (A : Finset data.incidence.Atom) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    let W := p1218_stageFour_free_partition data wf U whole A
    free.incidence.proposition1218StageThreeOvProper native W.state W.lower := by
  classical
  intro free native W
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
  have lower {a : free.incidence.Atom} (member : a ∈ W.lower) : (atoms a).val ∈ U.lower :=
    (Finset.mem_filter.mp member).2
  have degree (a : free.incidence.Atom) :
      free.incidence.degreeIn W.state a = data.incidence.degreeIn U.state (atoms a).val := by
    have same := p1218_actual_free_output_degree_sdiff data wf Aᶜ ∅ (Finset.empty_subset _) a
    rw [whole]
    change free.incidence.degreeIn Finset.univ a = data.incidence.degreeIn Finset.univ (atoms a).val
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using same
  have adjacent (a b : free.incidence.Atom)
      (near : free.incidence.proposition1218OvAdjacentIn W.state a b) :
      data.incidence.proposition1218OvAdjacentIn U.state (atoms a).val (atoms b).val := by
    rw [whole]
    rcases near with forward | backward
    · exact Or.inl ((p1218_actual_free_ovParent_iff data wf Aᶜ a b).mp forward)
    · exact Or.inr ((p1218_actual_free_ovParent_iff data wf Aᶜ b a).mp backward)
  refine ⟨p1218_stageFour_free_forest data wf hbond A boundary U.lower proper.1, ?_, ?_⟩
  · intro a member
    rw [degree]
    exact proper.2.1 _ (lower member)
  · intro a ha b hb aThree bThree near
    have originalNear : data.incidence.proposition1218StageThreeSelectNear U.state U.lower
        (atoms a).val (atoms b).val := by
      rcases near with same | edge | ⟨middle, member, first, last⟩
      · exact Or.inl (congrArg (fun a => (atoms a).val) same)
      · exact Or.inr (Or.inl (adjacent a b edge))
      · exact Or.inr (Or.inr ⟨(atoms middle).val, lower member,
          adjacent a middle first, adjacent middle b last⟩)
    apply atoms.injective
    apply Subtype.ext
    exact proper.2.2 _ (lower ha) _ (lower hb)
      ((degree a).symm.trans aThree) ((degree b).symm.trans bThree) originalNear

end Boltzmann.Molecule.RawIncidence
