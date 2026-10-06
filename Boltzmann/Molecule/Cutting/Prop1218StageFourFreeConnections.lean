module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeComponents

/-!
# Actual free-output connections through the unchanged lower layer

The literal bond embedding identifies the oriented endpoints of every
native bond. The lower atom equivalence and exact lower components then
transport UD connections, connected-via-lower witnesses, and degree-three
component witnesses on that same embedding.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

private theorem parentVia_endpoints_iff {M : RawIncidence}
    (hbond : M.BondOrientationWellFormed) (e : M.BondEdge) (a b : M.Atom) :
    M.ParentVia e.val a b ↔ a = hbond.parentAtom e ∧ b = hbond.childAtom e := by
  constructor
  · intro via
    exact ⟨hbond.eq_parentAtom_of_parentVia via, hbond.eq_childAtom_of_parentVia via⟩
  · rintro ⟨rfl, rfl⟩
    exact hbond.parentVia_endpoints e

private theorem lowerEndpoint_endpoints_iff {M : RawIncidence}
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD) (e : M.BondEdge) (q : M.Atom) :
    M.proposition1217LowerEndpoint U e.val q ↔ q ∈ U.lower ∧
      ((hbond.parentAtom e ∈ U.upper ∧ q = hbond.childAtom e) ∨
       (hbond.childAtom e ∈ U.upper ∧ q = hbond.parentAtom e)) := by
  simp only [proposition1217LowerEndpoint, parentVia_endpoints_iff hbond]
  constructor
  · rintro ⟨lower, a, upper, forward | backward⟩
    · exact ⟨lower, Or.inl ⟨forward.1 ▸ upper, forward.2⟩⟩
    · exact ⟨lower, Or.inr ⟨backward.2 ▸ upper, backward.1⟩⟩
  · rintro ⟨lower, forward | backward⟩
    · exact ⟨lower, hbond.parentAtom e, forward.1, Or.inl ⟨rfl, forward.2⟩⟩
    · exact ⟨lower, hbond.childAtom e, backward.1, Or.inr ⟨backward.2, rfl⟩⟩

private theorem udConnection_exists_lowerEndpoint {M : RawIncidence}
    (U : M.proposition1217UD) (whole : U.state = Finset.univ) (e : M.Edge) :
    M.proposition1217IsUDConnection U e ↔ ∃ q, M.proposition1217LowerEndpoint U e q := by
  constructor
  · rintro ⟨_, p, hp, q, hq, via⟩
    exact ⟨q, hq, p, hp, via⟩
  · rintro ⟨q, hq, p, hp, via⟩
    refine ⟨?_, p, hp, q, hq, via⟩
    rw [whole]
    exact fun _ _ => Finset.mem_univ _

/-- The same literal bond injection and its exact range identify lower
endpoints, UD connections, lower connectivity and degree-three witnesses
on the actual native free output. -/
theorem p1218_stageFour_free_connections
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let ports := generalCutOutputPortEquiv data wf Aᶜ true
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    let W := p1218_stageFour_free_partition data wf U whole A
    ∃ bonds : free.incidence.BondEdge ↪ data.incidence.BondEdge,
      (∀ b, (bonds b).val = data.incidence.portEdge (ports (native.portOnSide b .bottom)).val) ∧
      (∀ original, (∃ b, bonds b = original) ↔
        hbond.parentAtom original ∈ Aᶜ ∧ hbond.childAtom original ∈ Aᶜ) ∧
      (∀ b q, free.incidence.proposition1217LowerEndpoint W b.val q ↔
        data.incidence.proposition1217LowerEndpoint U (bonds b).val (atoms q).val) ∧
      (∀ b, free.incidence.proposition1217IsUDConnection W b.val ↔
        data.incidence.proposition1217IsUDConnection U (bonds b).val) ∧
      (∀ b c, free.incidence.proposition1217ConnectedViaLower W b.val c.val ↔
        data.incidence.proposition1217ConnectedViaLower U (bonds b).val (bonds c).val) ∧
      (∀ b, (∃ q, free.incidence.proposition1217LowerEndpoint W b.val q ∧
          ∃ r, free.incidence.proposition1217SameLowerComponent W r q ∧ free.incidence.degreeIn W.state r = 3) ↔
        ∃ q, data.incidence.proposition1217LowerEndpoint U (bonds b).val q ∧
          ∃ r, data.incidence.proposition1217SameLowerComponent U r q ∧ data.incidence.degreeIn U.state r = 3) := by
  classical
  intro free atoms ports native W
  obtain ⟨bonds, parents, children, literal, range⟩ := p1218_stageFour_free_bond_embedding_range data wf hbond A boundary
  have injective : Function.Injective (fun a : free.incidence.Atom => (atoms a).val) :=
    fun _ _ equal => atoms.injective (Subtype.ext equal)
  have lowerLift (q : data.incidence.Atom) (member : q ∈ U.lower) :
      ∃ p : free.incidence.Atom, (atoms p).val = q := by
    have retained : decide (q ∈ Aᶜ) = true := decide_eq_true (Finset.mem_compl.mpr
      (fun removed => Finset.disjoint_left.mp U.disjoint_parts (inside removed) member))
    exact ⟨atoms.symm ⟨q, retained⟩, congrArg Subtype.val (atoms.apply_symm_apply _)⟩
  have lowerEndpoint (b : free.incidence.BondEdge) (q : free.incidence.Atom) :
      free.incidence.proposition1217LowerEndpoint W b.val q ↔
        data.incidence.proposition1217LowerEndpoint U (bonds b).val (atoms q).val := by
    rw [lowerEndpoint_endpoints_iff native, lowerEndpoint_endpoints_iff hbond,
      ← parents, ← children]
    change (q ∈ Finset.univ.filter (fun a => (atoms a).val ∈ U.lower) ∧
      ((native.parentAtom b ∈ Finset.univ.filter (fun a => (atoms a).val ∈ U.upper) ∧ q = native.childAtom b) ∨
       (native.childAtom b ∈ Finset.univ.filter (fun a => (atoms a).val ∈ U.upper) ∧ q = native.parentAtom b))) ↔
      ((atoms q).val ∈ U.lower ∧
       (((atoms (native.parentAtom b)).val ∈ U.upper ∧ (atoms q).val = (atoms (native.childAtom b)).val) ∨
        ((atoms (native.childAtom b)).val ∈ U.upper ∧ (atoms q).val = (atoms (native.parentAtom b)).val)))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr Iff.rfl (or_congr (and_congr Iff.rfl injective.eq_iff.symm)
      (and_congr Iff.rfl injective.eq_iff.symm))
  have ud (b : free.incidence.BondEdge) : free.incidence.proposition1217IsUDConnection W b.val ↔
      data.incidence.proposition1217IsUDConnection U (bonds b).val := by
    rw [udConnection_exists_lowerEndpoint W rfl, udConnection_exists_lowerEndpoint U whole]
    constructor
    · rintro ⟨q, member⟩
      exact ⟨(atoms q).val, (lowerEndpoint b q).mp member⟩
    · rintro ⟨q, member⟩
      obtain ⟨p, decoded⟩ := lowerLift q member.1
      exact ⟨p, (lowerEndpoint b p).mpr (decoded.symm ▸ member)⟩
  have connected (b c : free.incidence.BondEdge) :
      free.incidence.proposition1217ConnectedViaLower W b.val c.val ↔
        data.incidence.proposition1217ConnectedViaLower U (bonds b).val (bonds c).val := by
    constructor
    · rintro ⟨p, q, first, last, path⟩
      exact ⟨(atoms p).val, (atoms q).val, (lowerEndpoint b p).mp first, (lowerEndpoint c q).mp last,
        (p1218_stageFour_free_sameLowerComponent_iff data wf hbond U whole A inside boundary p q).mp path⟩
    · rintro ⟨p, q, first, last, path⟩
      obtain ⟨pNative, pDecode⟩ := lowerLift p first.1
      obtain ⟨qNative, qDecode⟩ := lowerLift q last.1
      refine ⟨pNative, qNative, (lowerEndpoint b pNative).mpr (pDecode.symm ▸ first),
        (lowerEndpoint c qNative).mpr (qDecode.symm ▸ last), ?_⟩
      apply (p1218_stageFour_free_sameLowerComponent_iff data wf hbond U whole A inside boundary pNative qNative).mpr
      change data.incidence.proposition1217SameLowerComponent U (atoms pNative).val (atoms qNative).val
      rw [pDecode, qDecode]
      exact path
  have degree (r : free.incidence.Atom) :
      free.incidence.degreeIn W.state r = data.incidence.degreeIn U.state (atoms r).val := by
    have same := p1218_actual_free_output_degree_sdiff data wf Aᶜ ∅ (Finset.empty_subset _) r
    rw [whole]
    change free.incidence.degreeIn Finset.univ r = data.incidence.degreeIn Finset.univ (atoms r).val
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using same
  refine ⟨bonds, literal, range, lowerEndpoint, ud, connected, ?_⟩
  intro b
  constructor
  · rintro ⟨q, endpoint, r, path, three⟩
    exact ⟨(atoms q).val, (lowerEndpoint b q).mp endpoint, (atoms r).val,
      (p1218_stageFour_free_sameLowerComponent_iff data wf hbond U whole A inside boundary r q).mp path,
      (degree r).symm.trans three⟩
  · rintro ⟨q, endpoint, r, path, three⟩
    obtain ⟨qNative, qDecode⟩ := lowerLift q endpoint.1
    obtain ⟨rNative, rDecode⟩ := lowerLift r path.1
    refine ⟨qNative, (lowerEndpoint b qNative).mpr (qDecode.symm ▸ endpoint), rNative, ?_, ?_⟩
    · apply (p1218_stageFour_free_sameLowerComponent_iff data wf hbond U whole A inside boundary rNative qNative).mpr
      change data.incidence.proposition1217SameLowerComponent U (atoms rNative).val (atoms qNative).val
      rw [rDecode, qDecode]
      exact path
    · rw [degree, rDecode]
      exact three

end Boltzmann.Molecule.RawIncidence
