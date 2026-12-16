module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedComponents

/-!
# Actual retained UD connections and original post-cut goodness

The literal intact-bond range and retained lower atom equivalence identify
UD endpoints and surviving lower paths. Native good connections are exactly
the original post-cut good connections; neither arbitrary old ambient paths
nor unchanged lower components are assumed after Stage 3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

private theorem ud_bond_form {M : RawIncidence} {U : M.proposition1217UD}
    {e : M.Edge} (connection : M.proposition1217IsUDConnection U e) : M.edgeForm e = .bond := by
  obtain ⟨_, _, _, _, _, via | via⟩ := connection <;> exact via.1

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
    (U : M.proposition1217UD) (e : M.Edge) (intact : M.SegmentIntact U.state e) :
    M.proposition1217IsUDConnection U e ↔ ∃ q, M.proposition1217LowerEndpoint U e q := by
  constructor
  · rintro ⟨_, p, hp, q, hq, via⟩
    exact ⟨q, hq, p, hp, via⟩
  · rintro ⟨q, hq, p, hp, via⟩
    exact ⟨intact, p, hp, q, hq, via⟩

/-- One literal bond embedding identifies endpoints, actual UD
connections, and their goodness using exactly the surviving lower paths. -/
theorem p1218_actual_fixed_connections
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed) (U : data.incidence.proposition1217UD) :
    let fixed := generalCutOutputData data wf U.stateᶜ false
    let atoms := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let ports := generalCutOutputPortEquiv data wf U.stateᶜ false
    let native := (generalCutOutputData_wellFormed data wf U.stateᶜ false).linePathWellFormed.bondOrientation
    let W := p1218_actual_fixed_partition data wf U
    ∃ bonds : fixed.incidence.BondEdge ↪ data.incidence.BondEdge,
      (∀ b, (bonds b).val = data.incidence.portEdge (ports (native.portOnSide b .bottom)).val) ∧
      (∀ original, (∃ b, bonds b = original) ↔ data.incidence.SegmentIntact U.state original.val) ∧
      (∀ b q, fixed.incidence.proposition1217LowerEndpoint W b.val q ↔
        data.incidence.proposition1217LowerEndpoint U (bonds b).val (atoms q).val) ∧
      (∀ b, fixed.incidence.proposition1217IsUDConnection W b.val ↔
        data.incidence.proposition1217IsUDConnection U (bonds b).val) ∧
      (∀ b, fixed.incidence.proposition1217IsGoodUDConnection W b.val ↔
        data.incidence.proposition1218PostCutGoodUDConnection U (bonds b).val) := by
  intro fixed atoms ports native W
  obtain ⟨bonds, parents, children, literal, range⟩ :=
    p1218_actual_fixed_bond_embedding_range data wf regular hbond U.state
  have injective : Function.Injective (fun a : fixed.incidence.Atom => (atoms a).val) :=
    fun _ _ equal => atoms.injective (Subtype.ext equal)
  have lowerLift (q : data.incidence.Atom) (member : q ∈ U.lower) :
      ∃ p : fixed.incidence.Atom, (atoms p).val = q := by
    have retained : decide (q ∈ U.stateᶜ) = false := by
      simp only [Finset.mem_compl, proposition1217_lower_subset_state U member,
        not_true_eq_false, decide_false]
    exact ⟨atoms.symm ⟨q, retained⟩, congrArg Subtype.val (atoms.apply_symm_apply _)⟩
  have lowerEndpoint (b : fixed.incidence.BondEdge) (q : fixed.incidence.Atom) :
      fixed.incidence.proposition1217LowerEndpoint W b.val q ↔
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
  have ud (b : fixed.incidence.BondEdge) : fixed.incidence.proposition1217IsUDConnection W b.val ↔
      data.incidence.proposition1217IsUDConnection U (bonds b).val := by
    rw [udConnection_exists_lowerEndpoint W b.val (fun _ _ => Finset.mem_univ _),
      udConnection_exists_lowerEndpoint U (bonds b).val ((range _).mp ⟨b, rfl⟩)]
    constructor
    · rintro ⟨q, member⟩
      exact ⟨(atoms q).val, (lowerEndpoint b q).mp member⟩
    · rintro ⟨q, member⟩
      obtain ⟨p, decoded⟩ := lowerLift q member.1
      exact ⟨p, (lowerEndpoint b p).mpr (decoded.symm ▸ member)⟩
  have connected (b c : fixed.incidence.BondEdge) :
      fixed.incidence.proposition1217ConnectedViaLower W b.val c.val ↔
        (∃ p q, data.incidence.proposition1217LowerEndpoint U (bonds b).val p ∧
        data.incidence.proposition1217LowerEndpoint U (bonds c).val q ∧
        data.incidence.proposition1218PostCutSameLowerComponent U p q) := by
    constructor
    · rintro ⟨p, q, first, last, path⟩
      exact ⟨(atoms p).val, (atoms q).val, (lowerEndpoint b p).mp first, (lowerEndpoint c q).mp last,
        (p1218_actual_fixed_sameLowerComponent_iff data wf regular hbond U p q).mp path⟩
    · rintro ⟨p, q, first, last, path⟩
      obtain ⟨pNative, pDecode⟩ := lowerLift p first.1
      obtain ⟨qNative, qDecode⟩ := lowerLift q last.1
      refine ⟨pNative, qNative, (lowerEndpoint b pNative).mpr (pDecode.symm ▸ first),
        (lowerEndpoint c qNative).mpr (qDecode.symm ▸ last), ?_⟩
      apply (p1218_actual_fixed_sameLowerComponent_iff data wf regular hbond U pNative qNative).mpr
      change data.incidence.proposition1218PostCutSameLowerComponent U (atoms pNative).val (atoms qNative).val
      rw [pDecode, qDecode]
      exact path
  have degree (r : fixed.incidence.Atom) :
      fixed.incidence.degreeIn W.state r = data.incidence.degreeIn U.state (atoms r).val := by
    change fixed.incidence.degreeIn Finset.univ r = _
    have law := p1218_actual_fixed_degree_sdiff data wf regular U.state ∅ r (Finset.notMem_empty _)
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
  have degreeThree : ∀ b, (∃ q, fixed.incidence.proposition1217LowerEndpoint W b.val q ∧
      ∃ r, fixed.incidence.proposition1217SameLowerComponent W r q ∧ fixed.incidence.degreeIn W.state r = 3) ↔
    ∃ q, data.incidence.proposition1217LowerEndpoint U (bonds b).val q ∧
      ∃ r, data.incidence.proposition1218PostCutSameLowerComponent U r q ∧ data.incidence.degreeIn U.state r = 3 := by
    intro b
    constructor
    · rintro ⟨q, endpoint, r, path, three⟩
      exact ⟨(atoms q).val, (lowerEndpoint b q).mp endpoint, (atoms r).val,
        (p1218_actual_fixed_sameLowerComponent_iff data wf regular hbond U r q).mp path,
        (degree r).symm.trans three⟩
    · rintro ⟨q, endpoint, r, path, three⟩
      obtain ⟨qNative, qDecode⟩ := lowerLift q endpoint.1
      obtain ⟨rNative, rDecode⟩ := lowerLift r path.1
      refine ⟨qNative, (lowerEndpoint b qNative).mpr (qDecode.symm ▸ endpoint), rNative, ?_, ?_⟩
      · apply (p1218_actual_fixed_sameLowerComponent_iff data wf regular hbond U rNative qNative).mpr
        change data.incidence.proposition1218PostCutSameLowerComponent U (atoms rNative).val (atoms qNative).val
        rw [rDecode, qDecode]
        exact path
      · rw [degree, rDecode]
        exact three

  refine ⟨bonds, literal, range, lowerEndpoint, ud, ?_⟩
  intro b
  constructor
  · rintro ⟨connection, pair | three⟩
    · obtain ⟨e, different, companion, path⟩ := pair
      let c : fixed.incidence.BondEdge := ⟨e, ud_bond_form companion⟩
      refine ⟨(ud b).mp connection, Or.inl ⟨(bonds c).val, ?_, (ud c).mp companion,
        (connected b c).mp path⟩⟩
      intro equal
      exact different (congrArg Subtype.val (bonds.injective (Subtype.ext equal)))
    · exact ⟨(ud b).mp connection, Or.inr ((degreeThree b).mp three)⟩
  · rintro ⟨connection, pair | three⟩
    · obtain ⟨e, different, companion, path⟩ := pair
      let original : data.incidence.BondEdge := ⟨e, ud_bond_form companion⟩
      obtain ⟨c, equal⟩ := (range original).mpr companion.1
      have literalCompanion : (bonds c).val = e := congrArg Subtype.val equal
      refine ⟨(ud b).mpr connection, Or.inl ⟨c.val, ?_, ?_, ?_⟩⟩
      · intro same
        exact different (literalCompanion.symm.trans (congrArg
          (fun edge => (bonds edge).val) (Subtype.ext same)))
      · apply (ud c).mpr
        simpa only [literalCompanion] using companion
      · apply (connected b c).mpr
        simpa only [literalCompanion] using path
    · exact ⟨(ud b).mpr connection, Or.inr ((degreeThree b).mpr three)⟩

end Boltzmann.Molecule.RawIncidence
