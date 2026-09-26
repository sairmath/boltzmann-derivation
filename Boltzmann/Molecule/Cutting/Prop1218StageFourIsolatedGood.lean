import Boltzmann.Molecule.Cutting.Prop1218StageFourIsolatedStructure
import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeGoodLoss

/-!
# Good UD connections survive an actual isolated-upper removal

The unchanged lower atoms and their exact induced components retain all
lower witnesses. Empty boundary forces every original UD bond to remain,
including every companion of a good connection. The actual native good
connections therefore retain the complete original count.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

private theorem isolated_bond_range
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let ports := generalCutOutputPortEquiv data wf Aᶜ true
    ∃ bonds : free.incidence.BondEdge ↪ data.incidence.BondEdge,
      (∀ b, (atoms (native.parentAtom b)).val = hbond.parentAtom (bonds b)) ∧
      (∀ b, (atoms (native.childAtom b)).val = hbond.childAtom (bonds b)) ∧
      (∀ b, (bonds b).val = data.incidence.portEdge (ports (native.portOnSide b .bottom)).val) ∧
      (∀ original, (∃ b, bonds b = original) ↔
        hbond.parentAtom original ∈ Aᶜ ∧ hbond.childAtom original ∈ Aᶜ) := by
  classical
  intro free native atoms ports
  obtain ⟨bonds, parents, children, literal⟩ := p1218_stageFour_isolated_bond_embedding data wf hbond A boundary
  refine ⟨bonds, parents, children, literal, ?_⟩
  intro original
  constructor
  · rintro ⟨b, rfl⟩
    rw [← parents, ← children]
    exact ⟨of_decide_eq_true (atoms (native.parentAtom b)).property,
      of_decide_eq_true (atoms (native.childAtom b)).property⟩
  · rintro ⟨parent, child⟩
    obtain ⟨b, bottom, _, _, _⟩ := p1218_actual_free_selected_bond data wf hbond Aᶜ original parent child
    refine ⟨b, Subtype.ext ?_⟩
    rw [literal]
    change data.incidence.portEdge (ports (native.portOnSide b .bottom)).val = original.val
    rw [bottom]
    exact hbond.portEdge_portOnSide original .bottom

private theorem isolated_sameBondComponent_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (S : Finset data.incidence.Atom) (inside : S ⊆ Aᶜ) :
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ S)
    let equiv := p1218_actual_free_atomIn_equiv data wf Aᶜ S inside
    ∀ a b : free.incidence.AtomIn B,
      free.incidence.SameBondComponentWithin B a b ↔
        data.incidence.SameBondComponentWithin S (equiv a) (equiv b) := by
  classical
  intro free atoms B equiv a b
  have adjacent (a b : free.incidence.AtomIn B) :
      free.incidence.BondAdjacent a.val b.val ↔ data.incidence.BondAdjacent (equiv a).val (equiv b).val := by
    change (free.incidence.Parent a.val b.val ∨ free.incidence.Parent b.val a.val) ↔
      (data.incidence.Parent (atoms a.val).val (atoms b.val).val ∨
        data.incidence.Parent (atoms b.val).val (atoms a.val).val)
    rw [p1218_stageFour_isolated_parent_iff data wf hbond A boundary,
      p1218_stageFour_isolated_parent_iff data wf hbond A boundary]
  constructor
  · intro connected
    induction connected with
    | rel a b edge => exact Relation.EqvGen.rel _ _ ((adjacent a b).mp edge)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  · have reverse : ∀ c d : data.incidence.AtomIn S,
        data.incidence.SameBondComponentWithin S c d →
          free.incidence.SameBondComponentWithin B (equiv.symm c) (equiv.symm d) := by
      intro c d connected
      induction connected with
      | rel c d edge =>
          apply Relation.EqvGen.rel
          apply (adjacent (equiv.symm c) (equiv.symm d)).mpr
          simpa only [Equiv.apply_symm_apply] using edge
      | refl c => exact Relation.EqvGen.refl _
      | symm c d _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans c d f _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
    intro connected
    simpa only [Equiv.symm_apply_apply] using reverse (equiv a) (equiv b) connected

/-- Upper fixed removal preserves exactly the lower-component relation
of the actual native UD partition. -/
private theorem isolated_sameLowerComponent_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    ∀ a b : free.incidence.Atom,
      free.incidence.proposition1217SameLowerComponent W a b ↔
        data.incidence.proposition1217SameLowerComponent U (atoms a).val (atoms b).val := by
  classical
  intro free atoms W a b
  have retained : U.lower ⊆ Aᶜ := fun q member => Finset.mem_compl.mpr
    (fun removed => Finset.disjoint_left.mp U.disjoint_parts (inside removed) member)
  constructor
  · rintro ⟨first, last, connected⟩
    exact ⟨(Finset.mem_filter.mp first).2, (Finset.mem_filter.mp last).2,
      (isolated_sameBondComponent_iff data wf hbond A boundary U.lower retained
        ⟨a, first⟩ ⟨b, last⟩).mp connected⟩
  · rintro ⟨first, last, connected⟩
    have firstNative : a ∈ W.lower := Finset.mem_filter.mpr ⟨Finset.mem_univ _, first⟩
    have lastNative : b ∈ W.lower := Finset.mem_filter.mpr ⟨Finset.mem_univ _, last⟩
    exact ⟨firstNative, lastNative,
      (isolated_sameBondComponent_iff data wf hbond A boundary U.lower retained
        ⟨a, firstNative⟩ ⟨b, lastNative⟩).mpr connected⟩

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
private theorem isolated_connections
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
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
  obtain ⟨bonds, parents, children, literal, range⟩ := isolated_bond_range data wf hbond A boundary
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
        (isolated_sameLowerComponent_iff data wf hbond U whole A inside boundary p q).mp path⟩
    · rintro ⟨p, q, first, last, path⟩
      obtain ⟨pNative, pDecode⟩ := lowerLift p first.1
      obtain ⟨qNative, qDecode⟩ := lowerLift q last.1
      refine ⟨pNative, qNative, (lowerEndpoint b pNative).mpr (pDecode.symm ▸ first),
        (lowerEndpoint c qNative).mpr (qDecode.symm ▸ last), ?_⟩
      apply (isolated_sameLowerComponent_iff data wf hbond U whole A inside boundary pNative qNative).mpr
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
      (isolated_sameLowerComponent_iff data wf hbond U whole A inside boundary r q).mp path,
      (degree r).symm.trans three⟩
  · rintro ⟨q, endpoint, r, path, three⟩
    obtain ⟨qNative, qDecode⟩ := lowerLift q endpoint.1
    obtain ⟨rNative, rDecode⟩ := lowerLift r path.1
    refine ⟨qNative, (lowerEndpoint b qNative).mpr (qDecode.symm ▸ endpoint), rNative, ?_, ?_⟩
    · apply (isolated_sameLowerComponent_iff data wf hbond U whole A inside boundary rNative qNative).mpr
      change data.incidence.proposition1217SameLowerComponent U (atoms rNative).val (atoms qNative).val
      rw [rDecode, qDecode]
      exact path
    · rw [degree, rDecode]
      exact three

private theorem ud_bond_form {M : RawIncidence} {U : M.proposition1217UD}
    {e : M.Edge} (connection : M.proposition1217IsUDConnection U e) : M.edgeForm e = .bond := by
  obtain ⟨_, _, _, _, _, via | via⟩ := connection <;> exact via.1

private theorem good_bond_card {M : RawIncidence} (U : M.proposition1217UD) :
    (Finset.univ.filter (fun b : M.BondEdge => M.proposition1217IsGoodUDConnection U b.val)).card =
      (M.proposition1218GoodUDConnections U).card := by
  classical
  refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
  · intro b member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp member).2⟩
  · intro a _ b _ equal
    exact Subtype.ext equal
  · intro e member
    have good := (Finset.mem_filter.mp member).2
    exact ⟨⟨e, ud_bond_form good.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, good⟩, rfl⟩

/-- Removing an isolated upper subset loses no GoodUD connections on the
actual standalone free output. Every original companion survives too. -/
theorem p1218_stageFour_isolated_goodUD_le
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    (data.incidence.proposition1218GoodUDConnections U).card ≤
      (free.incidence.proposition1218GoodUDConnections W).card := by
  classical
  intro free W
  let M := data.incidence
  obtain ⟨bonds, _, range, _, ud, connected, degreeThree⟩ :=
    isolated_connections data wf hbond U whole A inside boundary
  have retained (c : M.BondEdge) (connection : M.proposition1217IsUDConnection U c.val) :
      ∃ b, bonds b = c := by
    apply (range c).mpr
    obtain ⟨intact, p, upper, q, lower, via⟩ := connection
    have qOutside : q ∉ A := fun removed => Finset.disjoint_left.mp U.disjoint_parts (inside removed) lower
    have pOutside : p ∉ A := by
      intro removed
      have member : c ∈ M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) := by
        apply (M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) c).mpr
        refine ⟨?_, whole ▸ intact⟩
        rcases via with via | via
        · rw [← hbond.eq_parentAtom_of_parentVia via, ← hbond.eq_childAtom_of_parentVia via]
          exact Or.inl ⟨removed, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, qOutside⟩⟩
        · rw [← hbond.eq_parentAtom_of_parentVia via, ← hbond.eq_childAtom_of_parentVia via]
          exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, qOutside⟩, removed⟩
      exact Finset.notMem_empty c (boundary ▸ member)
    rcases via with via | via
    · rw [← hbond.eq_parentAtom_of_parentVia via, ← hbond.eq_childAtom_of_parentVia via]
      exact ⟨Finset.mem_compl.mpr pOutside, Finset.mem_compl.mpr qOutside⟩
    · rw [← hbond.eq_parentAtom_of_parentVia via, ← hbond.eq_childAtom_of_parentVia via]
      exact ⟨Finset.mem_compl.mpr qOutside, Finset.mem_compl.mpr pOutside⟩
  let old := Finset.univ.filter (fun c : M.BondEdge => M.proposition1217IsGoodUDConnection U c.val)
  let fresh := Finset.univ.filter (fun b : free.incidence.BondEdge => free.incidence.proposition1217IsGoodUDConnection W b.val)
  have saved : old ⊆ fresh.map bonds := by
    intro c member
    have good := (Finset.mem_filter.mp member).2
    obtain ⟨b, same⟩ := retained c good.1
    have nativeUD := (ud b).mpr (same.symm ▸ good.1)
    apply Finset.mem_map.mpr
    refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, nativeUD, ?_⟩, same⟩
    rcases good.2 with ⟨other, distinct, otherUD, path⟩ | three
    · let otherBond : M.BondEdge := ⟨other, ud_bond_form otherUD⟩
      obtain ⟨otherNative, otherSame⟩ := retained otherBond otherUD
      refine Or.inl ⟨otherNative.val, ?_, (ud otherNative).mpr (otherSame.symm ▸ otherUD),
        (connected b otherNative).mpr ?_⟩
      · intro equal
        have image := congrArg bonds (Subtype.ext equal : otherNative = b)
        exact distinct (congrArg Subtype.val (otherSame.symm.trans (image.trans same)))
      · rw [same, otherSame]
        exact path
    · exact Or.inr ((degreeThree b).mpr (same.symm ▸ three))
  calc
    (M.proposition1218GoodUDConnections U).card = old.card := (good_bond_card U).symm
    _ ≤ (fresh.map bonds).card := Finset.card_le_card saved
    _ = fresh.card := Finset.card_map bonds
    _ = (free.incidence.proposition1218GoodUDConnections W).card := good_bond_card W

end Boltzmann.Molecule.RawIncidence
