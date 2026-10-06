module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeConnections
public import Boltzmann.Molecule.Cutting.Prop1218StageBounds

/-!
# At most two good connections lost in an actual Stage 4 fixed cut

Only the unique boundary can be a removed UD bond. An old good surviving
bond that becomes non-good must have used that boundary as its companion;
its degree-three witness, if any, would survive. Two such surviving bonds
would be connected to each other through the unchanged lower component,
so they cannot both become non-good. The counting uses actual bond images.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

private theorem ud_bond_form {M : RawIncidence} {U : M.proposition1217UD}
    {e : M.Edge} (connection : M.proposition1217IsUDConnection U e) : M.edgeForm e = .bond := by
  obtain ⟨_, _, _, _, _, via | via⟩ := connection <;> exact via.1

private theorem lower_endpoint_unique {M : RawIncidence}
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    {e : M.Edge} {q r : M.Atom}
    (first : M.proposition1217LowerEndpoint U e q)
    (last : M.proposition1217LowerEndpoint U e r) : q = r := by
  obtain ⟨qLower, a, aUpper, first | first⟩ := first
  <;> obtain ⟨rLower, b, bUpper, last | last⟩ := last
  · exact (hbond.eq_childAtom_of_parentVia first).trans (hbond.eq_childAtom_of_parentVia last).symm
  · have equal : a = r :=
      (hbond.eq_parentAtom_of_parentVia first).trans (hbond.eq_parentAtom_of_parentVia last).symm
    exact False.elim (Finset.disjoint_left.mp U.disjoint_parts aUpper (equal.symm ▸ rLower))
  · have equal : q = b :=
      (hbond.eq_parentAtom_of_parentVia first).trans (hbond.eq_parentAtom_of_parentVia last).symm
    exact False.elim (Finset.disjoint_left.mp U.disjoint_parts (equal.symm ▸ bUpper) qLower)
  · exact (hbond.eq_parentAtom_of_parentVia first).trans (hbond.eq_parentAtom_of_parentVia last).symm

private theorem connected_via_common {M : RawIncidence}
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD} {a b e : M.Edge}
    (first : M.proposition1217ConnectedViaLower U a e)
    (last : M.proposition1217ConnectedViaLower U b e) :
    M.proposition1217ConnectedViaLower U a b := by
  obtain ⟨p, q, aEnd, eEnd, hp, hq, firstPath⟩ := first
  obtain ⟨r, s, bEnd, eEnd', hr, hs, lastPath⟩ := last
  have equal : s = q := lower_endpoint_unique hbond eEnd' eEnd
  subst s
  exact ⟨p, r, aEnd, bEnd, hp, hr,
    Relation.EqvGen.trans _ _ _ firstPath (Relation.EqvGen.symm _ _ lastPath)⟩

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

/-- A unique-boundary upper fixed cut loses at most two actual good UD
connections. If its unique boundary is not a UD connection, it loses none.
The new count is on the genuine standalone free-output molecule. -/
theorem p1218_stageFour_free_goodUD_loss
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    (data.incidence.proposition1218GoodUDConnections U).card ≤
      (free.incidence.proposition1218GoodUDConnections W).card +
        if data.incidence.proposition1217IsUDConnection U e.val then 2 else 0 := by
  classical
  intro free W
  let M := data.incidence
  obtain ⟨bonds, _, range, _, ud, connected, degreeThree⟩ :=
    p1218_stageFour_free_connections data wf hbond U whole A inside boundary
  have retained (c : M.BondEdge) (connection : M.proposition1217IsUDConnection U c.val)
      (different : c ≠ e) : ∃ b, bonds b = c := by
    apply (range c).mpr
    obtain ⟨intact, p, upper, q, lower, via⟩ := connection
    have qOutside : q ∉ A := fun removed => Finset.disjoint_left.mp U.disjoint_parts (inside removed) lower
    have pOutside : p ∉ A := by
      intro removed
      have member : c ∈ M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) := by
        apply (M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) c).mpr
        refine ⟨?_, ?_⟩
        · rcases via with via | via
          · rw [← hbond.eq_parentAtom_of_parentVia via, ← hbond.eq_childAtom_of_parentVia via]
            exact Or.inl ⟨removed, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, qOutside⟩⟩
          · rw [← hbond.eq_parentAtom_of_parentVia via, ← hbond.eq_childAtom_of_parentVia via]
            exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, qOutside⟩, removed⟩
        · exact whole ▸ intact
      exact different (Finset.mem_singleton.mp (boundary ▸ member))
    rcases via with via | via
    · rw [← hbond.eq_parentAtom_of_parentVia via, ← hbond.eq_childAtom_of_parentVia via]
      exact ⟨Finset.mem_compl.mpr pOutside, Finset.mem_compl.mpr qOutside⟩
    · rw [← hbond.eq_parentAtom_of_parentVia via, ← hbond.eq_childAtom_of_parentVia via]
      exact ⟨Finset.mem_compl.mpr qOutside, Finset.mem_compl.mpr pOutside⟩
  let old := Finset.univ.filter (fun c : M.BondEdge => M.proposition1217IsGoodUDConnection U c.val)
  let fresh := Finset.univ.filter (fun b : free.incidence.BondEdge => free.incidence.proposition1217IsGoodUDConnection W b.val)
  let saved := fresh.map bonds
  let lost := old \ saved
  have noGood (c : M.BondEdge) (member : c ∈ lost) (b : free.incidence.BondEdge) (same : bonds b = c) :
      ¬ free.incidence.proposition1217IsGoodUDConnection W b.val := by
    intro good
    exact (Finset.mem_sdiff.mp member).2 (Finset.mem_map.mpr ⟨b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, good⟩, same⟩)
  have lostCompanion (c : M.BondEdge) (member : c ∈ lost) (different : c ≠ e) :
      M.proposition1217IsUDConnection U e.val ∧ M.proposition1217ConnectedViaLower U c.val e.val := by
    have good := (Finset.mem_filter.mp (Finset.mem_sdiff.mp member).1).2
    obtain ⟨b, same⟩ := retained c good.1 different
    have nativeUD : free.incidence.proposition1217IsUDConnection W b.val :=
      (ud b).mpr (same.symm ▸ good.1)
    rcases good.2 with ⟨other, distinct, otherUD, path⟩ | three
    · let otherBond : M.BondEdge := ⟨other, ud_bond_form otherUD⟩
      by_cases removed : otherBond = e
      · exact ⟨(congrArg Subtype.val removed) ▸ otherUD, (congrArg Subtype.val removed) ▸ path⟩
      · obtain ⟨otherNative, otherSame⟩ := retained otherBond otherUD removed
        have nativeDifferent : otherNative.val ≠ b.val := by
          intro equal
          have image := congrArg bonds (Subtype.ext equal : otherNative = b)
          have original : otherBond = c := otherSame.symm.trans (image.trans same)
          exact distinct (congrArg Subtype.val original)
        apply False.elim
        apply noGood c member b same
        refine ⟨nativeUD, Or.inl ⟨otherNative.val, nativeDifferent, (ud otherNative).mpr ?_,
          (connected b otherNative).mpr ?_⟩⟩
        · exact otherSame.symm ▸ otherUD
        · rw [same, otherSame]
          exact path
    · exact False.elim (noGood c member b same
        ⟨nativeUD, Or.inr ((degreeThree b).mpr (same.symm ▸ three))⟩)
  have survivorsLost : (lost.erase e).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro c hc d hd
    obtain ⟨cNe, cLost⟩ := Finset.mem_erase.mp hc
    obtain ⟨dNe, dLost⟩ := Finset.mem_erase.mp hd
    by_contra distinct
    have cGood := (Finset.mem_filter.mp (Finset.mem_sdiff.mp cLost).1).2
    have dGood := (Finset.mem_filter.mp (Finset.mem_sdiff.mp dLost).1).2
    obtain ⟨b, same⟩ := retained c cGood.1 cNe
    obtain ⟨other, otherSame⟩ := retained d dGood.1 dNe
    apply noGood c cLost b same
    refine ⟨(ud b).mpr (same.symm ▸ cGood.1), Or.inl ⟨other.val, ?_,
      (ud other).mpr (otherSame.symm ▸ dGood.1), (connected b other).mpr ?_⟩⟩
    · intro equal
      have images := congrArg bonds (Subtype.ext equal : other = b)
      exact distinct (same.symm.trans (images.symm.trans otherSame))
    · rw [same, otherSame]
      exact connected_via_common hbond (lostCompanion c cLost cNe).2 (lostCompanion d dLost dNe).2
  have lostBound : lost.card ≤ if M.proposition1217IsUDConnection U e.val then 2 else 0 := by
    by_cases boundaryUD : M.proposition1217IsUDConnection U e.val
    · rw [ite_eq_left boundaryUD]
      by_cases member : e ∈ lost
      · have card := Finset.card_erase_add_one member
        omega
      · rw [Finset.erase_eq_of_notMem member] at survivorsLost
        omega
    · rw [ite_eq_right boundaryUD]
      apply Nat.le_zero.mpr
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c member
      by_cases equal : c = e
      · subst c
        exact boundaryUD (Finset.mem_filter.mp (Finset.mem_sdiff.mp member).1).2.1
      · exact boundaryUD (lostCompanion c member equal).1
  have count : old.card ≤ saved.card + lost.card :=
    proposition1218_card_le_survivors_add_lost (show old \ lost ⊆ saved from by
      intro c member
      by_contra outside
      exact (Finset.mem_sdiff.mp member).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp member).1, outside⟩))
  have savedCard : saved.card = fresh.card := Finset.card_map bonds
  have oldCard : old.card = (M.proposition1218GoodUDConnections U).card := good_bond_card U
  have freshCard : fresh.card = (free.incidence.proposition1218GoodUDConnections W).card := good_bond_card W
  rw [oldCard, savedCard, freshCard] at count
  exact count.trans (Nat.add_le_add_left lostBound _)

end Boltzmann.Molecule.RawIncidence
