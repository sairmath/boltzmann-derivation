module

public import Boltzmann.Molecule.Cutting.Prop1218StageOneCleanup
public import Boltzmann.Molecule.Cutting.Prop1218GoodConnections

/-!
# Section 13.5, Stage 1: cleanup loses no further UD connections

Source: arXiv:2408.07818v3, printed pages 166--167, Figure 63 and Stage 1.
The degree-two cleanup after the selected two-connection cuts does not break
any maximal ov-segment supporting a remaining UD connection.  This is proved
from the actual partition invariant, regularity and the C/O port structure,
and then propagated along the existing finite cleanup execution.

This file does not bound the connections lost by the initial selected cuts.
It proves that the subsequent cleanup adds no loss.  Its final consumer
constructs a terminal cleanup and derives canonical structure and retention
internally, using the previously established canonical cleanup producer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- At a degree-two C-atom with no top fixed end, every bottom port is fixed. -/
theorem p1218_bottomPort_fixed_of_degreeTwo_noTop
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S X : Finset M.Atom} (noTop : M.NoCTopFixedEndIn S X)
    {n : M.Atom} (member : n ∈ X) (kind : M.atomKind n = .C)
    (degree : M.degreeIn S n = 2) {r : M.Port}
    (atom : M.portAtom r = n) (side : M.portSide r = .bottom) :
    M.portForm S r = .nonemptyEnd .fixed := by
  classical
  have count : (M.fixedPortsIn S n).card = 2 := by
    have total := M.degreeIn_add_card_fixedPortsIn htop hbottom S n
    omega
  have subset : M.fixedPortsIn S n ⊆ M.bottomPortsAt n := by
    intro p hp
    rw [mem_fixedPortsIn] at hp
    refine (M.mem_bottomPortsAt n p).mpr ⟨hp.1, ?_⟩
    cases hpSide : M.portSide p with
    | bottom => rfl
    | top => exact False.elim (noTop p (hp.1 ▸ member) (hp.1 ▸ kind) hpSide hp.2)
  have equal : M.fixedPortsIn S n = M.bottomPortsAt n := by
    apply Finset.eq_of_subset_of_card_le subset
    rw [count, M.card_bottomPortsAt hbottom n]
  have memberPort : r ∈ M.fixedPortsIn S n := by
    rw [equal]
    exact (M.mem_bottomPortsAt n r).mpr ⟨atom, side⟩
  exact ((M.mem_fixedPortsIn S n r).mp memberPort).2

/-- The corresponding fact for a lower C-atom with no bottom fixed end. -/
theorem p1218_topPort_fixed_of_degreeTwo_noBottom
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S X : Finset M.Atom} (noBottom : M.NoCBottomFixedEndIn S X)
    {n : M.Atom} (member : n ∈ X) (kind : M.atomKind n = .C)
    (degree : M.degreeIn S n = 2) {r : M.Port}
    (atom : M.portAtom r = n) (side : M.portSide r = .top) :
    M.portForm S r = .nonemptyEnd .fixed := by
  classical
  have count : (M.fixedPortsIn S n).card = 2 := by
    have total := M.degreeIn_add_card_fixedPortsIn htop hbottom S n
    omega
  have subset : M.fixedPortsIn S n ⊆ M.topPortsAt n := by
    intro p hp
    rw [mem_fixedPortsIn] at hp
    refine (M.mem_topPortsAt n p).mpr ⟨hp.1, ?_⟩
    cases hpSide : M.portSide p with
    | top => rfl
    | bottom =>
        exact False.elim (noBottom p (hp.1 ▸ member) (hp.1 ▸ kind) hpSide hp.2)
  have equal : M.fixedPortsIn S n = M.topPortsAt n := by
    apply Finset.eq_of_subset_of_card_le subset
    rw [count, M.card_topPortsAt htop n]
  have memberPort : r ∈ M.fixedPortsIn S n := by
    rw [equal]
    exact (M.mem_topPortsAt n r).mpr ⟨atom, side⟩
  exact ((M.mem_fixedPortsIn S n r).mp memberPort).2

/-- An intact segment joining the two parts contains no degree-two atom.
For O-atoms the serial partner would be fixed on this intact segment.  For
C-atoms the allowed nonfixed side would create a forbidden lower-to-upper
ov-parent.  All these assertions concern the current surviving state. -/
theorem p1218_degreeTwo_not_mem_crossing_segment
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (inv : M.proposition1218StageOneInvariant hbond U)
    {e : M.Edge} (intact : M.SegmentIntact U.state e)
    {x y : M.Atom} (upper : x ∈ U.upper) (lower : y ∈ U.lower)
    (xSegment : x ∈ M.segmentAtoms e) (ySegment : y ∈ M.segmentAtoms e)
    {n : M.Atom} (member : n ∈ U.state) (degree : M.degreeIn U.state n = 2) :
    n ∉ M.segmentAtoms e := by
  classical
  intro nSegment
  have distinct : x ≠ y := by
    intro equal
    exact Finset.disjoint_left.mp U.disjoint_parts upper (equal.symm ▸ lower)
  obtain ⟨r, rAtom, same⟩ := (M.mem_segmentAtoms e n).mp nSegment
  have rNonfixed := M.portForm_ne_fixed_on_segment hpath hreg intact
    xSegment ySegment distinct same
  have rIntact : M.SegmentIntact U.state (M.portEdge r) :=
    (M.segmentIntact_congr U.state same).mp intact
  cases kind : M.atomKind n with
  | O =>
      obtain ⟨q, serial, fixed⟩ := M.serialPartner_fixed_of_degreeIn_two
        hpath hacyclic hreg htop hbottom member kind degree rAtom rNonfixed
      have qSame : M.SameMaximalOvSegment e (M.portEdge q) :=
        same.trans (M.sameMaximalOvSegment_of_serialPortsAt (rAtom ▸ kind) serial)
      exact M.portForm_ne_fixed_on_segment hpath hreg intact
        xSegment ySegment distinct qSame fixed
  | C =>
      have parts : n ∈ U.upper ∪ U.lower := U.union_eq.symm ▸ member
      rcases Finset.mem_union.mp parts with nUpper | nLower
      · have rTop : M.portSide r = .top := by
          cases side : M.portSide r with
          | top => rfl
          | bottom =>
              exact False.elim (rNonfixed
                (p1218_bottomPort_fixed_of_degreeTwo_noTop htop hbottom
                  inv.noTop nUpper kind degree rAtom side))
        have yNe : y ≠ M.portAtom r := by
          intro equal
          have yn : y = n := equal.trans rAtom
          exact Finset.disjoint_left.mp U.disjoint_parts nUpper (yn ▸ lower)
        have ySegmentR : y ∈ M.segmentAtoms (M.portEdge r) := by
          rw [← M.segmentAtoms_congr same]
          exact ySegment
        have sees := M.seesAtom_of_cAtom_top hpath rTop (rAtom ▸ kind) ySegmentR yNe
        obtain ⟨q, qAtom, qBottom, rqSame, qSees⟩ :=
          M.exists_bottom_port_of_seesAtom_top rTop sees
        have reverse : M.OvParentIn U.state y n := by
          refine ⟨q, qAtom, qBottom,
            (M.segmentIntact_congr U.state rqSame).mp rIntact, ?_, ?_⟩
          · intro equal
            exact yNe (equal.symm.trans rAtom.symm)
          · simpa only [rAtom] using qSees
        exact p1218_not_ovParentIn_lower_upper hpath inv.noReverse lower nUpper reverse
      · have rBottom : M.portSide r = .bottom := by
          cases side : M.portSide r with
          | bottom => rfl
          | top =>
              exact False.elim (rNonfixed
                (p1218_topPort_fixed_of_degreeTwo_noBottom htop hbottom
                  inv.noBottom nLower kind degree rAtom side))
        have xNe : x ≠ M.portAtom r := by
          intro equal
          have xn : x = n := equal.trans rAtom
          exact Finset.disjoint_left.mp U.disjoint_parts upper (xn.symm ▸ nLower)
        have xSegmentR : x ∈ M.segmentAtoms (M.portEdge r) := by
          rw [← M.segmentAtoms_congr same]
          exact xSegment
        have sees := M.seesAtom_of_cAtom_bottom hpath rBottom (rAtom ▸ kind) xSegmentR xNe
        have reverse : M.OvParentIn U.state n x :=
          ⟨r, rAtom, rBottom, rIntact, by simpa only [rAtom] using xNe, sees⟩
        exact p1218_not_ovParentIn_lower_upper hpath inv.noReverse nLower upper reverse

/-- In particular, no degree-two cleanup atom lies on the intact maximal
ov-segment of any current UD connection. -/
theorem p1218_degreeTwo_not_mem_ud_segment
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (inv : M.proposition1218StageOneInvariant hbond U)
    {e : M.Edge} (connection : M.proposition1217IsUDConnection U e)
    {n : M.Atom} (member : n ∈ U.state) (degree : M.degreeIn U.state n = 2) :
    n ∉ M.segmentAtoms e := by
  obtain ⟨intact, x, upper, y, lower, endpoints⟩ := connection
  obtain ⟨xSegment, ySegment⟩ := p1218_endpoints_mem_segmentAtoms endpoints
  exact p1218_degreeTwo_not_mem_crossing_segment hpath hacyclic hreg htop hbottom
    inv intact upper lower xSegment ySegment member degree

/-- The actual singleton cleanup cut retains the entire connection segment. -/
theorem p1218_ud_segmentIntact_after_degreeTwo
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (inv : M.proposition1218StageOneInvariant hbond U)
    {e : M.Edge} (connection : M.proposition1217IsUDConnection U e)
    {n : M.Atom} (member : n ∈ U.state) (degree : M.degreeIn U.state n = 2) :
    M.SegmentIntact (U.afterFreeCut {n}).state e := by
  classical
  have untouched := p1218_degreeTwo_not_mem_ud_segment hpath hacyclic hreg htop hbottom
    inv connection member degree
  intro a segment
  change a ∈ U.state \ {n}
  refine Finset.mem_sdiff.mpr ⟨connection.1 segment, ?_⟩
  intro cut
  exact untouched ((Finset.mem_singleton.mp cut) ▸ segment)

/-- A degree-two singleton cut retains every current UD connection, with
both endpoint memberships produced from intactness in the constructed state. -/
theorem proposition1218_udConnection_after_degreeTwo
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (inv : M.proposition1218StageOneInvariant hbond U)
    {e : M.Edge} (connection : M.proposition1217IsUDConnection U e)
    {n : M.Atom} (member : n ∈ U.state) (degree : M.degreeIn U.state n = 2) :
    M.proposition1217IsUDConnection (U.afterFreeCut {n}) e :=
  p1218_udConnection_of_intact_cut rfl rfl connection
    (p1218_ud_segmentIntact_after_degreeTwo hpath hacyclic hreg htop hbottom
      inv connection member degree)

/-- Every segment carrying an initial UD connection stays intact along the
actual cleanup trace.  The invariant and connection are propagated at each
recorded singleton cut, not assumed for the final state. -/
theorem proposition1218_ud_segmentIntact_of_degreeTwoRun
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed}
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (run : M.Section15MaintrDegreeTwoRun A S cuts T) :
    ∀ U : M.proposition1217UD, U.state = S →
      M.proposition1218StageOneInvariant hbond U →
      ∀ e : M.Edge, M.proposition1217IsUDConnection U e → M.SegmentIntact T e := by
  classical
  induction run with
  | nil S =>
      intro U state _ e connection
      exact state ▸ connection.1
  | @cons S T n rest member degree tail ih =>
      intro U state inv e connection
      have nMember : n ∈ U.state := state.symm ▸ (Finset.mem_inter.mp member).2
      have nDegree : M.degreeIn U.state n = 2 := state.symm ▸ degree
      let next := U.afterFreeCut {n}
      have nextState : next.state = S \ {n} := by
        change U.state \ {n} = S \ {n}
        rw [state]
      have nextInv : M.proposition1218StageOneInvariant hbond next :=
        inv.erase_degreeTwo hpath hacyclic hreg htop hbottom nMember nDegree
      have nextConnection : M.proposition1217IsUDConnection next e :=
        proposition1218_udConnection_after_degreeTwo hpath hacyclic hreg htop hbottom
          inv connection nMember nDegree
      exact ih next nextState nextInv e nextConnection

/-- The actual final partition of any cleanup run retains all its initial
UD connections.  Only the exact layer identities, not a connectivity or
retention certificate, identify the supplied partition with the run output. -/
theorem proposition1218_udConnection_of_degreeTwoRun
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {before after : M.proposition1217UD}
    (inv : M.proposition1218StageOneInvariant hbond before)
    {A : Finset M.Atom} {cuts : List M.Atom}
    (run : M.Section15MaintrDegreeTwoRun A before.state cuts after.state)
    (upper : after.upper = before.upper ∩ after.state)
    (lower : after.lower = before.lower ∩ after.state)
    {e : M.Edge} (connection : M.proposition1217IsUDConnection before e) :
    M.proposition1217IsUDConnection after e :=
  p1218_udConnection_of_intact_cut upper lower connection
    (proposition1218_ud_segmentIntact_of_degreeTwoRun hpath hacyclic hreg htop hbottom
      run before rfl inv e connection)

/-- The Stage 1 terminal cleanup is constructed with canonical structure and
retains all initial UD and good-UD connections.  This is the no-additional-loss
consumer after the selected two-connection prefix.  Canonical output and
retained connections are conclusions of this same actual run. -/
theorem proposition1218_stageOneCleanup_exists_retaining
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (inv : M.proposition1218StageOneInvariant hbond U) :
    ∃ (cuts : List M.Atom) (V : M.proposition1217UD),
      M.Section15MaintrDegreeTwoRun U.state U.state cuts V.state ∧
      V.state = U.state \ cuts.toFinset ∧ V.upper = U.upper ∩ V.state ∧
      V.lower = U.lower ∩ V.state ∧ M.proposition1217IsCanonicalUD hbond V ∧
      (∀ e : M.Edge, M.proposition1217IsUDConnection U e →
        M.proposition1217IsUDConnection V e) ∧
      (∀ e : M.Edge, M.proposition1217IsGoodUDConnection U e →
        M.proposition1217IsGoodUDConnection V e) ∧
      cuts.Nodup ∧ cuts.length ≤ U.state.card := by
  obtain ⟨cuts, V, run, state, upper, lower, canonical, nodup, length⟩ :=
    proposition1218_stageOneCleanup_exists_canonical hpath hacyclic hreg htop hbottom U inv
  refine ⟨cuts, V, run, state, upper, lower, canonical, ?_, ?_, nodup, length⟩
  · intro e connection
    exact proposition1218_udConnection_of_degreeTwoRun hpath hacyclic hreg htop hbottom
      inv run upper lower connection
  · intro e good
    exact proposition1218_goodUDConnection_of_canonical_cut hpath hacyclic hreg htop hbottom
      run.remaining_subset upper lower canonical good
      (proposition1218_ud_segmentIntact_of_degreeTwoRun hpath hacyclic hreg htop hbottom
        run U rfl inv e good.1)

end Boltzmann.Molecule.RawIncidence
