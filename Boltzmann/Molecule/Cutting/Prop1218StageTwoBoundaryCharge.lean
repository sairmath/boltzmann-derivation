module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOvBoundary
public import Boltzmann.Molecule.Cutting.Remark106
public import Boltzmann.Molecule.Cutting.PieceShape

/-!
# Exact fixed-end charge at the boundary of a lower cut

The boundary and every degree are evaluated in the same whole current
state. A boundary atom receives one new fixed end; atoms outside the
boundary receive none. The uniqueness statement uses the forest bridge
for the affected maximal ov-segments, including their intermediate
O-atoms. No assumption that a boundary atom originally had degree four
is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Two newly fixed ports of one atom on the same maximal ov-segment
coincide. At an O-atom the newly fixed port is the bottom serial port. -/
theorem p1218_newlyFixedPortsAt_eq_of_same_segment
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    {S T : Finset M.Atom} (hTS : T ⊆ S) {n : M.Atom} {p q : M.Port}
    (hp : p ∈ M.newlyFixedPortsAt S T n)
    (hq : q ∈ M.newlyFixedPortsAt S T n)
    (hsame : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q)) : p = q := by
  obtain ⟨_, hTp, _⟩ := M.exists_cut_atom_of_mem_newlyFixedPortsAt hTS hp
  obtain ⟨_, hTq, _⟩ := M.exists_cut_atom_of_mem_newlyFixedPortsAt hTS hq
  obtain ⟨hpatom, _, hpfix⟩ := (M.mem_newlyFixedPortsAt S T n p).mp hp
  obtain ⟨hqatom, _, hqfix⟩ := (M.mem_newlyFixedPortsAt S T n q).mp hq
  have hatom : M.portAtom p = M.portAtom q := hpatom.trans hqatom.symm
  have hline : M.lineOfEdge (M.portEdge p) = M.lineOfEdge (M.portEdge q) :=
    M.lineOfEdge_eq_of_sameMaximalOvSegment hsame
  have hside : M.portSide p = M.portSide q := by
    cases hkind : M.atomKind (M.portAtom p) with
    | C =>
        by_contra hne
        cases hsp : M.portSide p with
        | bottom =>
            have hsq : M.portSide q = .top := by
              cases hsq' : M.portSide q with
              | bottom => exact absurd (hsp.trans hsq'.symm) hne
              | top => rfl
            exact M.not_both_sides_on_segment_of_cAtom hpath hacyclic hatom
              hkind hsp hsq hsame
        | top =>
            have hsq : M.portSide q = .bottom := by
              cases hsq' : M.portSide q with
              | bottom => rfl
              | top => exact absurd (hsp.trans hsq'.symm) hne
            exact M.not_both_sides_on_segment_of_cAtom hpath hacyclic
              hatom.symm (hatom ▸ hkind) hsq hsp
              (M.sameMaximalOvSegment_symm hsame)
    | O =>
        have hbot : ∀ r : M.Port, M.portAtom r = M.portAtom p →
            ¬ M.SegmentIntact T (M.portEdge r) →
            M.portForm T r = .nonemptyEnd .fixed → M.portSide r = .bottom := by
          intro r hratom hrT hrfix
          cases hsr : M.portSide r with
          | bottom => rfl
          | top =>
              exfalso
              rw [M.portForm_of_broken_oAtom_top hrT (hratom ▸ hkind) hsr] at hrfix
              exact EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj hrfix)
        rw [hbot p rfl hTp hpfix, hbot q hatom.symm hTq hqfix]
  exact M.port_eq_of_same_atom_side_line hpath hacyclic hatom hside hline

/-- A surviving lower atom gains a fixed end exactly when it belongs to
the original current-state ov-boundary of the cut. -/
theorem p1218_boundary_newlyFixed_nonempty_iff
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    {S L B : Finset M.Atom} (hLS : L ⊆ S) {q : M.Atom} (hq : q ∈ L \ B) :
    (M.newlyFixedPortsAt S (S \ B) q).Nonempty ↔
      q ∈ M.proposition1218StageTwoOvBoundary S L B := by
  have hqS : q ∈ S := hLS (Finset.mem_sdiff.mp hq).1
  have hqB : q ∉ B := (Finset.mem_sdiff.mp hq).2
  have hqT : q ∈ S \ B := Finset.mem_sdiff.mpr ⟨hqS, hqB⟩
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨intact, _, b, hbseg, hbS, hbT⟩ :=
      M.exists_cut_atom_of_mem_newlyFixedPortsAt Finset.sdiff_subset hp
    have hbB : b ∈ B := by
      by_contra absent
      exact hbT (Finset.mem_sdiff.mpr ⟨hbS, absent⟩)
    have hpatom := ((M.mem_newlyFixedPortsAt S (S \ B) q p).mp hp).1
    have hqseg : q ∈ M.segmentAtoms (M.portEdge p) :=
      hpatom ▸ M.portAtom_mem_segmentAtoms p
    have hqb : q ≠ b := by
      intro equal
      exact hqB (equal.symm ▸ hbB)
    exact (p1218_mem_stageTwoOvBoundary S L B q).mpr
      ⟨hq, b, hbB, M.ovParentIn_or_of_common_segment hpath intact hqseg hbseg hqb⟩
  · intro member
    obtain ⟨_, b, hbB, adjacent⟩ :=
      (p1218_mem_stageTwoOvBoundary S L B q).mp member
    obtain ⟨p, hpatom, intact, hbseg⟩ :=
      M.exists_port_facing_of_ovAdjacentIn adjacent
    have broken : ¬ M.SegmentIntact (S \ B) (M.portEdge p) := by
      intro keep
      exact (Finset.mem_sdiff.mp (keep hbseg)).2 hbB
    exact M.r106_newlyFixedPortsAt_nonempty_of_segment_broken hpath hreg intact
      broken (hpatom ▸ M.portAtom_mem_segmentAtoms p) hqT

/-- Outside the ov-boundary the newly fixed port set is empty. -/
theorem p1218_boundary_newlyFixed_eq_empty_of_not_mem
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    {S L B : Finset M.Atom} (hLS : L ⊆ S) {q : M.Atom} (hq : q ∈ L \ B)
    (outside : q ∉ M.proposition1218StageTwoOvBoundary S L B) :
    M.newlyFixedPortsAt S (S \ B) q = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  exact outside ((p1218_boundary_newlyFixed_nonempty_iff hpath hreg hLS hq).mp
    ⟨p, hp⟩)

/-- Hence a surviving atom outside the boundary retains its whole-state
degree. This assertion does not need the forest hypothesis. -/
theorem p1218_boundary_degree_eq_of_not_mem
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    {S L B : Finset M.Atom} (hLS : L ⊆ S) {q : M.Atom} (hq : q ∈ L \ B)
    (outside : q ∉ M.proposition1218StageTwoOvBoundary S L B) :
    M.degreeIn (S \ B) q = M.degreeIn S q := by
  have law := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg Finset.sdiff_subset
    (Finset.mem_sdiff.mpr ⟨hLS (Finset.mem_sdiff.mp hq).1,
      (Finset.mem_sdiff.mp hq).2⟩)
  rw [p1218_boundary_newlyFixed_eq_empty_of_not_mem hpath hreg hLS hq outside] at law
  simpa only [Finset.card_empty, Nat.add_zero] using law

/-- The port-count step of the forest argument. Its segment premise is
supplied below by the actual lower forest, not by a numerical certificate. -/
theorem p1218_boundary_newlyFixed_card_le_one_of_segment_unique
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    {S B : Finset M.Atom} {q : M.Atom}
    (segments : ∀ e f : M.Edge, M.SegmentIntact S e → M.SegmentIntact S f →
      q ∈ M.segmentAtoms e → q ∈ M.segmentAtoms f →
      (∃ b ∈ B, b ∈ M.segmentAtoms e) →
      (∃ b ∈ B, b ∈ M.segmentAtoms f) → M.SameMaximalOvSegment e f) :
    (M.newlyFixedPortsAt S (S \ B) q).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro p hp r hr
  obtain ⟨intactP, _, b, hbSeg, hbS, hbT⟩ :=
    M.exists_cut_atom_of_mem_newlyFixedPortsAt Finset.sdiff_subset hp
  obtain ⟨intactR, _, c, hcSeg, hcS, hcT⟩ :=
    M.exists_cut_atom_of_mem_newlyFixedPortsAt Finset.sdiff_subset hr
  have hbB : b ∈ B := by
    by_contra absent
    exact hbT (Finset.mem_sdiff.mpr ⟨hbS, absent⟩)
  have hcB : c ∈ B := by
    by_contra absent
    exact hcT (Finset.mem_sdiff.mpr ⟨hcS, absent⟩)
  have hpAtom := ((M.mem_newlyFixedPortsAt S (S \ B) q p).mp hp).1
  have hrAtom := ((M.mem_newlyFixedPortsAt S (S \ B) q r).mp hr).1
  exact p1218_newlyFixedPortsAt_eq_of_same_segment hpath hacyclic Finset.sdiff_subset
    hp hr (segments _ _ intactP intactR
      (hpAtom ▸ M.portAtom_mem_segmentAtoms p)
      (hrAtom ▸ M.portAtom_mem_segmentAtoms r) ⟨b, hbB, hbSeg⟩ ⟨c, hcB, hcSeg⟩)

/-- An ov-connected lower cut in a forest creates at most one new fixed
port at any surviving lower atom. -/
theorem p1218_boundary_newlyFixed_card_le_one
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    {B : Finset M.Atom} (hforest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hB : B ⊆ U.lower) (hBne : B.Nonempty)
    (hconn : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    {q : M.Atom} (hq : q ∈ U.lower \ B) :
    (M.newlyFixedPortsAt U.state (U.state \ B) q).card ≤ 1 := by
  apply p1218_boundary_newlyFixed_card_le_one_of_segment_unique hpath hacyclic
  intro e f he hf hqe hqf hBe hBf
  exact p1218_boundary_affected_segment_unique hpath hnoTwo hbond hforest hno hB hBne
    hconn hq he hf hqe hqf hBe hBf

/-- The exact boundary charge, including intermediate O-atoms: one new
fixed port on the full boundary and zero elsewhere in surviving lower. -/
theorem p1218_boundary_newlyFixed_card
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {B : Finset M.Atom}
    (hforest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hB : B ⊆ U.lower) (hBne : B.Nonempty)
    (hconn : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    {q : M.Atom} (hq : q ∈ U.lower \ B) :
    (M.newlyFixedPortsAt U.state (U.state \ B) q).card =
      if q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B then 1 else 0 := by
  classical
  by_cases boundary : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B
  · rw [ite_eq_left boundary]
    have positive := Finset.card_pos.mpr
      ((p1218_boundary_newlyFixed_nonempty_iff hpath hreg
        (proposition1217_lower_subset_state U) hq).mpr boundary)
    have upper := p1218_boundary_newlyFixed_card_le_one hpath hacyclic hnoTwo hbond
      hforest hno hB hBne hconn hq
    omega
  · rw [ite_eq_right boundary, p1218_boundary_newlyFixed_eq_empty_of_not_mem hpath hreg
      (proposition1217_lower_subset_state U) hq boundary, Finset.card_empty]

/-- The degree changes by precisely the boundary indicator. In particular
an old degree-three boundary atom becomes degree two, while an old
degree-four boundary atom becomes degree three. -/
theorem p1218_boundary_degree_law
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {B : Finset M.Atom}
    (hforest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hB : B ⊆ U.lower) (hBne : B.Nonempty)
    (hconn : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    {q : M.Atom} (hq : q ∈ U.lower \ B) :
    M.degreeIn (U.state \ B) q +
      (if q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B then 1 else 0) =
      M.degreeIn U.state q := by
  have law := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg Finset.sdiff_subset
    (Finset.mem_sdiff.mpr
      ⟨proposition1217_lower_subset_state U (Finset.mem_sdiff.mp hq).1,
        (Finset.mem_sdiff.mp hq).2⟩)
  rwa [p1218_boundary_newlyFixed_card hpath hacyclic hreg hnoTwo hbond hforest hno
    hB hBne hconn hq] at law

/-- Summing the genuine port sets counts each full boundary atom once. -/
theorem p1218_boundary_newlyFixed_sum
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {B : Finset M.Atom}
    (hforest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hB : B ⊆ U.lower) (hBne : B.Nonempty)
    (hconn : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y) :
    (∑ q ∈ U.lower \ B, (M.newlyFixedPortsAt U.state (U.state \ B) q).card) =
      (M.proposition1218StageTwoOvBoundary U.state U.lower B).card := by
  classical
  let Q := M.proposition1218StageTwoOvBoundary U.state U.lower B
  have filterEq : (U.lower \ B).filter (fun q => q ∈ Q) = Q := by
    ext q
    simp only [Finset.mem_filter]
    exact ⟨fun member => member.2,
      fun member => ⟨p1218_stageTwoOvBoundary_subset U.state U.lower B member, member⟩⟩
  calc
    _ = ∑ q ∈ U.lower \ B, if q ∈ Q then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      exact p1218_boundary_newlyFixed_card hpath hacyclic hreg hnoTwo hbond hforest hno
        hB hBne hconn hq
    _ = Q.card := by
      simpa only [Nat.cast_id, filterEq] using
        (Finset.sum_boole (R := ℕ) (fun q => q ∈ Q) (U.lower \ B))

/-- The actual component of a boundary atom contains precisely that one
boundary atom. Unrelated original components are not asserted to be affected. -/
theorem p1218_boundaryComponent_boundary_eq_singleton
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    {B : Finset M.Atom} (hforest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hB : B ⊆ U.lower) (hBne : B.Nonempty)
    (hconn : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    {q : M.Atom} (hq : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B) :
    M.proposition1218StageTwoBoundaryComponent U.state U.lower B q ∩
      M.proposition1218StageTwoOvBoundary U.state U.lower B = {q} := by
  classical
  ext r
  constructor
  · intro member
    obtain ⟨hrComponent, hrBoundary⟩ := Finset.mem_inter.mp member
    exact Finset.mem_singleton.mpr
      (p1218_boundaryComponent_eq_imp_eq hpath hnoTwo hbond hforest hno hB hBne
        hconn hrBoundary hq (p1218_boundaryComponent_eq_of_mem hrComponent))
  · intro member
    have equal : r = q := Finset.mem_singleton.mp member
    subst r
    exact Finset.mem_inter.mpr
      ⟨p1218_boundaryComponent_self (p1218_stageTwoOvBoundary_subset _ _ _ hq), hq⟩

/-- The actual surviving component attached to a boundary atom receives
exactly one new fixed end in total. The summands are the physical port
sets at its atoms, all evaluated before and after this same cut. -/
theorem p1218_boundaryComponent_newlyFixed_sum
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    {B : Finset M.Atom} (hforest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hB : B ⊆ U.lower) (hBne : B.Nonempty)
    (hconn : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    {q : M.Atom} (hq : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B) :
    (∑ r ∈ M.proposition1218StageTwoBoundaryComponent U.state U.lower B q,
      (M.newlyFixedPortsAt U.state (U.state \ B) r).card) = 1 := by
  classical
  have hqSurvives := p1218_stageTwoOvBoundary_subset U.state U.lower B hq
  have hqComponent := p1218_boundaryComponent_self (S := U.state) hqSurvives
  have single := p1218_boundaryComponent_boundary_eq_singleton hpath hnoTwo hbond
    hforest hno hB hBne hconn hq
  have sumEq := Finset.sum_eq_single_of_mem q hqComponent
    (f := fun r => (M.newlyFixedPortsAt U.state (U.state \ B) r).card) (by
      intro r hr hrq
      have outside : r ∉ M.proposition1218StageTwoOvBoundary U.state U.lower B := by
        intro hrBoundary
        have member := Finset.mem_inter.mpr ⟨hr, hrBoundary⟩
        rw [single] at member
        exact hrq (Finset.mem_singleton.mp member)
      rw [p1218_boundary_newlyFixed_eq_empty_of_not_mem hpath hreg
        (proposition1217_lower_subset_state U)
        (p1218_boundaryComponent_subset U.state U.lower B q hr) outside,
        Finset.card_empty])
  rw [sumEq, p1218_boundary_newlyFixed_card hpath hacyclic hreg hnoTwo hbond
    hforest hno hB hBne hconn hqSurvives, ite_eq_left hq]

/-- Inside any actual affected component of a smaller lower carrier, only
its boundary anchor receives a new fixed end. The cut and both port forms
are still evaluated in the whole current state. -/
theorem p1218_boundaryComponent_newlyFixed_card
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    {L B : Finset M.Atom} (hforest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hL : L ⊆ U.lower) (hB : B ⊆ L) (hBne : B.Nonempty)
    (hconn : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    {q r : M.Atom} (hq : q ∈ M.proposition1218StageTwoOvBoundary U.state L B)
    (hr : r ∈ M.proposition1218StageTwoBoundaryComponent U.state L B q) :
    (M.newlyFixedPortsAt U.state (U.state \ B) r).card = if r = q then 1 else 0 := by
  classical
  have carrier : L \ B ⊆ U.lower \ B := by
    intro a ha
    exact Finset.mem_sdiff.mpr
      ⟨hL (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩
  have hqFull : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B :=
    p1218_ovBoundary_mono_carrier hL hq
  have hrFull : r ∈ M.proposition1218StageTwoBoundaryComponent U.state U.lower B q :=
    p1218_lowerComponent_mono (S := U.state \ B) (T := U.state \ B)
      (fun _ member => member) carrier q hr
  have single := p1218_boundaryComponent_boundary_eq_singleton hpath hnoTwo hbond
    hforest hno (hB.trans hL) hBne hconn hqFull
  have boundaryIff : r ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B ↔
      r = q := by
    constructor
    · intro boundary
      have member := Finset.mem_inter.mpr ⟨hrFull, boundary⟩
      rw [single] at member
      exact Finset.mem_singleton.mp member
    · intro equal
      exact equal.symm ▸ hqFull
  have law := p1218_boundary_newlyFixed_card hpath hacyclic hreg hnoTwo hbond
    hforest hno (hB.trans hL) hBne hconn
    (p1218_boundaryComponent_subset U.state U.lower B q hrFull)
  simpa only [boundaryIff] using law

end Boltzmann.Molecule.RawIncidence
