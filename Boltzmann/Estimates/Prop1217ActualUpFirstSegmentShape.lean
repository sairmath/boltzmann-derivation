module

public import Boltzmann.Estimates.Prop1217ActualUpForestDegree
public import Boltzmann.Molecule.Cutting.Prop1215ThreeC

/-!
# First UP cuts on retained nonfixed bottom segments of a forest

Bottom-end geometry provides the actual bottom port, regularity handles O
serial pairs, and actual phase history handles C-atoms inside the focus.
The original UP shape theorem therefore excludes Two without a supplied
first-cut shape certificate. Segment nonfixedness is a local source fact.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Every atom of a nonempty bottom-end segment has a bottom port on it. -/
theorem q1217_bottom_end_segment_port
    {M : RawIncidence} (path : M.LinePathWellFormed) (e : M.BottomEnd)
    (nonempty : M.edgeForm e.val ≠ .emptyEnd) {a : M.Atom} (member : a ∈ M.segmentAtoms e.val) :
    ∃ p : M.Port, M.portAtom p = a ∧ M.portSide p = .bottom ∧
      M.SameMaximalOvSegment e.val (M.portEdge p) := by
  cases kind : M.atomKind a with
  | O => exact M.r106_exists_bottom_port_on_segment path kind member
  | C =>
    obtain ⟨p, owner, same⟩ := (M.mem_segmentAtoms e.val a).mp member
    refine ⟨p, owner, ?_, same⟩
    cases side : M.portSide p with
    | bottom => rfl
    | top =>
      exfalso
      have incidence : M.EdgeAtAtomOnSide a .top (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, owner, side, rfl⟩
      rcases M.reflTransGen_oSerialNext_total path same with forward | backward
      · rcases Relation.ReflTransGen.cases_tail forward with equal | ⟨_, _, step⟩
        · exact path.not_edgeAtAtomOnSide_top_of_bottomEnd e.property nonempty a (equal ▸ incidence)
        · obtain ⟨o, oKind, serial⟩ := step
          have equal := path.eq_atom_of_edgeAtAtomOnSide serial.2.1 incidence
          exact AtomKind.noConfusion (oKind.symm.trans (equal ▸ kind))
      · rcases Relation.ReflTransGen.cases_tail backward with equal | ⟨_, _, step⟩
        · exact path.not_edgeAtAtomOnSide_top_of_bottomEnd e.property nonempty a (equal ▸ incidence)
        · obtain ⟨o, _, serial⟩ := step
          exact path.not_edgeAtAtomOnSide_top_of_bottomEnd e.property nonempty o serial.2.1

private theorem o_not_two
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {a : M.Atom} (alive : a ∈ S) (kind : M.atomKind a = .O)
    (p : M.Port) (owner : M.portAtom p = a)
    (nonfixed : ∀ q : M.Port, M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) →
      M.portForm S q ≠ .nonemptyEnd .fixed) : M.degreeIn S a ≠ 2 := by
  intro degree
  have total := M.degreeIn_add_card_fixedPortsIn top bottom S a
  have fixedCard : (M.fixedPortsIn S a).card = 2 := by omega
  have image : (M.fixedPortsIn S a).image (M.serialPartner path) ⊆ M.nonFixedPortsIn S a := by
    intro q member
    obtain ⟨r, fixed, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨rOwner, rFixed⟩ := (M.mem_fixedPortsIn S a r).mp fixed
    exact (M.mem_nonFixedPortsIn S a _).mpr
      ⟨(M.serialPortsAt_serialPartner path r).1.symm.trans rOwner,
        M.portForm_serialPartner_ne_fixed path acyclic regular (rOwner ▸ alive) (rOwner ▸ kind) rFixed⟩
  have imageCard : ((M.fixedPortsIn S a).image (M.serialPartner path)).card = 2 := by
    rw [Finset.card_image_of_injOn (fun x _ y _ h => M.serialPartner_injective path acyclic h), fixedCard]
  have equal : (M.fixedPortsIn S a).image (M.serialPartner path) = M.nonFixedPortsIn S a :=
    Finset.eq_of_subset_of_card_le image (by change M.degreeIn S a ≤ _; omega)
  have present : p ∈ M.nonFixedPortsIn S a := (M.mem_nonFixedPortsIn S a p).mpr
    ⟨owner, nonfixed p (M.sameMaximalOvSegment_refl _)⟩
  rw [← equal] at present
  obtain ⟨q, qFixed, partner⟩ := Finset.mem_image.mp present
  obtain ⟨qOwner, fixed⟩ := (M.mem_fixedPortsIn S a q).mp qFixed
  have serial : M.SerialPortsAt q p := partner ▸ M.serialPortsAt_serialPartner path q
  exact nonfixed q (M.sameMaximalOvSegment_symm
    (M.sameMaximalOvSegment_of_serialPortsAt (qOwner ▸ kind) serial)) fixed

/-- An intact original nonfixed bottom segment has degree at least three
throughout a real UP execution on a forest. -/
theorem q1217_up_forest_bottom_segment_degree
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    (forest : M.IsForestIn hbond Finset.univ) (noTop : M.NoCTopFixedEnd)
    {st : UpState M} (run : M.UpRun M.initialUpState st)
    (e : M.BottomEnd) (nonempty : M.edgeForm e.val ≠ .emptyEnd)
    (nonfixed : ∀ p : M.Port, M.SameMaximalOvSegment e.val (M.portEdge p) →
      M.edgeForm (M.portEdge p) ≠ .nonemptyEnd .fixed)
    (intact : M.SegmentIntact st.remaining e.val) {a : M.Atom}
    (member : a ∈ M.segmentAtoms e.val) : 3 ≤ M.degreeIn st.remaining a := by
  obtain ⟨p, owner, side, same⟩ := q1217_bottom_end_segment_port path e nonempty member
  have mono := (M.upRun_invariants path acyclic regular top bottom run
    M.p1210_upInvariant_initialUpState (M.monoProperty_initialUpState noTop)).2
  have live : ∀ q : M.Port, M.SameMaximalOvSegment e.val (M.portEdge q) →
      M.portForm st.remaining q ≠ .nonemptyEnd .fixed := by
    intro q sameQ
    rw [M.portForm_of_intact ((M.segmentIntact_congr st.remaining sameQ).mp intact)]
    exact nonfixed q sameQ
  cases kind : M.atomKind a with
  | O =>
    have lower := M.two_le_degreeIn_of_monoProperty path acyclic regular top bottom mono (intact member)
    have excluded := o_not_two path acyclic regular top bottom (intact member) kind p owner
      (fun q sameQ => live q (same.trans sameQ))
    omega
  | C =>
    by_cases focus : a ∈ st.focus \ st.anchor
    · exact q1217_up_forest_strict_focus_C_degree path acyclic regular top bottom noTwo hbond
        forest noTop run focus kind
    · exact M.usv_three_le_degreeIn_of_bottomPort top bottom mono.2
        (Finset.mem_sdiff.mpr ⟨intact member, focus⟩) kind p owner side (live p same)

/-- The original UP rules and actual forest phase history produce the
first-cut shape; Two is impossible on an intact retained bottom segment. -/
theorem q1217_up_forest_first_segment_shape
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    (forest : M.IsForestIn hbond Finset.univ) (noTop : M.NoCTopFixedEnd)
    {st next : UpState M} {A : Finset M.Atom} (run : M.UpRun M.initialUpState st)
    (step : M.UpStep st A next) (e : M.BottomEnd) (nonempty : M.edgeForm e.val ≠ .emptyEnd)
    (nonfixed : ∀ p : M.Port, M.SameMaximalOvSegment e.val (M.portEdge p) →
      M.edgeForm (M.portEdge p) ≠ .nonemptyEnd .fixed)
    (intact : M.SegmentIntact st.remaining e.val) (hit : (A ∩ M.segmentAtoms e.val).Nonempty) :
    M.PieceIsThree st.remaining A ∨ M.PieceIsFour st.remaining A ∨ M.PieceIsThirtyThreeA st.remaining A := by
  obtain ⟨a, member⟩ := hit
  obtain ⟨inCut, onSegment⟩ := Finset.mem_inter.mp member
  have degree := q1217_up_forest_bottom_segment_degree path acyclic regular top bottom noTwo hbond
    forest noTop run e nonempty nonfixed intact onSegment
  obtain ⟨inv, mono⟩ := M.upRun_invariants path acyclic regular top bottom run
    M.p1210_upInvariant_initialUpState (M.monoProperty_initialUpState noTop)
  rcases M.upStep_pieceShape path acyclic regular top bottom noTwo step inv mono ⟨a, inCut⟩ with
    ⟨n, single, two⟩ | shape
  · have same : a = n := Finset.mem_singleton.mp (single ▸ inCut)
    have twoDegree := two.1
    have nInCut : n ∈ A := single.symm ▸ Finset.mem_singleton_self n
    rw [M.pieceDegree_eq_degreeIn path regular nInCut] at twoDegree
    rw [same] at degree
    omega
  · exact shape

end Boltzmann.HardSphere
