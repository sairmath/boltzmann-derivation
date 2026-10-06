module

public import Boltzmann.Molecule.Cutting.Prop1218StageOneRetention

/-!
# Section 13.5, Stage 3: one upper degree-two cleanup cut

After SELECT has been cut as free, a degree-two atom of the surviving upper
part has the actual singleton shape `{2}`. Cutting it preserves every intact
maximal ov-segment incident to the lower part, the lower carrier itself, the
absence of upper C-top fixed ends, and the prohibition on lower-to-upper
parent bonds.

The proofs use only the current upper fixed-end condition and the indicated
local hypotheses. They do not require a lower fixed-end condition or a
post-SELECT canonical partition. This file proves one literal singleton
step; it does not construct a terminal cleanup execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- An upper degree-two atom has the actual `{2}` singleton shape. The
fixed ends of a C-atom are all bottom ends by the upper no-top condition. -/
theorem p1218_upperDegreeTwo_singleton_two
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) {U : M.proposition1217UD}
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {n : M.Atom} (hn : n ∈ U.upper)
    (degree : M.degreeIn U.state n = 2) :
    M.PieceIsTwo U.state {n} := by
  classical
  refine ⟨n, rfl, M.pieceIsTwoAt_of_degreeIn_two hpath hacyclic hreg
    (proposition1217_upper_subset_state U hn) degree ?_⟩
  intro kind
  refine ⟨.bottom, ?_⟩
  intro p atom fixed
  cases side : M.portSide p with
  | bottom => rfl
  | top =>
      exact False.elim (noTop p (by simpa only [atom] using hn)
        (by simpa only [atom] using kind) side fixed)

/-- Cutting an upper degree-two atom preserves intactness of every original
maximal ov-segment incident to a lower atom. For an intact segment, an O-atom
would force a fixed serial partner, while a C-atom would force a forbidden
lower-to-upper ov-parent. Already broken segments remain broken. -/
theorem p1218_upperDegreeTwo_lower_segmentIntact
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {n : M.Atom} (hn : n ∈ U.upper)
    (degree : M.degreeIn U.state n = 2)
    {e : M.Edge} {q : M.Atom}
    (hq : q ∈ U.lower) (onSegment : q ∈ M.segmentAtoms e) :
    M.SegmentIntact (U.afterFreeCut {n}).state e ↔
      M.SegmentIntact U.state e := by
  classical
  constructor
  · intro intact
    exact intact.mono Finset.sdiff_subset
  · intro intact
    have untouched : n ∉ M.segmentAtoms e := by
      intro nSegment
      have member : n ∈ U.state := proposition1217_upper_subset_state U hn
      have distinct : n ≠ q := by
        intro equal
        exact Finset.disjoint_left.mp U.disjoint_parts hn (equal.symm ▸ hq)
      obtain ⟨r, rAtom, same⟩ := (M.mem_segmentAtoms e n).mp nSegment
      have rNonfixed := M.portForm_ne_fixed_on_segment hpath hreg intact
        nSegment onSegment distinct same
      have rIntact : M.SegmentIntact U.state (M.portEdge r) :=
        (M.segmentIntact_congr U.state same).mp intact
      cases kind : M.atomKind n with
      | O =>
          obtain ⟨p, serial, fixed⟩ := M.serialPartner_fixed_of_degreeIn_two
            hpath hacyclic hreg htop hbottom member kind degree rAtom rNonfixed
          have pSame : M.SameMaximalOvSegment e (M.portEdge p) :=
            same.trans (M.sameMaximalOvSegment_of_serialPortsAt (rAtom ▸ kind) serial)
          exact M.portForm_ne_fixed_on_segment hpath hreg intact
            nSegment onSegment distinct pSame fixed
      | C =>
          have rTop : M.portSide r = .top := by
            cases side : M.portSide r with
            | top => rfl
            | bottom =>
                exact False.elim (rNonfixed
                  (p1218_bottomPort_fixed_of_degreeTwo_noTop htop hbottom
                    noTop hn kind degree rAtom side))
          have qNe : q ≠ M.portAtom r := by
            intro equal
            have qn : q = n := equal.trans rAtom
            exact Finset.disjoint_left.mp U.disjoint_parts hn (qn ▸ hq)
          have qSegmentR : q ∈ M.segmentAtoms (M.portEdge r) := by
            rw [← M.segmentAtoms_congr same]
            exact onSegment
          have sees := M.seesAtom_of_cAtom_top hpath rTop (rAtom ▸ kind) qSegmentR qNe
          obtain ⟨p, pAtom, pBottom, rpSame, pSees⟩ :=
            M.exists_bottom_port_of_seesAtom_top rTop sees
          have reverse : M.OvParentIn U.state q n := by
            refine ⟨p, pAtom, pBottom,
              (M.segmentIntact_congr U.state rpSame).mp rIntact, ?_, ?_⟩
            · intro equal
              exact qNe (equal.symm.trans rAtom.symm)
            · simpa only [rAtom] using pSees
          exact p1218_not_ovParentIn_lower_upper hpath hno hq hn reverse
    intro a segment
    change a ∈ U.state \ {n}
    refine Finset.mem_sdiff.mpr ⟨intact segment, ?_⟩
    intro cut
    exact untouched ((Finset.mem_singleton.mp cut) ▸ segment)

/-- The literal upper singleton cut leaves the lower part unchanged and
erases just that upper atom, while preserving upper no-top and no-reverse. -/
theorem p1218_upperDegreeTwo_partition
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {n : M.Atom} (hn : n ∈ U.upper)
    (degree : M.degreeIn U.state n = 2) :
    (U.afterFreeCut {n}).lower = U.lower ∧
    (U.afterFreeCut {n}).upper = U.upper.erase n ∧
    M.NoCTopFixedEndIn (U.afterFreeCut {n}).state (U.afterFreeCut {n}).upper ∧
    (∀ a ∈ (U.afterFreeCut {n}).lower,
      ∀ b ∈ (U.afterFreeCut {n}).upper, ¬ M.Parent a b) := by
  classical
  have upper : (U.afterFreeCut {n}).upper = U.upper.erase n :=
    p1218_inter_sdiff_singleton_eq_erase (proposition1217_upper_subset_state U) n
  have notLower : n ∉ U.lower :=
    fun member => Finset.disjoint_left.mp U.disjoint_parts hn member
  have lower : (U.afterFreeCut {n}).lower = U.lower := by
    change U.lower ∩ (U.state \ {n}) = U.lower
    rw [p1218_inter_sdiff_singleton_eq_erase (proposition1217_lower_subset_state U) n,
      Finset.erase_eq_of_notMem notLower]
  have state : (U.afterFreeCut {n}).state = U.state.erase n :=
    Finset.sdiff_singleton_eq_erase _ _
  refine ⟨lower, upper, ?_, ?_⟩
  · simpa only [state, upper] using
      M.opt1NoCTopFixedEndIn_erase hpath hacyclic hreg htop hbottom
        (proposition1217_upper_subset_state U) hn degree noTop
  · intro a ha b hb
    rw [lower] at ha
    rw [upper] at hb
    exact hno a ha b (Finset.mem_of_mem_erase hb)

end Boltzmann.Molecule.RawIncidence
