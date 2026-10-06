module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeUpperCleanupStep
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectProper

/-!
# The lower layer after one upper degree-two cleanup cut

The actual singleton cut preserves intactness of every original maximal
segment meeting the lower layer. Expanding the port-form definition then
preserves every lower port form, including forms on segments that were
already broken. The whole-state lower degrees consequently remain equal.

Current ov-adjacency is transported using the same directed witness ports
and the proved intactness equivalence. The actual lower carrier is also
unchanged, so its forest, degree regime and short-path separation retain
the preceding ov-properness. These are local facts about one recorded
upper degree-two cut; no completed cleanup run or post-cut canonical
structure is assumed or produced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- One actual upper degree-two cut preserves every lower port form and
whole-state degree. The segment equivalence covers both intact and already
broken original segments, without a lower no-bottom hypothesis. -/
theorem p1218_upperDegreeTwo_lower_ports_degrees
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {n : M.Atom} (hn : n ∈ U.upper) (degree : M.degreeIn U.state n = 2) :
    (∀ p : M.Port, M.portAtom p ∈ U.lower →
      M.portForm (U.afterFreeCut {n}).state p = M.portForm U.state p) ∧
      ∀ q ∈ U.lower,
        M.degreeIn (U.afterFreeCut {n}).state q = M.degreeIn U.state q := by
  classical
  have forms : ∀ p : M.Port, M.portAtom p ∈ U.lower →
      M.portForm (U.afterFreeCut {n}).state p = M.portForm U.state p := by
    intro p hp
    unfold portForm
    rw [p1218_upperDegreeTwo_lower_segmentIntact
      hpath hacyclic hreg htop hbottom hno noTop hn degree hp
      (M.portAtom_mem_segmentAtoms p)]
  refine ⟨forms, ?_⟩
  intro q hq
  have ports : M.nonFixedPortsIn (U.afterFreeCut {n}).state q =
      M.nonFixedPortsIn U.state q := by
    ext p
    rw [M.mem_nonFixedPortsIn, M.mem_nonFixedPortsIn]
    by_cases atAtom : M.portAtom p = q
    · rw [forms p (atAtom.symm ▸ hq)]
    · simp only [atAtom, false_and]
  exact congrArg Finset.card ports

/-- Current lower ov-adjacency is unchanged by the upper singleton cut.
Both directions use the original directed port witnesses and current
segment intactness, rather than ambient connectivity alone. -/
theorem p1218_upperDegreeTwo_lower_ovAdjacent
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {n : M.Atom} (hn : n ∈ U.upper) (degree : M.degreeIn U.state n = 2)
    {q r : M.Atom} (hq : q ∈ U.lower) (hr : r ∈ U.lower) :
    M.proposition1218OvAdjacentIn (U.afterFreeCut {n}).state q r ↔
      M.proposition1218OvAdjacentIn U.state q r := by
  have restore {x y : M.Atom} (hx : x ∈ U.lower)
      (parent : M.OvParentIn U.state x y) :
      M.OvParentIn (U.afterFreeCut {n}).state x y := by
    obtain ⟨p, atom, side, intact, ne, sees⟩ := parent
    exact ⟨p, atom, side,
      (p1218_upperDegreeTwo_lower_segmentIntact
        hpath hacyclic hreg htop hbottom hno noTop hn degree
        (atom.symm ▸ hx) (M.portAtom_mem_segmentAtoms p)).mpr intact, ne, sees⟩
  constructor
  · intro adjacent
    rcases adjacent with forward | backward
    · exact Or.inl (p1218_ovParentIn_mono Finset.sdiff_subset forward)
    · exact Or.inr (p1218_ovParentIn_mono Finset.sdiff_subset backward)
  · intro adjacent
    rcases adjacent with forward | backward
    · exact Or.inl (restore hq forward)
    · exact Or.inr (restore hr backward)

/-- The actual remaining lower layer retains its ov-properness after one
upper degree-two cut. The carrier, degrees and each edge of every short
current ov-path are preserved by the preceding local conclusions. -/
theorem p1218_upperDegreeTwo_lower_proper
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {n : M.Atom} (hn : n ∈ U.upper) (degree : M.degreeIn U.state n = 2)
    {hbond : M.BondOrientationWellFormed}
    (proper : M.proposition1218StageThreeOvProper hbond U.state U.lower) :
    M.proposition1218StageThreeOvProper hbond
      (U.afterFreeCut {n}).state (U.afterFreeCut {n}).lower := by
  have lower := (p1218_upperDegreeTwo_partition
    hpath hacyclic hreg htop hbottom hno noTop hn degree).1
  have stable := (p1218_upperDegreeTwo_lower_ports_degrees
    hpath hacyclic hreg htop hbottom hno noTop hn degree).2
  rw [lower]
  refine ⟨proper.1, ?_, ?_⟩
  · intro q hq
    rw [stable q hq]
    exact proper.2.1 q hq
  · intro q hq r hr qThree rThree near
    have oldNear : M.proposition1218StageThreeSelectNear U.state U.lower q r := by
      rcases near with equal | adjacent | ⟨m, hm, first, second⟩
      · exact Or.inl equal
      · exact Or.inr (Or.inl ((p1218_upperDegreeTwo_lower_ovAdjacent
          hpath hacyclic hreg htop hbottom hno noTop hn degree hq hr).mp adjacent))
      · exact Or.inr (Or.inr ⟨m, hm,
          (p1218_upperDegreeTwo_lower_ovAdjacent
            hpath hacyclic hreg htop hbottom hno noTop hn degree hq hm).mp first,
          (p1218_upperDegreeTwo_lower_ovAdjacent
            hpath hacyclic hreg htop hbottom hno noTop hn degree hm hr).mp second⟩)
    exact proper.2.2 q hq r hr ((stable q hq).symm.trans qThree)
      ((stable r hr).symm.trans rThree) oldNear

end Boltzmann.Molecule.RawIncidence
