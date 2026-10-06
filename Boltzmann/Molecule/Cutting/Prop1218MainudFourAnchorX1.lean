module

public import Boltzmann.Molecule.Cutting.Prop1218MainudClassified
public import Boltzmann.Molecule.Cutting.Lemma126

/-!
# A degree-four lowest MAINUD candidate belongs to the fixed original X1

Read the actual generation rules of the original X0. An original degree-
four X0 atom has two children in X0 or lower along distinct particle lines.
At a current degree-four lowest candidate, a child in X0 would survive and
contradict lowest selection. Two lower witnesses contradict the original
absence of source two-connections. This is the X1 branch of the original
component charging argument, before any numerical bound is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every original X0 atom either originally had degree three or entered
through the two-children rule. The witnesses are in the same fixed X0 and
original lower carrier, with both distinct particle-line identities kept. -/
theorem p1218_mainud_x0_degree_or_twoChildren (U : M.proposition1217UD)
    {a : M.Atom} (member : a ∈ M.proposition1218MainudX0 U) :
    M.degreeIn U.state a = 3 ∨
      M.proposition1218MainudTwoChildren U.state (M.proposition1218MainudX0 U ∪ U.lower) a := by
  classical
  have layerUpper : ∀ k, M.proposition1218MainudX0Layer U k ⊆ U.upper := by
    intro k
    induction k with
    | zero => exact Finset.filter_subset _ _
    | succ k ih => exact Finset.union_subset ih (Finset.filter_subset _ _)
  have lift (k : ℕ) : M.proposition1218MainudX0Layer U k ⊆ M.proposition1218MainudX0 U :=
    fun _ ha => Finset.mem_filter.mpr ⟨layerUpper k ha, k, ha⟩
  have rules : ∀ k, ∀ b ∈ M.proposition1218MainudX0Layer U k,
      M.degreeIn U.state b = 3 ∨
        M.proposition1218MainudTwoChildren U.state (M.proposition1218MainudX0 U ∪ U.lower) b := by
    intro k
    induction k with
    | zero => exact fun _ hb => Or.inl (Finset.mem_filter.mp hb).2.2.1
    | succ k ih =>
        intro b hb
        rcases Finset.mem_union.mp hb with old | added
        · exact ih b old
        · rcases (Finset.mem_filter.mp added).2.2 with one | two
          · exact Or.inl one.1
          · obtain ⟨p, hp, q, hq, lines, ⟨ip, x, hx, px⟩, iq, y, hy, qy⟩ := two
            have target : M.proposition1218MainudX0Layer U k ∪ U.lower ⊆
                M.proposition1218MainudX0 U ∪ U.lower := Finset.union_subset_union_left (lift k)
            exact Or.inr ⟨p, hp, q, hq, lines, ⟨ip, x, target hx, px⟩, iq, y, target hy, qy⟩
  obtain ⟨_, k, hk⟩ := Finset.mem_filter.mp member
  exact rules k a hk

/-- Degree four keeps every original incident segment intact. Therefore a
lowest current candidate has no original ov-child in either fixed label
set: such a child would survive as a lower candidate, contradicting the
actual lowest selection. -/
theorem p1218_mainud_four_lowest_no_label_child
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {origin current : M.proposition1217UD}
    (lower : current.lower ⊆ origin.lower) {n : M.Atom}
    (degree : M.degreeIn current.state n = 4)
    (lowest : M.IsLowestIn (M.proposition1218MainudCandidates origin current) n) :
    ∀ b ∈ M.proposition1218MainudX0 origin ∪ M.proposition1218MainudX1 origin,
      ¬ M.OvParentIn origin.state n b := by
  classical
  have full : M.r106IsFullIn current.state {n} := by
    intro a member
    exact Finset.mem_singleton.mp member ▸ degree
  intro b label child
  obtain ⟨port, owner, side, intact, distinct, sees⟩ := child
  have live : M.SegmentIntact current.state (M.portEdge port) :=
    M.r106_segmentIntact_of_isFullIn path top bottom full (Finset.mem_singleton_self n)
      (owner ▸ M.portAtom_mem_segmentAtoms port)
  have alive : b ∈ current.state := live (M.mem_segmentAtoms_of_seesAtom sees)
  have originalUpper : b ∈ origin.upper := by
    rcases Finset.mem_union.mp label with x0 | x1
    · exact ((p1218_mainud_sets_properties origin).1 b x0).1
    · exact ((p1218_mainud_sets_properties origin).2.1 b x1).1
  have parts : b ∈ current.upper ∪ current.lower := current.union_eq.symm ▸ alive
  have bUpper : b ∈ current.upper := (Finset.mem_union.mp parts).resolve_right
    (fun hl => Finset.disjoint_left.mp origin.disjoint_parts originalUpper (lower hl))
  have candidate : b ∈ M.proposition1218MainudCandidates origin current :=
    Finset.mem_filter.mpr ⟨bUpper, Or.inl label⟩
  exact lowest.2 b candidate (M.precedes_of_ovParent path
    (M.ovParent_of_ovParentIn ⟨port, owner, side, intact, distinct, sees⟩))

/-- A current degree-four lowest candidate cannot be in original X0.
Degree four preserves every incident original segment; the lowest rule
excludes surviving X0 children and the source condition excludes two lower
children on distinct lines. The current state may still contain lower. -/
theorem p1218_mainud_four_anchor_not_x0
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {origin current : M.proposition1217UD}
    (source : current.state ⊆ origin.state) (lower : current.lower ⊆ origin.lower)
    (none : M.proposition1218SourceUpperTwoConnections origin = ∅)
    {n : M.Atom} (anchor : n ∈ current.upper) (degree : M.degreeIn current.state n = 4)
    (lowest : if (M.proposition1218MainudCandidates origin current).Nonempty
      then M.IsLowestIn (M.proposition1218MainudCandidates origin current) n
      else M.IsLowestIn current.upper n) : n ∉ M.proposition1218MainudX0 origin := by
  classical
  intro inX0
  have available : (M.proposition1218MainudCandidates origin current).Nonempty :=
    ⟨n, Finset.mem_filter.mpr ⟨anchor, Or.inl (Finset.mem_union_left _ inX0)⟩⟩
  rw [ite_eq_left available] at lowest
  have full : M.r106IsFullIn current.state {n} := by
    intro a member
    exact Finset.mem_singleton.mp member ▸ degree
  have oldFull := M.r106_isFullIn_of_isFullIn_of_subset path regular top bottom source
    (Finset.singleton_subset_iff.mpr (proposition1217_upper_subset_state current anchor)) full
  have oldDegree : M.degreeIn origin.state n = 4 := oldFull n (Finset.mem_singleton_self n)
  have noChild {b : M.Atom} (bX0 : b ∈ M.proposition1218MainudX0 origin)
      (child : M.OvParentIn origin.state n b) : False :=
    p1218_mainud_four_lowest_no_label_child path top bottom lower degree lowest b
      (Finset.mem_union_left _ bX0) child
  rcases p1218_mainud_x0_degree_or_twoChildren origin inX0 with three | two
  · omega
  · obtain ⟨p, hp, q, hq, lines, ⟨ip, b, hb, pb⟩, iq, c, hc, qc⟩ := two
    have parent {port : M.Port} (owner : port ∈ M.bottomPortsAt n)
        (intact : M.SegmentIntact origin.state (M.portEdge port))
        {b : M.Atom} (sees : M.SeesAtom port b) : M.OvParentIn origin.state n b := by
      obtain ⟨atom, side⟩ := (M.mem_bottomPortsAt n port).mp owner
      refine ⟨port, atom, side, intact, ?_, sees⟩
      intro equal
      have order := M.precedes_of_seesAtom_bottom path side sees
      rw [atom, equal] at order
      exact acyclic n order
    have bLower : b ∈ origin.lower := (Finset.mem_union.mp hb).resolve_left
      (fun target => noChild target (parent hp ip pb))
    have cLower : c ∈ origin.lower := (Finset.mem_union.mp hc).resolve_left
      (fun target => noChild target (parent hq iq qc))
    have nUpper := (p1218_mainud_sets_properties origin).1 n inX0
    have connection := proposition1218_sourceUpperTwoConnection_of_general noTwo
      (U := origin) ⟨nUpper.1, p, hp, q, hq, lines, ⟨ip, b, bLower, pb⟩, iq, c, cLower, qc⟩
    have impossible : n ∈ M.proposition1218SourceUpperTwoConnections origin :=
      Finset.mem_filter.mpr ⟨nUpper.1, connection⟩
    rw [none] at impossible
    exact Finset.notMem_empty n impossible

/-- If the original preferred candidate set is nonempty, an actual
lowest degree-four anchor lies in fixed X1, not just X0 union X1. This is
the original alternative used to charge it to an X1 ov-component. -/
theorem p1218_mainud_four_candidate_anchor_mem_x1
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {origin current : M.proposition1217UD}
    (source : current.state ⊆ origin.state) (lower : current.lower ⊆ origin.lower)
    (none : M.proposition1218SourceUpperTwoConnections origin = ∅)
    {n : M.Atom} (degree : M.degreeIn current.state n = 4)
    (lowest : M.IsLowestIn (M.proposition1218MainudCandidates origin current) n) :
    n ∈ M.proposition1218MainudX1 origin := by
  have anchor := (Finset.mem_filter.mp lowest.1).1
  have available : (M.proposition1218MainudCandidates origin current).Nonempty := ⟨n, lowest.1⟩
  have selected : if (M.proposition1218MainudCandidates origin current).Nonempty
      then M.IsLowestIn (M.proposition1218MainudCandidates origin current) n
      else M.IsLowestIn current.upper n := by
    simpa only [ite_eq_left available] using lowest
  have notX0 := p1218_mainud_four_anchor_not_x0 path acyclic regular noTwo top bottom source lower none
    anchor degree selected
  rcases (Finset.mem_filter.mp lowest.1).2 with labels | three
  · exact (Finset.mem_union.mp labels).resolve_left notX0
  · omega

end Boltzmann.Molecule.RawIncidence
