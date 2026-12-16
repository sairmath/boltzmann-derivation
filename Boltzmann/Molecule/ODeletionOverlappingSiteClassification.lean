module

public import Boltzmann.Molecule.OSurgery

/-!
# Classification of overlapping O-deletion sites at distinct atoms

This module isolates the incidence classification of two O-deletion sites at
distinct atoms whose four-edge sets overlap.  It does not construct a
post-deletion site or a common target.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace RawIncidence

/-- An edge with incidences on both local sides is a bond in certified
particle-line data.  The endpoint atoms need not be distinct. -/
theorem LinePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence
    {M : RawIncidence} (h : M.LinePathWellFormed) {edge : M.Edge}
    {bottomAtom topAtom : M.Atom}
    (hbottom : M.EdgeAtAtomOnSide bottomAtom .bottom edge)
    (htop : M.EdgeAtAtomOnSide topAtom .top edge) :
    M.edgeForm edge = .bond := by
  rcases (M.edgeAtAtomOnSide_iff bottomAtom .bottom edge).mp hbottom with
    ⟨bottomPort, _, hbottomSide, hbottomEdge⟩
  rcases (M.edgeAtAtomOnSide_iff topAtom .top edge).mp htop with
    ⟨topPort, _, htopSide, htopEdge⟩
  have hbottomMem : bottomPort ∈ M.portsOfEdge edge :=
    (M.mem_portsOfEdge edge bottomPort).mpr hbottomEdge
  have htopMem : topPort ∈ M.portsOfEdge edge :=
    (M.mem_portsOfEdge edge topPort).mpr htopEdge
  cases hedge : M.edgeForm edge with
  | bond => rfl
  | nonemptyEnd status =>
      have hcard : (M.portsOfEdge edge).card = 1 :=
        h.nonemptyEndArity edge status hedge
      have hports : bottomPort = topPort :=
        (Finset.card_eq_one_iff_existsUnique.mp hcard).unique
          hbottomMem htopMem
      subst topPort
      simp [hbottomSide] at htopSide
  | emptyEnd =>
      have hempty : M.portsOfEdge edge = ∅ :=
        M.portsOfEdge_eq_empty_of_emptyEnd h.emptyEndArity hedge
      rw [hempty] at hbottomMem
      simp at hbottomMem

end RawIncidence

namespace ODeletionSite

/-- Membership in the four removed identities is equivalent to incidence at
the site's atom on one of its two sides. -/
theorem mem_removedEdges_iff_exists_edgeAtAtomOnSide
    {M : RawIncidence} (site : ODeletionSite M) (edge : M.Edge) :
    edge ∈ site.removedEdges ↔
      ∃ side : Side, M.EdgeAtAtomOnSide site.atom side edge := by
  constructor
  · rw [site.mem_removedEdges_iff edge]
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨.bottom, site.first.serial.1⟩
    · exact ⟨.top, site.first.serial.2.1⟩
    · exact ⟨.bottom, site.second.serial.1⟩
    · exact ⟨.top, site.second.serial.2.1⟩
  · rintro ⟨side, hincidence⟩
    exact site.edgeAtAtom_mem_removedEdges hincidence

/-- A shared removed edge of two sites at distinct atoms has those atoms on
opposite sides of that edge. -/
theorem shared_edge_opposite_incidence
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (first second : ODeletionSite M) (hatoms : first.atom ≠ second.atom)
    {edge : M.Edge}
    (hedge : edge ∈ first.removedEdges ∩ second.removedEdges) :
    (M.EdgeAtAtomOnSide first.atom .bottom edge ∧
        M.EdgeAtAtomOnSide second.atom .top edge) ∨
      (M.EdgeAtAtomOnSide first.atom .top edge ∧
        M.EdgeAtAtomOnSide second.atom .bottom edge) := by
  have hfirstMem : edge ∈ first.removedEdges := (Finset.mem_inter.mp hedge).1
  have hsecondMem : edge ∈ second.removedEdges := (Finset.mem_inter.mp hedge).2
  rcases (first.mem_removedEdges_iff_exists_edgeAtAtomOnSide edge).mp hfirstMem with
    ⟨firstSide, hfirst⟩
  rcases (second.mem_removedEdges_iff_exists_edgeAtAtomOnSide edge).mp hsecondMem with
    ⟨secondSide, hsecond⟩
  cases firstSide <;> cases secondSide
  · exact False.elim (hatoms (hpath.eq_atom_of_edgeAtAtomOnSide hfirst hsecond))
  · exact Or.inl ⟨hfirst, hsecond⟩
  · exact Or.inr ⟨hfirst, hsecond⟩
  · exact False.elim (hatoms (hpath.eq_atom_of_edgeAtAtomOnSide hfirst hsecond))

/-- Every shared removed edge of sites at distinct atoms is the bond directly
joining their two atoms. -/
theorem shared_edge_is_bond
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (first second : ODeletionSite M) (hatoms : first.atom ≠ second.atom)
    {edge : M.Edge}
    (hedge : edge ∈ first.removedEdges ∩ second.removedEdges) :
    M.edgeForm edge = .bond := by
  rcases first.shared_edge_opposite_incidence hpath second hatoms hedge with
    hforward | hbackward
  · exact hpath.edgeForm_eq_bond_of_bottom_top_incidence
      hforward.1 hforward.2
  · exact hpath.edgeForm_eq_bond_of_bottom_top_incidence
      hbackward.2 hbackward.1

/-- Under parent acyclicity, all shared removed edges between sites at
distinct atoms have one common orientation. -/
theorem shared_edges_uniform_orientation
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (first second : ODeletionSite M) (hatoms : first.atom ≠ second.atom) :
    (∀ edge ∈ first.removedEdges ∩ second.removedEdges,
        M.EdgeAtAtomOnSide first.atom .bottom edge ∧
          M.EdgeAtAtomOnSide second.atom .top edge) ∨
      (∀ edge ∈ first.removedEdges ∩ second.removedEdges,
        M.EdgeAtAtomOnSide first.atom .top edge ∧
          M.EdgeAtAtomOnSide second.atom .bottom edge) := by
  classical
  by_cases hoverlap : (first.removedEdges ∩ second.removedEdges).Nonempty
  · rcases hoverlap with ⟨pivot, hpivot⟩
    rcases first.shared_edge_opposite_incidence hpath second hatoms hpivot with
      hpivotForward | hpivotBackward
    · apply Or.inl
      intro edge hedge
      rcases first.shared_edge_opposite_incidence hpath second hatoms hedge with
        hforward | hbackward
      · exact hforward
      · have hpivotBond : M.edgeForm pivot = .bond :=
          first.shared_edge_is_bond hpath second hatoms hpivot
        have hedgeBond : M.edgeForm edge = .bond :=
          first.shared_edge_is_bond hpath second hatoms hedge
        have hparentForward : M.Parent first.atom second.atom :=
          ⟨pivot, hpivotBond, hpivotForward⟩
        have hparentBackward : M.Parent second.atom first.atom :=
          ⟨edge, hedgeBond, hbackward.2, hbackward.1⟩
        exact False.elim
          (hacyclic.precedes_asymm
            (M.precedes_of_parent hparentForward)
            (M.precedes_of_parent hparentBackward))
    · apply Or.inr
      intro edge hedge
      rcases first.shared_edge_opposite_incidence hpath second hatoms hedge with
        hforward | hbackward
      · have hpivotBond : M.edgeForm pivot = .bond :=
          first.shared_edge_is_bond hpath second hatoms hpivot
        have hedgeBond : M.edgeForm edge = .bond :=
          first.shared_edge_is_bond hpath second hatoms hedge
        have hparentBackward : M.Parent second.atom first.atom :=
          ⟨pivot, hpivotBond, hpivotBackward.2, hpivotBackward.1⟩
        have hparentForward : M.Parent first.atom second.atom :=
          ⟨edge, hedgeBond, hforward⟩
        exact False.elim
          (hacyclic.precedes_asymm
            (M.precedes_of_parent hparentBackward)
            (M.precedes_of_parent hparentForward))
      · exact hbackward
  · apply Or.inl
    intro edge hedge
    exact False.elim (hoverlap ⟨edge, hedge⟩)

/-- Two deletion sites at distinct atoms can share at most the two edges on
one local side. -/
theorem card_inter_removedEdges_le_two
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (first second : ODeletionSite M) (hatoms : first.atom ≠ second.atom) :
    (first.removedEdges ∩ second.removedEdges).card ≤ 2 := by
  classical
  rcases first.shared_edges_uniform_orientation hpath hacyclic second hatoms with
    hforward | hbackward
  · calc
      (first.removedEdges ∩ second.removedEdges).card ≤
          ({first.first.lower, first.second.lower} : Finset M.Edge).card := by
        apply Finset.card_le_card
        intro edge hedge
        rcases hforward edge hedge with ⟨hfirst, _⟩
        simpa using (first.bottom_edges edge).mp hfirst
      _ ≤ 2 := Finset.card_le_two
  · calc
      (first.removedEdges ∩ second.removedEdges).card ≤
          ({first.first.upper, first.second.upper} : Finset M.Edge).card := by
        apply Finset.card_le_card
        intro edge hedge
        rcases hbackward edge hedge with ⟨hfirst, _⟩
        simpa using (first.top_edges edge).mp hfirst
      _ ≤ 2 := Finset.card_le_two

/-- Uniform orientation, packaged as exact parent-bond witnesses. -/
theorem shared_edges_uniform_parentVia
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (first second : ODeletionSite M) (hatoms : first.atom ≠ second.atom) :
    (∀ edge ∈ first.removedEdges ∩ second.removedEdges,
        M.ParentVia edge first.atom second.atom) ∨
      (∀ edge ∈ first.removedEdges ∩ second.removedEdges,
        M.ParentVia edge second.atom first.atom) := by
  rcases first.shared_edges_uniform_orientation hpath hacyclic second hatoms with
    hforward | hbackward
  · apply Or.inl
    intro edge hedge
    exact ⟨first.shared_edge_is_bond hpath second hatoms hedge,
      hforward edge hedge⟩
  · apply Or.inr
    intro edge hedge
    have horientation := hbackward edge hedge
    exact ⟨first.shared_edge_is_bond hpath second hatoms hedge,
      horientation.2, horientation.1⟩

private theorem pair_eq_pair_cases
    {M : RawIncidence} {firstA firstB secondA secondB : M.Edge}
    (hfirst : firstA ≠ firstB)
    (heq : ({firstA, firstB} : Finset M.Edge) = {secondA, secondB}) :
    (firstA = secondA ∧ firstB = secondB) ∨
      (firstA = secondB ∧ firstB = secondA) := by
  have hfirstA : firstA = secondA ∨ firstA = secondB := by
    have : firstA ∈ ({secondA, secondB} : Finset M.Edge) := by
      rw [← heq]
      simp
    simpa using this
  have hfirstB : firstB = secondA ∨ firstB = secondB := by
    have : firstB ∈ ({secondA, secondB} : Finset M.Edge) := by
      rw [← heq]
      simp
    simpa using this
  rcases hfirstA with hfirstA | hfirstA
  · apply Or.inl
    refine ⟨hfirstA, ?_⟩
    rcases hfirstB with hfirstB | hfirstB
    · exact False.elim (hfirst (hfirstA.trans hfirstB.symm))
    · exact hfirstB
  · apply Or.inr
    refine ⟨hfirstA, ?_⟩
    rcases hfirstB with hfirstB | hfirstB
    · exact hfirstB
    · exact False.elim (hfirst (hfirstA.trans hfirstB.symm))

/-- A two-edge overlap is exactly one full local side at each atom.  The two
strand identities may match directly or after swapping the second site's
strand order. -/
theorem inter_removedEdges_eq_sidePairs_of_card_eq_two
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (first second : ODeletionSite M) (hatoms : first.atom ≠ second.atom)
    (hcard : (first.removedEdges ∩ second.removedEdges).card = 2) :
    ((first.removedEdges ∩ second.removedEdges =
          {first.first.lower, first.second.lower} ∧
        first.removedEdges ∩ second.removedEdges =
          {second.first.upper, second.second.upper}) ∧
      ((first.first.lower = second.first.upper ∧
          first.second.lower = second.second.upper) ∨
        (first.first.lower = second.second.upper ∧
          first.second.lower = second.first.upper))) ∨
    ((first.removedEdges ∩ second.removedEdges =
          {first.first.upper, first.second.upper} ∧
        first.removedEdges ∩ second.removedEdges =
          {second.first.lower, second.second.lower}) ∧
      ((first.first.upper = second.first.lower ∧
          first.second.upper = second.second.lower) ∨
        (first.first.upper = second.second.lower ∧
          first.second.upper = second.first.lower))) := by
  classical
  rcases first.shared_edges_uniform_orientation hpath hacyclic second hatoms with
    hforward | hbackward
  · apply Or.inl
    have hfirstSubset :
        first.removedEdges ∩ second.removedEdges ⊆
          ({first.first.lower, first.second.lower} : Finset M.Edge) := by
      intro edge hedge
      simpa using (first.bottom_edges edge).mp (hforward edge hedge).1
    have hsecondSubset :
        first.removedEdges ∩ second.removedEdges ⊆
          ({second.first.upper, second.second.upper} : Finset M.Edge) := by
      intro edge hedge
      simpa using (second.top_edges edge).mp (hforward edge hedge).2
    have hfirstEq :
        first.removedEdges ∩ second.removedEdges =
          ({first.first.lower, first.second.lower} : Finset M.Edge) := by
      apply Finset.eq_of_subset_of_card_le hfirstSubset
      rw [Finset.card_pair first.first_lower_ne_second_lower, hcard]
    have hsecondEq :
        first.removedEdges ∩ second.removedEdges =
          ({second.first.upper, second.second.upper} : Finset M.Edge) := by
      apply Finset.eq_of_subset_of_card_le hsecondSubset
      rw [Finset.card_pair second.first_upper_ne_second_upper, hcard]
    refine ⟨⟨hfirstEq, hsecondEq⟩, ?_⟩
    apply pair_eq_pair_cases first.first_lower_ne_second_lower
    exact hfirstEq.symm.trans hsecondEq
  · apply Or.inr
    have hfirstSubset :
        first.removedEdges ∩ second.removedEdges ⊆
          ({first.first.upper, first.second.upper} : Finset M.Edge) := by
      intro edge hedge
      simpa using (first.top_edges edge).mp (hbackward edge hedge).1
    have hsecondSubset :
        first.removedEdges ∩ second.removedEdges ⊆
          ({second.first.lower, second.second.lower} : Finset M.Edge) := by
      intro edge hedge
      simpa using (second.bottom_edges edge).mp (hbackward edge hedge).2
    have hfirstEq :
        first.removedEdges ∩ second.removedEdges =
          ({first.first.upper, first.second.upper} : Finset M.Edge) := by
      apply Finset.eq_of_subset_of_card_le hfirstSubset
      rw [Finset.card_pair first.first_upper_ne_second_upper, hcard]
    have hsecondEq :
        first.removedEdges ∩ second.removedEdges =
          ({second.first.lower, second.second.lower} : Finset M.Edge) := by
      apply Finset.eq_of_subset_of_card_le hsecondSubset
      rw [Finset.card_pair second.first_lower_ne_second_lower, hcard]
    refine ⟨⟨hfirstEq, hsecondEq⟩, ?_⟩
    apply pair_eq_pair_cases first.first_upper_ne_second_upper
    exact hfirstEq.symm.trans hsecondEq

/-- The finite critical-pair shapes for nonempty overlap of O-deletion sites
at distinct atoms. -/
inductive OverlapShape {M : RawIncidence}
    (first second : ODeletionSite M) : Prop where
  | singleForward (edge : M.Edge)
      (intersection_eq :
        first.removedEdges ∩ second.removedEdges = {edge})
      (parentVia : M.ParentVia edge first.atom second.atom)
      (firstPosition :
        edge = first.first.lower ∨ edge = first.second.lower)
      (secondPosition :
        edge = second.first.upper ∨ edge = second.second.upper) :
      OverlapShape first second
  | singleBackward (edge : M.Edge)
      (intersection_eq :
        first.removedEdges ∩ second.removedEdges = {edge})
      (parentVia : M.ParentVia edge second.atom first.atom)
      (firstPosition :
        edge = first.first.upper ∨ edge = first.second.upper)
      (secondPosition :
        edge = second.first.lower ∨ edge = second.second.lower) :
      OverlapShape first second
  | doubleForward
      (intersection_eq_first :
        first.removedEdges ∩ second.removedEdges =
          {first.first.lower, first.second.lower})
      (intersection_eq_second :
        first.removedEdges ∩ second.removedEdges =
          {second.first.upper, second.second.upper})
      (strandPairing :
        (first.first.lower = second.first.upper ∧
            first.second.lower = second.second.upper) ∨
          (first.first.lower = second.second.upper ∧
            first.second.lower = second.first.upper)) :
      OverlapShape first second
  | doubleBackward
      (intersection_eq_first :
        first.removedEdges ∩ second.removedEdges =
          {first.first.upper, first.second.upper})
      (intersection_eq_second :
        first.removedEdges ∩ second.removedEdges =
          {second.first.lower, second.second.lower})
      (strandPairing :
        (first.first.upper = second.first.lower ∧
            first.second.upper = second.second.lower) ∨
          (first.first.upper = second.second.lower ∧
            first.second.upper = second.first.lower)) :
      OverlapShape first second

/-- Every nonempty overlap of sites at distinct atoms in path-well-formed,
parent-acyclic incidence data is one of the four finite critical-pair shapes
above. -/
theorem overlapShape_of_nonempty
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (first second : ODeletionSite M) (hatoms : first.atom ≠ second.atom)
    (hoverlap : (first.removedEdges ∩ second.removedEdges).Nonempty) :
    OverlapShape first second := by
  classical
  have hpositive : 0 < (first.removedEdges ∩ second.removedEdges).card :=
    Finset.card_pos.mpr hoverlap
  have hle : (first.removedEdges ∩ second.removedEdges).card ≤ 2 :=
    first.card_inter_removedEdges_le_two hpath hacyclic second hatoms
  have hcases :
      (first.removedEdges ∩ second.removedEdges).card = 1 ∨
        (first.removedEdges ∩ second.removedEdges).card = 2 := by
    omega
  rcases hcases with hsingle | hdouble
  · rcases Finset.card_eq_one.mp hsingle with ⟨edge, hintersection⟩
    have hedge : edge ∈ first.removedEdges ∩ second.removedEdges := by
      rw [hintersection]
      simp
    rcases first.shared_edge_opposite_incidence hpath second hatoms hedge with
      hforward | hbackward
    · apply OverlapShape.singleForward edge hintersection
      · exact ⟨first.shared_edge_is_bond hpath second hatoms hedge,
          hforward⟩
      · exact (first.bottom_edges edge).mp hforward.1
      · exact (second.top_edges edge).mp hforward.2
    · apply OverlapShape.singleBackward edge hintersection
      · exact ⟨first.shared_edge_is_bond hpath second hatoms hedge,
          hbackward.2, hbackward.1⟩
      · exact (first.top_edges edge).mp hbackward.1
      · exact (second.bottom_edges edge).mp hbackward.2
  · rcases first.inter_removedEdges_eq_sidePairs_of_card_eq_two
        hpath hacyclic second hatoms hdouble with hforward | hbackward
    · exact OverlapShape.doubleForward
        hforward.1.1 hforward.1.2 hforward.2
    · exact OverlapShape.doubleBackward
        hbackward.1.1 hbackward.1.2 hbackward.2

end ODeletionSite

end

end Boltzmann.Molecule
