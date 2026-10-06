module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectTrace
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoBoundaryCharge

/-!
# Exact degree loss at the boundary of a terminal SELECT union

A current atom in the allowed carrier cannot touch two different terminal
parts: those two actual incidences give a bridge with two ov edges. When
two intact segments through a surviving atom meet the whole terminal union,
their cut atoms therefore lie in one connected part. The lower forest then
identifies these affected maximal segments.

Consequently cutting the entire terminal union creates at most one new
fixed port at each surviving atom in the allowed carrier. The usual cut
degree identity gives the exact boundary indicator, with all old adjacency
and intactness read in the same whole current state. No connectivity of
the entire union or original degree-four premise is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A common current neighbor in the allowed carrier forces two terminal
parts to coincide, by the actual two-edge bridge through that neighbor. -/
theorem p1218_selectTerminal_part_eq
    {S H : Finset M.Atom} {G : Finset (Finset M.Atom)}
    (family : M.proposition1218StageThreeSelectFamily S H G)
    (terminal : M.proposition1218StageThreeSelectTerminal S H G)
    {A B : Finset M.Atom} (hA : A ∈ G) (hB : B ∈ G)
    {q : M.Atom} (hq : q ∈ H)
    (left : ∃ a ∈ A, M.proposition1218OvAdjacentIn S a q)
    (right : ∃ b ∈ B, M.proposition1218OvAdjacentIn S q b) : A = B := by
  classical
  by_contra different
  obtain ⟨a, ha, adjacentLeft⟩ := left
  obtain ⟨b, hb, adjacentRight⟩ := right
  have aH := (family.1 A hA).2.1 ha
  have bH := (family.1 B hB).2.1 hb
  let bridge : M.proposition1218StageThreeSelectBridge S H G 2 :=
    { left := A
      right := B
      left_mem := hA
      right_mem := hB
      distinct := different
      node := fun i => if i.val = 0 then a else if i.val = 1 then q else b
      node_mem := by
        intro i
        split_ifs
        · exact aH
        · exact hq
        · exact bH
      adjacent := by
        intro i
        have cases : i.val = 0 ∨ i.val = 1 := by
          have bound := i.isLt
          omega
        rcases cases with zero | one
        · simpa [zero] using adjacentLeft
        · simpa [one] using adjacentRight
      first := by simpa using ha
      last := by simpa using hb }
  exact terminal ⟨2, by omega, ⟨bridge⟩⟩

/-- Cutting the whole terminal union lowers each surviving carrier atom's
degree by exactly its original ov-boundary indicator. -/
theorem p1218_selectTerminal_degree_law
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {H : Finset M.Atom} (hH : H ⊆ U.lower)
    {G : Finset (Finset M.Atom)}
    (family : M.proposition1218StageThreeSelectFamily U.state H G)
    (terminal : M.proposition1218StageThreeSelectTerminal U.state H G)
    {q : M.Atom} (hq : q ∈ H \ G.biUnion id) :
    M.degreeIn (U.state \ G.biUnion id) q +
      (if q ∈ M.proposition1218StageTwoOvBoundary U.state H (G.biUnion id)
        then 1 else 0) = M.degreeIn U.state q := by
  classical
  let C := G.biUnion id
  have qH : q ∈ H := (Finset.mem_sdiff.mp hq).1
  have outside : q ∉ C := (Finset.mem_sdiff.mp hq).2
  have hHS : H ⊆ U.state := hH.trans (proposition1217_lower_subset_state U)
  have loss : (M.newlyFixedPortsAt U.state (U.state \ C) q).card ≤ 1 := by
    apply p1218_boundary_newlyFixed_card_le_one_of_segment_unique hpath hacyclic
    intro e f intactE intactF qE qF meetsE meetsF
    obtain ⟨a, haC, aE⟩ := meetsE
    obtain ⟨b, hbC, bF⟩ := meetsF
    obtain ⟨A, hA, ha⟩ := Finset.mem_biUnion.mp haC
    obtain ⟨B, hB, hb⟩ := Finset.mem_biUnion.mp hbC
    have aq : a ≠ q := by
      intro equal
      exact outside (equal ▸ haC)
    have qb : q ≠ b := by
      intro equal
      exact outside (equal.symm ▸ hbC)
    have same : A = B := p1218_selectTerminal_part_eq family terminal hA hB qH
      ⟨a, ha, M.ovParentIn_or_of_common_segment hpath intactE aE qE aq⟩
      ⟨b, hb, M.ovParentIn_or_of_common_segment hpath intactF qF bF qb⟩
    have bA : b ∈ A := same.symm ▸ hb
    have part := family.1 A hA
    have qOutsideA : q ∈ U.lower \ A := Finset.mem_sdiff.mpr
      ⟨hH qH, fun member => outside (Finset.mem_biUnion.mpr ⟨A, hA, member⟩)⟩
    exact p1218_boundary_affected_segment_unique hpath hnoTwo hbond forest hno
      (part.2.1.trans hH) part.1 part.2.2 qOutsideA
      intactE intactF qE qF ⟨a, ha, aE⟩ ⟨b, bA, bF⟩
  have fixedCard : (M.newlyFixedPortsAt U.state (U.state \ C) q).card =
      if q ∈ M.proposition1218StageTwoOvBoundary U.state H C then 1 else 0 := by
    by_cases boundary : q ∈ M.proposition1218StageTwoOvBoundary U.state H C
    · rw [ite_eq_left boundary]
      have positive : 0 < (M.newlyFixedPortsAt U.state (U.state \ C) q).card :=
        Finset.card_pos.mpr
          ((p1218_boundary_newlyFixed_nonempty_iff hpath hreg hHS hq).mpr boundary)
      omega
    · rw [ite_eq_right boundary,
        p1218_boundary_newlyFixed_eq_empty_of_not_mem hpath hreg hHS hq boundary,
        Finset.card_empty]
  have law := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg Finset.sdiff_subset
    (Finset.mem_sdiff.mpr ⟨hHS qH, outside⟩)
  rw [fixedCard] at law
  exact law

end Boltzmann.Molecule.RawIncidence
