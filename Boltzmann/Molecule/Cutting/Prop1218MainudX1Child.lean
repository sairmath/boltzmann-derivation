module

public import Boltzmann.Molecule.Cutting.Prop1218MainudFourAnchorFull
public import Boltzmann.Molecule.Cutting.DegThree

/-!
# The fixed original X1 carrier has at most one X1 ov-child per atom

The degree-three rule leaves only one live bottom port. In the other X1
rule, a bottom port is occupied by the original child in X0 or lower.
That same port cannot see an X1 C-atom: C endpoints are unique, and a
lower intermediate would contradict the original UD no-reverse condition.
Two remaining different X1 children would require three bottom ports.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem seen_C_unique
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {p : M.Port} (side : M.portSide p = .bottom) {a b : M.Atom}
    (aC : M.atomKind a = .C) (bC : M.atomKind b = .C)
    (first : M.SeesAtom p a) (second : M.SeesAtom p b) : a = b := by
  rcases M.eq_or_precedes_of_seesAtom_bottom path side first second bC with equal | before
  · exact equal
  · rcases M.eq_or_precedes_of_seesAtom_bottom path side second first aC with equal | after
    · exact equal.symm
    · exact False.elim (acyclic a (Relation.TransGen.trans before after))

private theorem outside_child_port_not_X1
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {p : M.Port} (side : M.portSide p = .bottom) (intact : M.SegmentIntact U.state (M.portEdge p))
    {a b : M.Atom} (target : a ∈ M.proposition1218MainudX0 U ∪ U.lower)
    (inX1 : b ∈ M.proposition1218MainudX1 U)
    (first : M.SeesAtom p a) (second : M.SeesAtom p b) : False := by
  have bProperties := (p1218_mainud_sets_properties U).2.1 b inX1
  rcases Finset.mem_union.mp target with x0 | lower
  · have aC := ((p1218_mainud_sets_properties U).1 a x0).2
    have equal := seen_C_unique path acyclic side aC bProperties.2 first second
    exact (Finset.mem_filter.mp inX1).2.2.1 (equal ▸ x0)
  · have different : a ≠ b := fun equal =>
      Finset.disjoint_left.mp U.disjoint_parts bProperties.1 (equal ▸ lower)
    have before := (M.eq_or_precedes_of_seesAtom_bottom path side first second bProperties.2).resolve_left different
    rcases M.ovParentIn_or_of_common_segment path intact
        (M.mem_segmentAtoms_of_seesAtom first) (M.mem_segmentAtoms_of_seesAtom second) different with down | up
    · exact p1218_not_ovParentIn_lower_upper path noReverse lower bProperties.1 down
    · have after := M.precedes_of_ovParent path (M.ovParent_of_ovParentIn up)
      exact acyclic a (Relation.TransGen.trans before after)

/-- Every fixed original X1 atom has at most one X1 ov-child. Both original
X1 defining cases discharge this fact from actual port anatomy and the UD
condition, instead of assuming the hypothesis of the component lemma. -/
theorem p1218_mainud_x1_ovChild_unique
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {n a b : M.Atom} (hn : n ∈ M.proposition1218MainudX1 U)
    (ha : a ∈ M.proposition1218MainudX1 U) (hb : b ∈ M.proposition1218MainudX1 U)
    (first : M.OvParentIn U.state n a) (second : M.OvParentIn U.state n b) : a = b := by
  classical
  have nProperties := (p1218_mainud_sets_properties U).2.1 n hn
  have aC := ((p1218_mainud_sets_properties U).2.1 a ha).2
  have bC := ((p1218_mainud_sets_properties U).2.1 b hb).2
  obtain ⟨p, pOwner, pSide, ip, aNe, pa⟩ := first
  obtain ⟨q, qOwner, qSide, iq, bNe, qb⟩ := second
  have fromSamePort (equal : p = q) : a = b :=
    seen_C_unique path acyclic pSide aC bC pa (equal.symm ▸ qb)
  rcases (Finset.mem_filter.mp hn).2.2.2 with three | ⟨c, hc, child⟩
  · have otherSide : M.atomKind n = .C → ∀ port : M.Port, M.portAtom port = n →
        M.portSide port ≠ .bottom → M.portForm U.state port ≠ .nonemptyEnd .fixed := by
      intro kind port owner side
      have isTop : M.portSide port = .top := by
        cases h : M.portSide port with
        | bottom => exact False.elim (side h)
        | top => rfl
      exact noTop port (owner.symm ▸ nProperties.1) (owner.symm ▸ kind) isTop
    apply fromSamePort
    exact M.livePortIn_unique_on_side path regular top bottom
      (proposition1217_upper_subset_state U nProperties.1) three otherSide
      pOwner pSide ⟨ip, a, M.mem_segmentAtoms_of_seesAtom pa, by simpa only [pOwner] using aNe⟩
      qOwner qSide ⟨iq, b, M.mem_segmentAtoms_of_seesAtom qb, by simpa only [qOwner] using bNe⟩
  · obtain ⟨r, rOwner, rSide, ir, _, rc⟩ := child
    have rp : r ≠ p := by
      intro equal
      exact outside_child_port_not_X1 path acyclic noReverse rSide ir hc ha rc (equal.symm ▸ pa)
    have rq : r ≠ q := by
      intro equal
      exact outside_child_port_not_X1 path acyclic noReverse rSide ir hc hb rc (equal.symm ▸ qb)
    have pBottom := (M.mem_bottomPortsAt n p).mpr ⟨pOwner, pSide⟩
    have qBottom := (M.mem_bottomPortsAt n q).mpr ⟨qOwner, qSide⟩
    have rBottom := (M.mem_bottomPortsAt n r).mpr ⟨rOwner, rSide⟩
    apply fromSamePort
    exact M.eq_of_mem_card_two (M.card_bottomPortsAt bottom n) pBottom qBottom rBottom rp.symm rq.symm

end Boltzmann.Molecule.RawIncidence
