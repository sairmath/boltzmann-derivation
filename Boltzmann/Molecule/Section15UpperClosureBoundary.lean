module

public import Boltzmann.Molecule.Section15ClosureOrderConvex
public import Boltzmann.Molecule.Section15BoundaryLines

/-!
# The exact bottom boundary of the upper closure

Locked source: arXiv:2408.07818v3, Proposition 15.1 case (2), printed
page 186, applying Proposition 15.2 to `X⁺(A)`. The bottom boundary is
exactly the original bonds connecting `X⁺(A)` down to `A`, counted by edge
identity rather than by neighboring atoms. Two activating original bonds
exhaust the two bottom ports; thus no bottom free end can contribute.

The graph identity needs neither a physical collision realization nor a
new collision bound. No fullness, NoTwo, or desired cardinal estimate is
assumed. Identification of the raw closure with the source two-target-atom
closure remains subject to the existing explicit endpoint bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Two different actual child bonds exhaust every bottom port, including
ports whose incident edge was not assumed to be a bond. -/
theorem section15_two_bottom_bonds_exhaust_port
    (orientation : M.BondOrientationWellFormed) (bottom : M.AtomsHaveTwoBottomPorts)
    {n : M.Atom} {e f : M.BondEdge} (distinct : e ≠ f)
    (first : orientation.parentAtom e = n) (second : orientation.parentAtom f = n)
    {p : M.Port} (atAtom : M.portAtom p = n) (side : M.portSide p = .bottom) :
    p = orientation.portOnSide e .bottom ∨ p = orientation.portOnSide f .bottom := by
  have different : orientation.portOnSide e .bottom ≠ orientation.portOnSide f .bottom := by
    intro same
    apply distinct
    apply Subtype.ext
    simpa only [orientation.portEdge_portOnSide] using congrArg M.portEdge same
  have included : ({orientation.portOnSide e .bottom, orientation.portOnSide f .bottom} : Finset M.Port) ⊆
      M.portsAtAtomOnSide n .bottom := by
    intro q member
    rcases Finset.mem_insert.mp member with rfl | member
    · exact (M.mem_portsAtAtomOnSide _ _ _).mpr ⟨first, orientation.portSide_portOnSide e .bottom⟩
    · have eq := Finset.mem_singleton.mp member
      subst q
      exact (M.mem_portsAtAtomOnSide _ _ _).mpr ⟨second, orientation.portSide_portOnSide f .bottom⟩
  have exhausted : ({orientation.portOnSide e .bottom, orientation.portOnSide f .bottom} : Finset M.Port) =
      M.portsAtAtomOnSide n .bottom := by
    apply Finset.eq_of_subset_of_card_le included
    rw [Finset.card_pair different]
    exact le_of_eq (bottom n)
  have member := (M.mem_portsAtAtomOnSide n .bottom p).mpr ⟨atAtom, side⟩
  simpa only [← exhausted, Finset.mem_insert, Finset.mem_singleton] using member

/-- At an activated atom every bottom incident edge is one of its two
activating original bonds, with its actual child in the activating set. -/
theorem section15TwoChildrenIn_bottom_edge
    (orientation : M.BondOrientationWellFormed) (bottom : M.AtomsHaveTwoBottomPorts)
    {B : Finset M.Atom} {n : M.Atom} (activated : M.Section15TwoChildrenIn orientation B n)
    {edge : M.Edge} (incident : M.EdgeAtAtomOnSide n .bottom edge) :
    ∃ a ∈ B, M.ParentVia edge n a := by
  obtain ⟨e, f, distinct, first, second⟩ := activated
  obtain ⟨p, atAtom, side, atEdge⟩ := (M.edgeAtAtomOnSide_iff n .bottom edge).mp incident
  rcases M.section15_two_bottom_bonds_exhaust_port orientation bottom distinct first.1 second.1
    atAtom side with eq | eq
  · have edgeEq : e.val = edge := by simpa only [eq, orientation.portEdge_portOnSide] using atEdge
    refine ⟨orientation.childAtom e, first.2, ?_⟩
    simpa only [first.1, edgeEq] using orientation.parentVia_endpoints e
  · have edgeEq : f.val = edge := by simpa only [eq, orientation.portEdge_portOnSide] using atEdge
    refine ⟨orientation.childAtom f, second.2, ?_⟩
    simpa only [second.1, edgeEq] using orientation.parentVia_endpoints f

/-- The port-level assertion persists at every finite upper stage. -/
theorem section15XPlusStage_bottom_edge
    (orientation : M.BondOrientationWellFormed) (bottom : M.AtomsHaveTwoBottomPorts)
    (A : Finset M.Atom) (q : ℕ) {n : M.Atom} (member : n ∈ M.section15XPlusStage orientation A q)
    {edge : M.Edge} (incident : M.EdgeAtAtomOnSide n .bottom edge) :
    ∃ a ∈ M.section15XPlusStage orientation A q ∪ A, M.ParentVia edge n a := by
  induction q with
  | zero =>
      obtain ⟨a, inA, via⟩ := M.section15TwoChildrenIn_bottom_edge orientation bottom
        (Finset.mem_filter.mp member).2.2 incident
      exact ⟨a, Finset.mem_union_right _ inA, via⟩
  | succ q ih =>
      have previous : ∃ a ∈ M.section15XPlusStage orientation A q ∪ A, M.ParentVia edge n a := by
        rcases (Finset.mem_filter.mp member).2.2 with old | activated
        · exact ih old
        · exact M.section15TwoChildrenIn_bottom_edge orientation bottom activated incident
      obtain ⟨a, earlier, via⟩ := previous
      refine ⟨a, ?_, via⟩
      rcases Finset.mem_union.mp earlier with old | base
      · exact Finset.mem_union_left _ (M.section15XPlusStage_mono orientation A (Nat.le_succ q) old)
      · exact Finset.mem_union_right _ base

/-- Every bottom edge of the actual union is an original child bond into
that union or the original base. In particular it cannot be a bottom end. -/
theorem section15XPlus_bottom_edge
    (orientation : M.BondOrientationWellFormed) (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} {n : M.Atom} (member : n ∈ M.section15XPlus orientation A)
    {edge : M.Edge} (incident : M.EdgeAtAtomOnSide n .bottom edge) :
    ∃ a ∈ M.section15XPlus orientation A ∪ A, M.ParentVia edge n a := by
  obtain ⟨q, stage⟩ := (Finset.mem_filter.mp member).2
  obtain ⟨a, child, via⟩ := M.section15XPlusStage_bottom_edge orientation bottom A q stage incident
  refine ⟨a, ?_, via⟩
  rcases Finset.mem_union.mp child with stage | base
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, stage⟩)
  · exact Finset.mem_union_right _ base

/-- The source upper connection count uses original edge identities.
Distinct bonds connecting the same atoms are not collapsed to a neighbor. -/
def section15UpperConnections (M : RawIncidence) (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Finset M.Edge :=
  Finset.univ.filter fun edge =>
    ∃ n ∈ M.section15XPlus orientation A, ∃ a ∈ A, M.ParentVia edge n a

@[simp] theorem mem_section15UpperConnections
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) (edge : M.Edge) :
    edge ∈ M.section15UpperConnections orientation A ↔
      ∃ n ∈ M.section15XPlus orientation A, ∃ a ∈ A, M.ParentVia edge n a := by
  simp only [section15UpperConnections, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exact boundary equality, not merely an upper bound on its cardinality. -/
theorem section15BottomBoundary_XPlus_eq_upperConnections
    (orientation : M.BondOrientationWellFormed) (bottom : M.AtomsHaveTwoBottomPorts)
    (A : Finset M.Atom) :
    M.section15BottomBoundary (M.section15XPlus orientation A) = M.section15UpperConnections orientation A := by
  ext edge
  rw [M.mem_section15BottomBoundary, M.mem_section15UpperConnections]
  constructor
  · rintro ⟨⟨n, member, incident⟩, notInternal⟩
    obtain ⟨a, child, via⟩ := M.section15XPlus_bottom_edge orientation bottom member incident
    rcases Finset.mem_union.mp child with closure | base
    · exact False.elim (notInternal ⟨n, member, a, closure, via⟩)
    · exact ⟨n, member, a, base, via⟩
  · rintro ⟨n, member, a, base, via⟩
    refine ⟨⟨n, member, via.2.1⟩, ?_⟩
    rintro ⟨x, _, y, child, internal⟩
    have equal : a = y := (orientation.eq_childAtom_of_parentVia via).trans
      (orientation.eq_childAtom_of_parentVia internal).symm
    obtain ⟨q, stage⟩ := (Finset.mem_filter.mp child).2
    exact M.section15XPlusStage_not_mem orientation A q stage (equal ▸ base)

/-- Proposition 15.2's exact `q` for the upper closure is the source
upper connection count, on the very same original edge finset. -/
theorem section15BottomBoundary_XPlus_card
    (orientation : M.BondOrientationWellFormed) (bottom : M.AtomsHaveTwoBottomPorts)
    (A : Finset M.Atom) :
    (M.section15BottomBoundary (M.section15XPlus orientation A)).card =
      (M.section15UpperConnections orientation A).card :=
  congrArg Finset.card (M.section15BottomBoundary_XPlus_eq_upperConnections orientation bottom A)

/-- In a transversal decomposition, every original bond between the upper
closure and the base points down into the base. Thus the defined set is
also exactly the source's unoriented collection of connecting bonds. -/
theorem mem_section15UpperConnections_iff_connecting_bond
    (orientation : M.BondOrientationWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (edge : M.Edge) :
    edge ∈ M.section15UpperConnections orientation A ↔
      ∃ n ∈ M.section15XPlus orientation A, ∃ a ∈ A,
        M.ParentVia edge n a ∨ M.ParentVia edge a n := by
  rw [M.mem_section15UpperConnections]
  constructor
  · rintro ⟨n, hn, a, ha, via⟩
    exact ⟨n, hn, a, ha, Or.inl via⟩
  · rintro ⟨n, hn, a, ha, via | via⟩
    · exact ⟨n, hn, a, ha, via⟩
    · have plus : n ∈ w.plus := by
        rw [(M.section15X_oriented_eq orientation top bottom w).1] at hn
        exact (Finset.mem_inter.mp hn).2
      exact False.elim (w.base_not_parent a ha n plus ⟨edge, via⟩)

end
end Boltzmann.Molecule.RawIncidence
