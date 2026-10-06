module

public import Boltzmann.Molecule.Section15BoundaryBalance
public import Boltzmann.Molecule.Cutting.Section15MaintrDnConnectionCounts

/-!
# Section 15: the exact original lower-closure boundary

Source: arXiv:2408.07818v3, Proposition 15.1 case (2), page 186.
The top boundary of the literal lower closure is exactly its original
connecting-bond set. Finite two-top/two-bottom port balance then identifies
the bottom boundary count used by Proposition 15.2 with that same count.
Reversal here is only a finite incidence identity on unchanged atoms and
edges; no physical trajectory, event time, or reduction is reversed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Raw direction reversal exchanges boundaries without changing edge identity. -/
theorem section15BottomBoundary_reverse_eq_topBoundary (A : Finset M.Atom) :
    M.toyReverse.section15BottomBoundary A = M.section15TopBoundary A := by
  ext e
  simp only [mem_section15BottomBoundary, mem_section15TopBoundary,
    M.toyReverse_edgeAtAtomOnSide, Side.toyReverse, M.toyReverse_parentVia]
  constructor
  · rintro ⟨incident, outside⟩
    exact ⟨incident, fun ⟨a, ha, b, hb, via⟩ => outside ⟨b, hb, a, ha, via⟩⟩
  · rintro ⟨incident, outside⟩
    exact ⟨incident, fun ⟨a, ha, b, hb, via⟩ => outside ⟨b, hb, a, ha, via⟩⟩

/-- The lower closure has exactly the original base-to-closure bonds at its top. -/
theorem section15TopBoundary_XMinus_eq_lowerConnections
    (orientation : M.BondOrientationWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (A : Finset M.Atom) :
    M.section15TopBoundary (M.section15XMinus orientation A) =
      M.section15LowerConnections orientation A := by
  have boundary := M.toyReverse.section15BottomBoundary_XPlus_eq_upperConnections
    (M.toyReverse_bondOrientation orientation) (M.toyReverse_twoBottomPorts top) A
  rw [M.section15MaintrDn_reverse_XPlus orientation A,
    M.section15BottomBoundary_reverse_eq_topBoundary,
    M.section15MaintrDn_reverse_connections orientation A] at boundary
  exact boundary

/-- Exact original lower-connection cardinality at the top boundary. -/
theorem section15TopBoundary_XMinus_card
    (orientation : M.BondOrientationWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (A : Finset M.Atom) :
    (M.section15TopBoundary (M.section15XMinus orientation A)).card =
      (M.section15LowerConnections orientation A).card :=
  congrArg Finset.card (M.section15TopBoundary_XMinus_eq_lowerConnections orientation top A)

/-- Proposition 15.2 uses the bottom boundary of the ORIGINAL lower closure.
Its count equals the original lower-connection count by proved port balance. -/
theorem section15BottomBoundary_XMinus_card (path : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (A : Finset M.Atom) :
    (M.section15BottomBoundary (M.section15XMinus orientation A)).card =
      (M.section15LowerConnections orientation A).card := by
  rw [← M.section15TopBoundary_card_eq_bottomBoundary path top bottom,
    M.section15TopBoundary_XMinus_card orientation top]

/-- A combinatorial reversed witness gives an original transversal witness.
This construction contains no phase-space or physical-history data. -/
def Section15TransversalWitness.ofToyReverse {A : Finset M.Atom}
    (w : M.toyReverse.Section15TransversalWitness A) : M.Section15TransversalWitness A where
  plus := w.minus
  minus := w.plus
  disjoint := w.disjoint.symm
  cover := by rw [Finset.union_comm]; exact w.cover
  minus_not_parent := by
    intro a ha b hb parent
    have reversed := (M.toyReverse_parent b a).mpr parent
    rcases Finset.mem_union.mp hb with base | lower
    · exact w.base_not_parent b base a ha reversed
    · exact w.minus_not_parent b lower a (Finset.mem_union_right A ha) reversed
  base_not_parent := by
    intro a ha b hb parent
    exact w.minus_not_parent b hb a (Finset.mem_union_left w.plus ha)
      ((M.toyReverse_parent b a).mpr parent)

/-- The literal lower closure has a constructed original transversal witness. -/
def Section15TransversalWitness.lowerClosure {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) :
    M.Section15TransversalWitness (M.section15XMinus orientation A) := by
  have reversed := (w.toyReverse.upperClosure (M.toyReverse_bondOrientation orientation)
    (M.toyReverse_twoTopPorts bottom) (M.toyReverse_twoBottomPorts top)).ofToyReverse
  rw [M.section15MaintrDn_reverse_XPlus orientation A] at reversed
  exact reversed

end
end Boltzmann.Molecule.RawIncidence
