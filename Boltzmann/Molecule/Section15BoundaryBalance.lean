module

public import Boltzmann.Molecule.Section15BoundaryLines

/-!
# Section 15: exact original top/bottom boundary balance

Source: arXiv:2408.07818v3, Proposition 15.2 and its application to the
lower closure in Proposition 15.1, pages 179 and 186. Each selected atom
has two actual top ports and two actual bottom ports. Same-side ports
have distinct original incident edges. Removing the same internal bonds
from both incident-edge sets proves equality of the boundary counts.
This is a finite incidence argument, not a reversed physical trajectory.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- The original edges at a chosen side of the selected atoms. -/
def section15SideEdges (M : RawIncidence) (A : Finset M.Atom) (side : Side) : Finset M.Edge :=
  (A.biUnion fun a => M.portsAtAtomOnSide a side).image M.portEdge

@[simp] theorem mem_section15SideEdges (A : Finset M.Atom) (side : Side) (e : M.Edge) :
    e ∈ M.section15SideEdges A side ↔ ∃ a ∈ A, M.EdgeAtAtomOnSide a side e := by
  simp only [section15SideEdges, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, ⟨a, ha, hp⟩, he⟩
    exact ⟨a, ha, (M.edgeAtAtomOnSide_iff a side e).mpr
      ⟨p, (M.mem_portsAtAtomOnSide a side p).mp hp |>.1,
        (M.mem_portsAtAtomOnSide a side p).mp hp |>.2, he⟩⟩
  · rintro ⟨a, ha, incident⟩
    obtain ⟨p, hpa, hps, hpe⟩ := (M.edgeAtAtomOnSide_iff a side e).mp incident
    exact ⟨p, ⟨a, ha, (M.mem_portsAtAtomOnSide a side p).mpr ⟨hpa, hps⟩⟩, hpe⟩

/-- Exact two-port counting retains edge identity, including parallel bonds. -/
theorem section15SideEdges_card (path : M.LinePathWellFormed)
    (A : Finset M.Atom) (side : Side)
    (arity : ∀ a : M.Atom, (M.portsAtAtomOnSide a side).card = 2) :
    (M.section15SideEdges A side).card = 2 * A.card := by
  unfold section15SideEdges
  rw [Finset.card_image_iff.mpr]
  · rw [Finset.card_biUnion]
    · simp only [arity, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    · intro a _ b _ different
      apply Finset.disjoint_left.mpr
      intro p ha hb
      exact different (((M.mem_portsAtAtomOnSide a side p).mp ha).1.symm.trans
        ((M.mem_portsAtAtomOnSide b side p).mp hb).1)
  · intro p hp q hq same
    obtain ⟨a, _, hpa⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨b, _, hqb⟩ := Finset.mem_biUnion.mp hq
    exact M.port_eq_of_portEdge_of_portSide path same
      ((M.mem_portsAtAtomOnSide a side p).mp hpa).2 rfl
      ((M.mem_portsAtAtomOnSide b side q).mp hqb).2

/-- The exact set of original bonds with both endpoints selected. -/
def section15InternalBonds (M : RawIncidence) (A : Finset M.Atom) : Finset M.Edge :=
  Finset.univ.filter fun e => ∃ a ∈ A, ∃ b ∈ A, M.ParentVia e a b

/-- The original top boundary, with the same internal bonds removed. -/
def section15TopBoundary (M : RawIncidence) (A : Finset M.Atom) : Finset M.Edge :=
  M.section15SideEdges A .top \ M.section15InternalBonds A

@[simp] theorem mem_section15TopBoundary (A : Finset M.Atom) (e : M.Edge) :
    e ∈ M.section15TopBoundary A ↔
      (∃ a ∈ A, M.EdgeAtAtomOnSide a .top e) ∧
        ¬ ∃ a ∈ A, ∃ b ∈ A, M.ParentVia e a b := by
  simp only [section15TopBoundary, Finset.mem_sdiff, mem_section15SideEdges,
    section15InternalBonds, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The existing bottom-boundary carrier subtracts those exact same bonds. -/
theorem section15BottomBoundary_eq_sdiff (A : Finset M.Atom) :
    M.section15BottomBoundary A = M.section15SideEdges A .bottom \ M.section15InternalBonds A := by
  ext e
  simp only [mem_section15BottomBoundary, Finset.mem_sdiff, mem_section15SideEdges,
    section15InternalBonds, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Internal bonds contribute one edge on each side, even for nonconvex sets. -/
theorem section15InternalBonds_subset_sideEdges (A : Finset M.Atom) (side : Side) :
    M.section15InternalBonds A ⊆ M.section15SideEdges A side := by
  intro e he
  obtain ⟨a, ha, b, hb, via⟩ := (Finset.mem_filter.mp he).2
  apply (M.mem_section15SideEdges A side e).mpr
  cases side with
  | bottom => exact ⟨a, ha, via.2.1⟩
  | top => exact ⟨b, hb, via.2.2⟩

/-- Actual finite two-top/two-bottom port balance. No dynamics is used. -/
theorem section15TopBoundary_card_eq_bottomBoundary (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (A : Finset M.Atom) :
    (M.section15TopBoundary A).card = (M.section15BottomBoundary A).card := by
  rw [section15TopBoundary, M.section15BottomBoundary_eq_sdiff,
    Finset.card_sdiff_of_subset (M.section15InternalBonds_subset_sideEdges A .top),
    Finset.card_sdiff_of_subset (M.section15InternalBonds_subset_sideEdges A .bottom),
    M.section15SideEdges_card path A .top top,
    M.section15SideEdges_card path A .bottom bottom]

end
end Boltzmann.Molecule.RawIncidence
