module

public import Boltzmann.Molecule.Cutting.Section15GrowthCutPhase
public import Boltzmann.Molecule.Section15ActivationEndpoints

/-!
# Actual prefix degrees for Proposition 15.1's growth cuts

Locked source: arXiv:2408.07818v3, printed page 186, case (1).
These degree statements concern the complement of the exact removed prefix
in a full working molecule. Bond uniqueness is supplied by the recorded
one-bond growth or by the proved saturation of the preceding closure; it is
not replaced by an assumed output type or terminal degree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- At most one original bond into the removed prefix creates at most one
new fixed port. The explicit structural NoTwo input is used only for the
standard one-neighbor degree-loss bound. -/
theorem section15GrowthCut_newlyFixed_le_one
    (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    {C : Finset M.Atom} {n : M.Atom} (outside : n ∉ C)
    (unique : ∀ e f, M.Section15BondTo orientation C n e →
      M.Section15BondTo orientation C n f → e = f) :
    (M.newlyFixedPortsAt Finset.univ (Finset.univ \ C) n).card ≤ 1 := by
  by_cases empty : M.newlyFixedPortsAt Finset.univ (Finset.univ \ C) n = ∅
  · simp only [empty, Finset.card_empty, Nat.zero_le]
  have live : n ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, outside⟩
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨a, aC, adjacent, _⟩ := M.toy_newlyFixed_cut_neighbor path allC live hp
  have neighborsUnique : ∀ b ∈ C, M.BondAdjacent b n → a = b := by
    intro b bC adj
    by_contra different
    have two := (M.section15TwoBondsTo_iff_two_distinct_adjacent orientation allC noTwo
      outside).mpr ⟨a, aC, b, bC, different, adjacent.symm, adj.symm⟩
    obtain ⟨e, f, different, eTo, fTo⟩ := two
    exact different (unique e f eTo fTo)
  have subset : M.newlyFixedPortsAt Finset.univ (Finset.univ \ C) n ⊆
      M.newlyFixedPortsAt Finset.univ (Finset.univ.erase a) n := by
    intro q hq
    obtain ⟨b, bC, adj, segment⟩ := M.toy_newlyFixed_cut_neighbor path allC live hq
    have equal := neighborsUnique b bC adj
    obtain ⟨atAtom, old, _⟩ := (M.mem_newlyFixedPortsAt _ _ _ _).mp hq
    exact (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨atAtom, old,
      M.portForm_of_broken_cAtom
        (fun intact => (Finset.mem_erase.mp (intact (equal ▸ segment))).1 rfl) (allC _)⟩
  have distinct : n ≠ a := fun equal => outside (equal.symm ▸ aC)
  exact (Finset.card_le_card subset).trans
    (M.card_newlyFixedPortsAt_erase_le_one path acyclic noTwo distinct)

/-- The uncut activation atom starts with degree at least three after the
previous saturated prefix is removed, under actual original fullness. -/
theorem section15GrowthCut_degree_ge_three
    (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {C : Finset M.Atom} {n : M.Atom}
    (outside : n ∉ C)
    (unique : ∀ e f, M.Section15BondTo orientation C n e →
      M.Section15BondTo orientation C n f → e = f) :
    3 ≤ M.degreeIn (Finset.univ \ C) n := by
  have initial : M.degreeIn Finset.univ n = 4 :=
    (M.degreeIn_univ_eq_degree path acyclic n).trans
      ((M.forall_degree_eq_four_iff_isFull path acyclic top bottom).mpr full n)
  have loss := M.section15GrowthCut_newlyFixed_le_one orientation path acyclic allC noTwo
    outside unique
  have balance := M.degreeIn_add_card_newlyFixedPortsAt path (M.isRegular_of_isCMolecule allC)
    (Finset.sdiff_subset (s := Finset.univ) (t := C))
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ n, outside⟩)
  omega

/-- A recorded insertion has exactly degree three before its own cut,
while only the recorded prefix (and not the activation partner) is removed. -/
theorem section15GrowthCut_degree_eq_three
    (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {C : Finset M.Atom} {n : M.Atom}
    (outside : n ∉ C) (bond : M.BondEdge)
    (attached : M.Section15BondTo orientation C n bond)
    (unique : ∀ e, M.Section15BondTo orientation C n e → e = bond) :
    M.degreeIn (Finset.univ \ C) n = 3 := by
  have lower := M.section15GrowthCut_degree_ge_three orientation path acyclic allC full top bottom
    noTwo outside (fun e f he hf => (unique e he).trans (unique f hf).symm)
  obtain ⟨a, aC, adjacent⟩ := M.section15BondTo_adjacent orientation attached
  have upper := M.section15GrowthCut_degree_le_three path acyclic allC top bottom
    (S := Finset.univ \ C) (fun member => (Finset.mem_sdiff.mp member).2 aC)
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ n, outside⟩) adjacent.symm
  omega

private theorem attaching_fixed_port
    (orientation : M.BondOrientationWellFormed) (allC : M.IsCMolecule)
    {C S : Finset M.Atom} (removed : Disjoint S C)
    {n : M.Atom} {e : M.BondEdge} (attached : M.Section15BondTo orientation C n e) :
    ∃ p ∈ M.fixedPortsIn S n, M.portEdge p = e.val := by
  have ends := M.section15_bond_endpoints_mem_segmentAtoms orientation e
  rcases attached with ⟨atParent, other⟩ | ⟨atChild, other⟩
  · refine ⟨orientation.portOnSide e .bottom, ?_, orientation.portEdge_portOnSide _ _⟩
    apply (M.mem_fixedPortsIn _ _ _).mpr
    refine ⟨atParent, M.portForm_of_broken_cAtom ?_ (allC _)⟩
    rw [orientation.portEdge_portOnSide]
    exact fun intact => Finset.disjoint_left.mp removed (intact ends.2) other
  · refine ⟨orientation.portOnSide e .top, ?_, orientation.portEdge_portOnSide _ _⟩
    apply (M.mem_fixedPortsIn _ _ _).mpr
    refine ⟨atChild, M.portForm_of_broken_cAtom ?_ (allC _)⟩
    rw [orientation.portEdge_portOnSide]
    exact fun intact => Finset.disjoint_left.mp removed (intact ends.1) other

/-- Two distinct actual activation bonds into removed atoms fix two
distinct ports. This argument retains parallel-edge identities and does not
assume the desired degree conclusion. -/
theorem section15GrowthCut_two_bonds_degree_le_two
    (orientation : M.BondOrientationWellFormed) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {C S : Finset M.Atom} (removed : Disjoint S C) {n : M.Atom}
    (two : M.Section15TwoBondsTo orientation C n) : M.degreeIn S n ≤ 2 := by
  obtain ⟨e, f, different, eTo, fTo⟩ := two
  obtain ⟨p, pFixed, pEdge⟩ := attaching_fixed_port orientation allC removed eTo
  obtain ⟨q, qFixed, qEdge⟩ := attaching_fixed_port orientation allC removed fTo
  have distinct : p ≠ q := by
    intro same
    exact different (Subtype.ext (pEdge.symm.trans ((congrArg M.portEdge same).trans qEdge)))
  have subset : ({p, q} : Finset M.Port) ⊆ M.fixedPortsIn S n := by
    exact Finset.insert_subset_iff.mpr ⟨pFixed, Finset.singleton_subset_iff.mpr qFixed⟩
  have lower := Finset.card_le_card subset
  rw [Finset.card_pair distinct] at lower
  have balance := M.degreeIn_add_card_fixedPortsIn top bottom S n
  omega

end
end Boltzmann.Molecule.RawIncidence
