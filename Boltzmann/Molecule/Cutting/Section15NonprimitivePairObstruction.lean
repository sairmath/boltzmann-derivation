module

public import Boltzmann.Molecule.Cutting.Section15NonprimitivePorts

/-!
# Section 15: a live alternative chain obstructs the A subtype

Source: Lemma 12.6, page 135, and Proposition 15.1, page 185. If the
parent still has another live child and the child another live parent,
the pair cannot be thirty-three A. This is the actual fixed-port argument,
including the auxiliary singleton cut in Definition 8.11, not a new
assumption that nonprimitive pairs produce good molecules.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Existing C-fixed ends persist on every smaller surviving carrier. -/
theorem section15_fixed_port_persists (allC : M.IsCMolecule)
    {S T : Finset M.Atom} (subset : T ⊆ S) {p : M.Port}
    (fixed : M.portForm S p = .nonemptyEnd .fixed) :
    M.portForm T p = .nonemptyEnd .fixed := by
  by_cases intact : M.SegmentIntact T (M.portEdge p)
  · rw [M.portForm_of_intact (intact.mono subset)] at fixed
    exact (M.portForm_of_intact intact).trans fixed
  · exact M.portForm_of_broken_cAtom intact (allC _)

/-- A degree-three parent with no bottom fixed end cannot become a
two-piece after cutting one live child: its two fixed ends have opposite sides. -/
theorem section15_not_two_after_child
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {a b : M.Atom} (live : a ∈ S) (liveChild : b ∈ S)
    (parent : M.Parent a b) (degree : M.degreeIn S a = 3)
    (noBottom : ∀ p : M.Port, M.portAtom p = a → M.portSide p = .bottom →
      M.portForm S p ≠ .nonemptyEnd .fixed) :
    ¬ M.PieceIsTwoAt (S.erase b) {a} a := by
  have count := M.degreeIn_add_card_fixedPortsIn top bottom S a
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (M.fixedPortsIn S a).card by omega)
  obtain ⟨atAtom, fixed⟩ := (M.mem_fixedPortsIn S a p).mp hp
  have pTop : M.portSide p = .top := by
    cases side : M.portSide p with
    | top => rfl
    | bottom => exact False.elim (noBottom p atAtom side fixed)
  obtain ⟨q, atParent, qBottom, _, atChild⟩ :=
    M.toy_child_live_bottom_port path acyclic allC live liveChild parent
  have childOnEdge : b ∈ M.segmentAtoms (M.portEdge q) := by
    obtain ⟨r, atB, _, sameEdge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp atChild
    simpa only [atB, sameEdge] using M.portAtom_mem_segmentAtoms r
  have broken : ¬ M.SegmentIntact (S.erase b) (M.portEdge q) := by
    intro intact
    exact Finset.notMem_erase b S (intact childOnEdge)
  have newFixed : M.portForm (S.erase b) q = .nonemptyEnd .fixed :=
    M.portForm_of_broken_cAtom broken (allC _)
  have oldFixed := M.section15_fixed_port_persists allC (Finset.erase_subset b S) fixed
  have pMember : p ∈ M.fixedPiecePortsAt (S.erase b) {a} a := by
    rw [M.fixedPiecePortsAt_eq path (M.isRegular_of_isCMolecule allC) (Finset.mem_singleton_self a)]
    exact (M.mem_fixedPortsIn _ _ _).mpr ⟨atAtom, oldFixed⟩
  have qMember : q ∈ M.fixedPiecePortsAt (S.erase b) {a} a := by
    rw [M.fixedPiecePortsAt_eq path (M.isRegular_of_isCMolecule allC) (Finset.mem_singleton_self a)]
    exact (M.mem_fixedPortsIn _ _ _).mpr ⟨atParent, newFixed⟩
  intro two
  rcases two.2.1 (allC a) with sameTop | sameBottom
  · have impossible := qBottom.symm.trans (sameTop q qMember)
    exact Side.noConfusion impossible
  · have impossible := pTop.symm.trans (sameBottom p pMember)
    exact Side.noConfusion impossible

/-- Literal dual: cutting a live parent cannot make this child a two-piece. -/
theorem section15_not_two_after_parent
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {a b : M.Atom} (live : a ∈ S) (liveParent : b ∈ S)
    (parent : M.Parent b a) (degree : M.degreeIn S a = 3)
    (noTop : ∀ p : M.Port, M.portAtom p = a → M.portSide p = .top →
      M.portForm S p ≠ .nonemptyEnd .fixed) :
    ¬ M.PieceIsTwoAt (S.erase b) {a} a := by
  have reverse := M.toyReverse.section15_not_two_after_child
    (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic) allC
    (M.toyReverse_twoTopPorts bottom) (M.toyReverse_twoBottomPorts top)
    live liveParent ((M.toyReverse_parent a b).mpr parent)
    (by simpa only [M.toyReverse_degreeIn allC] using degree)
    (fun p hp side => by
      have originalSide : M.portSide p = .top := (Side.toyReverse_eq_bottom _).mp side
      simpa only [M.toyReverse_portForm allC] using noTop p hp originalSide)
  simpa only [M.toyReverse_pieceIsTwoAt allC] using reverse

/-- Both immediate ends of an alternative directed chain cannot remain
live when its shortcut pair is cut as thirty-three A. -/
theorem section15_thirtyThreeA_alternative_endpoint_removed
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {a b c e : M.Atom}
    (liveA : a ∈ S) (liveB : b ∈ S) (different : a ≠ b)
    (parent : M.Parent a b) (first : M.Parent a c) (last : M.Parent e b)
    (firstDifferent : c ≠ b) (lastDifferent : e ≠ a)
    (shape : M.PieceIsThirtyThreeA S {a,b}) : c ∉ S ∨ e ∉ S := by
  by_contra allLive
  push Not at allLive
  have noBottom := M.section15_two_children_noBottom path acyclic allC bottom
    liveA allLive.1 liveB firstDifferent first parent
  have noTop := M.section15_two_parents_noTop path acyclic allC top
    liveB allLive.2 liveA lastDifferent last parent
  have degrees : M.degreeIn S a = 3 ∧ M.degreeIn S b = 3 := by
    obtain ⟨m, n, _, carrier, _, hm, hn⟩ := shape.1
    have atDegree (q : M.Atom) (hq : q ∈ ({a,b} : Finset M.Atom)) : M.degreeIn S q = 3 := by
      have member : q = m ∨ q = n := by simpa only [carrier, Finset.mem_insert, Finset.mem_singleton] using hq
      rw [← M.pieceDegree_eq_degreeIn path (M.isRegular_of_isCMolecule allC) hq]
      rcases member with rfl | rfl <;> assumption
    exact ⟨atDegree a (by simp), atDegree b (by simp)⟩
  obtain ⟨m, n, mn, carrier, two⟩ := shape.2
  have mPair : m = a ∨ m = b := by
    have : m ∈ ({a,b} : Finset M.Atom) := carrier.symm ▸ Finset.mem_insert_self m {n}
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have nPair : n = a ∨ n = b := by
    have : n ∈ ({a,b} : Finset M.Atom) := carrier.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self n)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  rcases mPair with rfl | rfl <;> rcases nPair with rfl | rfl
  · exact mn rfl
  · exact M.section15_not_two_after_parent path acyclic allC top bottom liveB liveA parent degrees.2 noTop two
  · exact M.section15_not_two_after_child path acyclic allC top bottom liveA liveB parent degrees.1 noBottom two
  · exact mn rfl

end
end Boltzmann.Molecule.RawIncidence
