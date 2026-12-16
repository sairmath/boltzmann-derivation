module

public import Boltzmann.Molecule.Cutting.CutEffect
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Exchanging the two end decorations of one isolated O simple pair

Locked paper: Remark 7.7, Definition 8.2 and Remark 8.7, printed pages
67--70. This is an explicit NEW raw incidence, not an incidence isomorphism:
only the fixed/free decorations of the specified pair change. The original
edge, atom, port, line and link carriers, port sides and line owners are
unchanged. In particular, the port carrying the old fixed end does not move.

The two-edge transposition instead identifies the OLD and NEW fixed/star
coordinate carriers. Other fixed ends and every empty end are retained.
Original nonempty-end arity proves that the changed ports belong to the
specified atom; no global regularity or absence of empty lines is required.
No molecule well-formedness, measure, phase equality or operator identity is
asserted here. Clock coordinates have the literally unchanged atom carrier.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IsolatedOSimplePairOrientation

open Classical

noncomputable section

/-- Exchange only two edge decorations, without reindexing any incidence
map. The geometric results below specialize this to an actual simple pair. -/
def exchange (M : RawIncidence) (fixedEdge freeEdge : M.Edge) : RawIncidence :=
  { M with edgeForm := fun edge => M.edgeForm (Equiv.swap fixedEdge freeEdge edge) }

/-- All original incidence readers, kinds and particle-line owners remain
literal. All finite carriers, hence clock coordinates, are definitionally the same. -/
theorem exchange_incidence (M : RawIncidence) (fixedEdge freeEdge : M.Edge) :
    (exchange M fixedEdge freeEdge).atomKind = M.atomKind ∧
      (exchange M fixedEdge freeEdge).portEdge = M.portEdge ∧
      (exchange M fixedEdge freeEdge).portAtom = M.portAtom ∧
      (exchange M fixedEdge freeEdge).portSide = M.portSide ∧
      (exchange M fixedEdge freeEdge).lineOfEdge = M.lineOfEdge :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The two designated forms are exchanged; every other literal edge keeps
its form, rather than merely its contribution to a degree count. -/
theorem exchange_edgeForms {M : RawIncidence} {atom : M.Atom}
    {fixedEdge freeEdge : M.Edge} (pair : M.SimplePairAt atom fixedEdge freeEdge) :
    (exchange M fixedEdge freeEdge).edgeForm fixedEdge = .nonemptyEnd .free ∧
      (exchange M fixedEdge freeEdge).edgeForm freeEdge = .nonemptyEnd .fixed ∧
      ∀ edge, edge ≠ fixedEdge → edge ≠ freeEdge →
        (exchange M fixedEdge freeEdge).edgeForm edge = M.edgeForm edge := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [exchange, Equiv.swap_apply_left] using pair.2.1
  · simpa only [exchange, Equiv.swap_apply_right] using pair.1
  · intro edge notFixed notFree
    exact congrArg M.edgeForm (Equiv.swap_apply_of_ne_of_ne notFixed notFree)

/-- The original O-atom has the opposite fixed/free simple-pair convention,
with the SAME serial ports, side labels and line. -/
theorem exchange_simplePair {M : RawIncidence} {atom : M.Atom}
    {fixedEdge freeEdge : M.Edge} (overlap : M.atomKind atom = .O)
    (pair : M.SimplePairAt atom fixedEdge freeEdge) :
    (exchange M fixedEdge freeEdge).atomKind atom = .O ∧
      (exchange M fixedEdge freeEdge).SimplePairAt atom freeEdge fixedEdge := by
  refine ⟨overlap, (exchange_edgeForms pair).2.1, (exchange_edgeForms pair).1, ?_⟩
  change M.SerialPairAt atom freeEdge fixedEdge
  exact RawIncidence.serialPairAt_symm pair.2.2

/-- Bonds, empty ends and both original end-side carriers are unchanged.
Thus no isolated empty component disappears when the simple pair is reoriented. -/
theorem exchange_end_geometry {M : RawIncidence} {atom : M.Atom}
    {fixedEdge freeEdge : M.Edge} (pair : M.SimplePairAt atom fixedEdge freeEdge)
    (edge : M.Edge) :
    ((exchange M fixedEdge freeEdge).edgeForm edge = .bond ↔
        M.edgeForm edge = .bond) ∧
      ((exchange M fixedEdge freeEdge).edgeForm edge = .emptyEnd ↔
        M.edgeForm edge = .emptyEnd) ∧
      ∀ side, (exchange M fixedEdge freeEdge).IsEndOnSide side edge ↔
        M.IsEndOnSide side edge := by
  by_cases atFixed : edge = fixedEdge
  · subst edge
    simp [exchange, pair.1, pair.2.1, RawIncidence.isEndOnSide_iff,
      RawIncidence.portsOfEdge]
  by_cases atFree : edge = freeEdge
  · subst edge
    simp [exchange, pair.1, pair.2.1, RawIncidence.isEndOnSide_iff,
      RawIncidence.portsOfEdge]
  simp [exchange, Equiv.swap_apply_of_ne_of_ne atFixed atFree,
    RawIncidence.isEndOnSide_iff, RawIncidence.portsOfEdge]

/-- The actual oriented parent relation, which enters the original clock
domain, is unchanged; no reversed-time or atom-order assertion is substituted. -/
theorem exchange_parent_iff {M : RawIncidence} {atom : M.Atom}
    {fixedEdge freeEdge : M.Edge} (pair : M.SimplePairAt atom fixedEdge freeEdge)
    (parent child : M.Atom) :
    (exchange M fixedEdge freeEdge).Parent parent child ↔ M.Parent parent child := by
  constructor <;> rintro ⟨edge, bond, bottom, top⟩
  · exact ⟨edge, (exchange_end_geometry pair edge).1.mp bond, bottom, top⟩
  · exact ⟨edge, (exchange_end_geometry pair edge).1.mpr bond, bottom, top⟩

/-- Every port whose end decoration changes belongs to this atom. This is
derived from the actual simple pair and original end arity, not an isolation
or no-other-atoms hypothesis supplied by the caller. -/
theorem changed_port_at_atom {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {atom : M.Atom} {fixedEdge freeEdge : M.Edge}
    (pair : M.SimplePairAt atom fixedEdge freeEdge) (port : M.Port)
    (changed : (exchange M fixedEdge freeEdge).edgeForm (M.portEdge port) ≠
      M.edgeForm (M.portEdge port)) : M.portAtom port = atom := by
  have changedEdge : M.portEdge port = fixedEdge ∨ M.portEdge port = freeEdge := by
    by_contra neither
    have notFixed : M.portEdge port ≠ fixedEdge := fun h => neither (Or.inl h)
    have notFree : M.portEdge port ≠ freeEdge := fun h => neither (Or.inr h)
    exact changed ((exchange_edgeForms pair).2.2 _ notFixed notFree)
  have incidentFixed : ∃ side, M.EdgeAtAtomOnSide atom side fixedEdge := by
    rcases pair.2.2 with serial | serial
    · exact ⟨.bottom, serial.1⟩
    · exact ⟨.top, serial.2.1⟩
  have incidentFree : ∃ side, M.EdgeAtAtomOnSide atom side freeEdge := by
    rcases pair.2.2 with serial | serial
    · exact ⟨.top, serial.2.1⟩
    · exact ⟨.bottom, serial.1⟩
  rcases changedEdge with atFixed | atFree
  · rcases incidentFixed with ⟨side, incident⟩
    exact (M.eq_of_edgeAtAtomOnSide_nonemptyEnd hpath pair.1 atFixed incident).1.symm
  · rcases incidentFree with ⟨side, incident⟩
    exact (M.eq_of_edgeAtAtomOnSide_nonemptyEnd hpath pair.2.1 atFree incident).1.symm

/-- Actual fixed-coordinate carrier reindexing, not an edge-form-preserving
incidence isomorphism. Its underlying edge map is precisely the transposition. -/
def fixedEdgeEquiv (M : RawIncidence) (fixedEdge freeEdge : M.Edge) :
    Definition73FixedEdge M ≃ Definition73FixedEdge (exchange M fixedEdge freeEdge) :=
  (Equiv.swap fixedEdge freeEdge).subtypeEquiv (by
    intro edge
    rw [M.mem_fixedEndEdges, (exchange M fixedEdge freeEdge).mem_fixedEndEdges]
    change M.edgeForm edge = .nonemptyEnd .fixed ↔
      M.edgeForm (Equiv.swap fixedEdge freeEdge (Equiv.swap fixedEdge freeEdge edge)) =
        .nonemptyEnd .fixed
    rw [Equiv.swap_apply_self])

/-- Actual integrated-star carrier reindexing; all other bonds, free ends
and empty ends remain present. -/
def starEdgeEquiv (M : RawIncidence) (fixedEdge freeEdge : M.Edge) :
    Definition73StarEdge M ≃ Definition73StarEdge (exchange M fixedEdge freeEdge) :=
  (Equiv.swap fixedEdge freeEdge).subtypeEquiv (by
    intro edge
    rw [M.mem_starEdges, (exchange M fixedEdge freeEdge).mem_starEdges]
    simp only [exchange, Equiv.swap_apply_self])

@[simp] theorem fixedEdgeEquiv_apply_val (M : RawIncidence)
    (fixedEdge freeEdge : M.Edge) (edge : Definition73FixedEdge M) :
    (fixedEdgeEquiv M fixedEdge freeEdge edge).1 =
      Equiv.swap fixedEdge freeEdge edge.1 := rfl

@[simp] theorem starEdgeEquiv_apply_val (M : RawIncidence)
    (fixedEdge freeEdge : M.Edge) (edge : Definition73StarEdge M) :
    (starEdgeEquiv M fixedEdge freeEdge edge).1 =
      Equiv.swap fixedEdge freeEdge edge.1 := rfl

/-- Both carrier bijections fix every unaffected coordinate. In particular,
every empty edge is fixed by the same transposition. -/
theorem carrier_readbacks_away {M : RawIncidence} {atom : M.Atom}
    {fixedEdge freeEdge : M.Edge} (pair : M.SimplePairAt atom fixedEdge freeEdge) :
    (∀ edge : Definition73FixedEdge M, edge.1 ≠ fixedEdge →
      (fixedEdgeEquiv M fixedEdge freeEdge edge).1 = edge.1) ∧
    (∀ edge : Definition73StarEdge M, edge.1 ≠ freeEdge →
      (starEdgeEquiv M fixedEdge freeEdge edge).1 = edge.1) ∧
    (∀ edge : M.Edge, M.edgeForm edge = .emptyEnd →
      Equiv.swap fixedEdge freeEdge edge = edge) := by
  refine ⟨?_, ?_, ?_⟩
  · intro edge notFixed
    apply Equiv.swap_apply_of_ne_of_ne notFixed
    intro equalFree
    have member := (M.mem_fixedEndEdges edge.1).mp edge.2
    rw [equalFree, pair.2.1] at member
    cases member
  · intro edge notFree
    apply Equiv.swap_apply_of_ne_of_ne _ notFree
    intro equalFixed
    have member := (M.mem_starEdges edge.1).mp edge.2
    rw [equalFixed, pair.1] at member
    rcases member with impossible | impossible | impossible <;> cases impossible
  · intro edge emptyForm
    apply Equiv.swap_apply_of_ne_of_ne
    · intro equalFixed
      rw [equalFixed, pair.1] at emptyForm
      cases emptyForm
    · intro equalFree
      rw [equalFree, pair.2.1] at emptyForm
      cases emptyForm

end

end Boltzmann.Molecule.IsolatedOSimplePairOrientation
