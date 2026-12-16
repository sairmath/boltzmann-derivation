module

public import Boltzmann.Molecule.Section14DescendantPrefixGeometry
public import Boltzmann.Molecule.ComponentRestrictionPrecedes
public import Boltzmann.Molecule.ComponentRestrictionComponentLineReader
public import Boltzmann.Molecule.AtomBearingComponentNoEmpty

/-!
# Proposition 14.4: the actual standalone descendant submolecule

Use the existing original-bounds prefix and canonical component restriction
to construct the nonempty child submolecule. Every original descendant is
retained, while every synthetic empty spectator line is excluded. Its line
carrier is exactly the original lines meeting the descendant set. No target
well-formedness, connectedness, carrier equivalence or factorization is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantSubmolecule
open Classical
noncomputable section
attribute [local instance 2000] Fintype.ofFinite

variable (source : MoleculeData) (hWF : source.WellFormed) (child : source.incidence.Atom)

private theorem closed {ancestor descendant : source.incidence.Atom}
    (member : ancestor ∈ source.incidence.descendantsOf child)
    (below : source.incidence.IsDescendant descendant ancestor) :
    descendant ∈ source.incidence.descendantsOf child :=
  (source.incidence.mem_descendantsOf child descendant).mpr
    (RawIncidence.IsDescendant.trans source.incidence below
      ((source.incidence.mem_descendantsOf child ancestor).mp member))

private abbrev prefixData : MoleculeData :=
  source.allLineAtomPrefixOriginalBoundsMolecule hWF
    (source.incidence.descendantsOf child) (closed source child)

private theorem prefixWF : (prefixData source hWF child).WellFormed :=
  source.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF
    (source.incidence.descendantsOf child) (closed source child)

private def prefixRoot : (prefixData source hWF child).incidence.Atom :=
  source.allLineAtomPrefixAtomEquivIdentity (source.incidence.descendantsOf child)
    ⟨child, source.incidence.self_mem_descendantsOf child⟩

private def component : (prefixData source hWF child).incidence.MoleculeComponent :=
  let P := prefixData source hWF child
  P.incidence.moleculeComponentOfEdge
    (P.incidence.portEdge (P.incidence.bottomPortPair
      (prefixWF source hWF child).atomsHaveTwoBottomPorts (prefixRoot source hWF child)).first)

/-- The actual completed descendant branch, using only existing constructors. -/
def molecule : MoleculeData :=
  componentRestrictionData (prefixData source hWF child) (prefixWF source hWF child)
    {component source hWF child}

/-- All original molecule well-formedness clauses are proved for the branch. -/
theorem wellFormed : (molecule source hWF child).WellFormed :=
  ComponentRestrictionConstruction.canonicalRestrictionWellFormed
    (prefixWF source hWF child) {component source hWF child}

private def realization : ComponentRestrictionRealization (prefixData source hWF child)
    (molecule source hWF child) {component source hWF child} :=
  ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
    (prefixWF source hWF child) {component source hWF child}

private theorem rootMember : prefixRoot source hWF child ∈
    (prefixData source hWF child).atomsInMoleculeComponents {component source hWF child} := by
  let P := prefixData source hWF child
  let pair := P.incidence.bottomPortPair (prefixWF source hWF child).atomsHaveTwoBottomPorts
    (prefixRoot source hWF child)
  apply (P.mem_atomsInMoleculeComponents_iff _ _).mpr
  exact ⟨P.incidence.portEdge pair.first, .bottom, Finset.mem_singleton_self _,
    RawIncidence.edgeAtAtomOnBottom_portEdge pair.first_mem⟩

private theorem everyAtom (atom : (prefixData source hWF child).incidence.Atom) :
    atom ∈ (prefixData source hWF child).atomsInMoleculeComponents {component source hWF child} := by
  have all := source.section14_descendant_prefix_allDescendants hWF child
  change (prefixData source hWF child).incidence.descendantsOf (prefixRoot source hWF child) = Finset.univ at all
  have below := ((prefixData source hWF child).incidence.mem_descendantsOf _ atom).mp
    (show atom ∈ (prefixData source hWF child).incidence.descendantsOf (prefixRoot source hWF child) by
      rw [all]; exact Finset.mem_univ _)
  rcases ((prefixData source hWF child).incidence.isDescendant_iff_eq_or_precedes _ _).mp below with equal | before
  · simpa only [equal] using rootMember source hWF child
  · exact ((realization source hWF child).atom_mem_iff_of_precedes before).mpr
      (rootMember source hWF child)

private def allAtomsEquiv : (prefixData source hWF child).incidence.Atom ≃
    ComponentRestrictionAtom (prefixData source hWF child) {component source hWF child} where
  toFun atom := ⟨atom, everyAtom source hWF child atom⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact original descendant atoms, each once, with no supplied embedding. -/
def atomEquiv : RetainedSubmoleculeAtom source (source.incidence.descendantsOf child) ≃
    (molecule source hWF child).incidence.Atom :=
  (source.allLineAtomPrefixAtomEquivIdentity (source.incidence.descendantsOf child)).trans
    ((allAtomsEquiv source hWF child).trans (realization source hWF child).atomEquiv)

/-- The branch has precisely the original descendant count. -/
theorem atomCount : (molecule source hWF child).incidence.atomCount =
    (source.incidence.descendantsOf child).card := by
  have count := Fintype.card_congr (atomEquiv source hWF child)
  simpa only [Identity.card, Fintype.card_coe] using count.symm

/-- The original child supplies the branch's actual root atom. -/
def root : (molecule source hWF child).incidence.Atom :=
  atomEquiv source hWF child ⟨child, source.incidence.self_mem_descendantsOf child⟩

/-- Every branch atom is an actual descendant of its original child root. -/
theorem allDescendants : (molecule source hWF child).incidence.descendantsOf
    (root source hWF child) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro atom
  obtain ⟨original, rfl⟩ := (atomEquiv source hWF child).surjective atom
  apply ((molecule source hWF child).incidence.mem_descendantsOf _ _).mpr
  have path := (source.section14_prefix_descendant_iff hWF
    (source.incidence.descendantsOf child) (closed source child)
    original ⟨child, source.incidence.self_mem_descendantsOf child⟩).mpr
      ((source.incidence.mem_descendantsOf child original.1).mp original.2)
  rcases ((prefixData source hWF child).incidence.isDescendant_iff_eq_or_precedes _ _).mp path with equal | before
  · exact (congrArg (fun atom => (realization source hWF child).atomEquiv
        (allAtomsEquiv source hWF child atom)) equal) ▸
      (molecule source hWF child).incidence.isDescendant_refl (root source hWF child)
  · apply ((molecule source hWF child).incidence.isDescendant_iff_eq_or_precedes _ _).mpr
    exact Or.inr (((realization source hWF child).precedes_iff _ _).mpr before)

private theorem rootInComponent : prefixRoot source hWF child ∈
    (prefixData source hWF child).incidence.moleculeComponentAtoms (component source hWF child) := by
  obtain ⟨edge, side, owner, incidence⟩ :=
    ((prefixData source hWF child).mem_atomsInMoleculeComponents_iff _ _).mp (rootMember source hWF child)
  exact ((prefixData source hWF child).incidence.mem_moleculeComponentAtoms _ _).mpr
    ⟨edge, side, Finset.mem_singleton.mp owner, incidence⟩

private theorem selectedEdgeNotEmpty
    (edge : ComponentRestrictionEdge (prefixData source hWF child) {component source hWF child}) :
    (prefixData source hWF child).incidence.edgeForm edge.1 ≠ .emptyEnd := by
  apply AtomBearingComponentNoEmpty.edge_ne_empty_of_atom_mem_component
    (prefixData source hWF child).incidence (prefixWF source hWF child).linePathWellFormed.emptyEndArity
    (component source hWF child) (prefixRoot source hWF child) (rootInComponent source hWF child)
  exact Finset.mem_singleton.mp
    (((prefixData source hWF child).mem_edgesInMoleculeComponents_iff _ _).mp edge.2)

/-- No synthetic empty line survives in the actual child component. -/
theorem noEmpty (edge : (molecule source hWF child).incidence.Edge) :
    (molecule source hWF child).incidence.edgeForm edge ≠ .emptyEnd :=
  AtomBearingComponentNoEmpty.canonical_singleton_has_no_empty_edge
    (prefixData source hWF child) (prefixWF source hWF child) (component source hWF child)
    ⟨prefixRoot source hWF child, rootInComponent source hWF child⟩ edge

private theorem linesExact (line : source.incidence.Line) :
    line ∈ (prefixData source hWF child).linesInMoleculeComponents
      (prefixWF source hWF child).lineEndWellFormed {component source hWF child} ↔
      source.incidence.LineIntersectsAtomSet (source.incidence.descendantsOf child) line := by
  let P := prefixData source hWF child
  constructor
  · intro member
    by_contra omitted
    let bottom := (prefixWF source hWF child).lineEndWellFormed.bottomEndOf line
    have retained : bottom.1 ∈ P.edgesInMoleculeComponents {component source hWF child} := by
      exact (P.mem_edgesInMoleculeComponents_iff _ _).mpr
        ((P.mem_linesInMoleculeComponents_iff _ _ _).mp member)
    have named := (source.allLineAtomPrefixRawIncidence_nonintersectingLine_fiber
      (source.incidence.descendantsOf child) line omitted bottom.1).mp
        ((prefixWF source hWF child).lineEndWellFormed.lineOfEdge_bottomEndOf line)
    have form : P.incidence.edgeForm bottom.1 = .emptyEnd := by
      rw [named]
      exact source.allLineAtomPrefixRawIncidence_edgeForm_naming _ (.inr ⟨line, omitted⟩)
    exact selectedEdgeNotEmpty source hWF child ⟨bottom.1, retained⟩ form
  · rintro ⟨atom, selected, port, atAtom, onLine⟩
    let retainedPort : RetainedSubmoleculePort source (source.incidence.descendantsOf child) :=
      ⟨port, atAtom ▸ selected⟩
    let targetPort := source.allLineAtomPrefixPortEquivIdentity
      (source.incidence.descendantsOf child) retainedPort
    have incidence : P.incidence.EdgeAtAtomOnSide (P.incidence.portAtom targetPort)
        (P.incidence.portSide targetPort) (P.incidence.portEdge targetPort) :=
      (P.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨targetPort, rfl, rfl, rfl⟩
    let edge : ComponentRestrictionEdge P {component source hWF child} :=
      ⟨_, (realization source hWF child).edge_mem_of_atom_mem
        (everyAtom source hWF child _) incidence⟩
    have owner : P.incidence.lineOfEdge edge.1 = line := by
      change (source.allLineAtomPrefixRawIncidence (source.incidence.descendantsOf child)).lineOfEdge
        ((source.allLineAtomPrefixRawIncidence (source.incidence.descendantsOf child)).portEdge
          (source.allLineAtomPrefixPortEquivIdentity (source.incidence.descendantsOf child) retainedPort)) = line
      rw [source.allLineAtomPrefixRawIncidence_portEdge_naming,
        source.allLineAtomPrefixRawIncidence_lineOfEdge_naming]
      exact onLine
    exact owner ▸ (edge.line (prefixWF source hWF child)).2

/-- The standalone branch's entire line carrier is exactly the original
lines meeting its descendants; original empty spectators are absent. -/
def lineEquiv : {line : source.incidence.Line //
      source.incidence.LineIntersectsAtomSet (source.incidence.descendantsOf child) line} ≃
    (molecule source hWF child).incidence.Line :=
  (Equiv.subtypeEquivRight (fun line => (linesExact source hWF child line).symm)).trans
    (realization source hWF child).lineEquiv

/-- All branch lines lie in one complete component, derived from the
actual singleton restriction rather than an assumed connectivity certificate. -/
theorem connected (first second : (molecule source hWF child).incidence.Line) :
    (molecule source hWF child).incidence.moleculeComponentOfLine
      (wellFormed source hWF child).lineEndWellFormed first =
    (molecule source hWF child).incidence.moleculeComponentOfLine
      (wellFormed source hWF child).lineEndWellFormed second := by
  apply (realization source hWF child).moleculeComponentEquivSelectedSource.injective
  apply Subtype.ext
  exact (Finset.mem_singleton.mp ((realization source hWF child).moleculeComponentEquivSelectedSource
      ((molecule source hWF child).incidence.moleculeComponentOfLine
        (wellFormed source hWF child).lineEndWellFormed first)).2).trans
    (Finset.mem_singleton.mp ((realization source hWF child).moleculeComponentEquivSelectedSource
      ((molecule source hWF child).incidence.moleculeComponentOfLine
        (wellFormed source hWF child).lineEndWellFormed second)).2).symm

/-- Each original retained atom keeps its literal C/O kind. -/
theorem atomKind (atom : RetainedSubmoleculeAtom source (source.incidence.descendantsOf child)) :
    (molecule source hWF child).incidence.atomKind (atomEquiv source hWF child atom) =
      source.incidence.atomKind atom.1 :=
  ((realization source hWF child).atomKind_map _).trans
    (source.allLineAtomPrefixRawIncidence_atomKind_naming _ atom)

/-- Original parenthood is preserved and reflected between the actual branch atoms. -/
theorem parent_iff (parent descendant : RetainedSubmoleculeAtom source (source.incidence.descendantsOf child)) :
    (molecule source hWF child).incidence.Parent
      (atomEquiv source hWF child parent) (atomEquiv source hWF child descendant) ↔
        source.incidence.Parent parent.1 descendant.1 :=
  ((realization source hWF child).parent_iff _ _).trans
    (source.section14_prefix_parent_iff hWF _ parent descendant)

private def retainedEdge (edge : RetainedSubmoleculeEdge source (source.incidence.descendantsOf child)) :
    ComponentRestrictionEdge (prefixData source hWF child) {component source hWF child} := by
  refine ⟨source.allLineAtomPrefixEdgeEquivIdentity (source.incidence.descendantsOf child) (.inl edge), ?_⟩
  obtain ⟨port, atEdge, selected⟩ := edge.2
  let atom : RetainedSubmoleculeAtom source (source.incidence.descendantsOf child) := ⟨_, selected⟩
  apply (realization source hWF child).edge_mem_of_atom_mem
    (everyAtom source hWF child (source.allLineAtomPrefixAtomEquivIdentity _ atom))
  exact (source.allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff _ atom
    (source.incidence.portSide port) edge).mpr
      ((source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, atEdge⟩)

private def prefixEdgeEquiv : RetainedSubmoleculeEdge source (source.incidence.descendantsOf child) ≃
    ComponentRestrictionEdge (prefixData source hWF child) {component source hWF child} := by
  apply Equiv.ofBijective (retainedEdge source hWF child)
  constructor
  · intro first second equal
    have named := congrArg Subtype.val equal
    exact Sum.inl.inj ((source.allLineAtomPrefixEdgeEquivIdentity _).injective named)
  · intro target
    obtain ⟨edge, named⟩ := (source.allLineAtomPrefixEdgeEquivIdentity
      (source.incidence.descendantsOf child)).surjective target.1
    cases edge with
    | inl edge => exact ⟨edge, Subtype.ext named⟩
    | inr omitted =>
        apply False.elim
        apply selectedEdgeNotEmpty source hWF child target
        change (source.allLineAtomPrefixRawIncidence (source.incidence.descendantsOf child)).edgeForm target.1 = .emptyEnd
        rw [← named]
        exact source.allLineAtomPrefixRawIncidence_edgeForm_naming _ (.inr omitted)

/-- Every branch edge is exactly one original edge incident to a descendant;
there are no additional synthetic edges. -/
def edgeEquiv : RetainedSubmoleculeEdge source (source.incidence.descendantsOf child) ≃
    (molecule source hWF child).incidence.Edge :=
  (prefixEdgeEquiv source hWF child).trans (realization source hWF child).edgeEquiv

private def retainedPort (port : RetainedSubmoleculePort source (source.incidence.descendantsOf child)) :
    ComponentRestrictionPort (prefixData source hWF child) {component source hWF child} := by
  refine ⟨source.allLineAtomPrefixPortEquivIdentity (source.incidence.descendantsOf child) port, ?_⟩
  apply ((prefixData source hWF child).mem_portsInMoleculeComponents_iff _ _).mpr
  change (prefixData source hWF child).EdgeInMoleculeComponents _
    ((source.allLineAtomPrefixRawIncidence (source.incidence.descendantsOf child)).portEdge
      (source.allLineAtomPrefixPortEquivIdentity (source.incidence.descendantsOf child) port))
  rw [source.allLineAtomPrefixRawIncidence_portEdge_naming]
  exact ((prefixData source hWF child).mem_edgesInMoleculeComponents_iff _ _).mp
    (retainedEdge source hWF child port.edge).2

private def prefixPortEquiv : RetainedSubmoleculePort source (source.incidence.descendantsOf child) ≃
    ComponentRestrictionPort (prefixData source hWF child) {component source hWF child} := by
  apply Equiv.ofBijective (retainedPort source hWF child)
  constructor
  · intro first second equal
    exact (source.allLineAtomPrefixPortEquivIdentity _).injective (congrArg Subtype.val equal)
  · intro target
    obtain ⟨port, named⟩ := (source.allLineAtomPrefixPortEquivIdentity
      (source.incidence.descendantsOf child)).surjective target.1
    exact ⟨port, Subtype.ext named⟩

/-- The branch ports are exactly all original ports at descendant atoms. -/
def portEquiv : RetainedSubmoleculePort source (source.incidence.descendantsOf child) ≃
    (molecule source hWF child).incidence.Port :=
  (prefixPortEquiv source hWF child).trans (realization source hWF child).portEquiv

/-- Exact primitive incidence readers for the actual standalone branch. -/
theorem port_readers (port : RetainedSubmoleculePort source (source.incidence.descendantsOf child)) :
    (molecule source hWF child).incidence.portAtom (portEquiv source hWF child port) =
        atomEquiv source hWF child port.atom ∧
      (molecule source hWF child).incidence.portEdge (portEquiv source hWF child port) =
        edgeEquiv source hWF child port.edge ∧
      (molecule source hWF child).incidence.portSide (portEquiv source hWF child port) =
        source.incidence.portSide port.1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ((realization source hWF child).portAtom_map (retainedPort source hWF child port)).trans ?_
    apply congrArg (realization source hWF child).atomEquiv
    apply Subtype.ext
    exact source.allLineAtomPrefixRawIncidence_portAtom_naming _ port
  · refine ((realization source hWF child).portEdge_map (retainedPort source hWF child port)).trans ?_
    apply congrArg (realization source hWF child).edgeEquiv
    apply Subtype.ext
    exact source.allLineAtomPrefixRawIncidence_portEdge_naming _ port
  · exact ((realization source hWF child).portSide_map (retainedPort source hWF child port)).trans
      (source.allLineAtomPrefixRawIncidence_portSide_naming _ port)

/-- Internal bonds remain bonds, crossing bonds become free ends, and
inherited ends keep their exact original status. -/
theorem edgeForm (edge : RetainedSubmoleculeEdge source (source.incidence.descendantsOf child)) :
    AtomSubmoleculeInducedEdgeForm source (source.incidence.descendantsOf child) edge.1
      ((molecule source hWF child).incidence.edgeForm (edgeEquiv source hWF child edge)) := by
  change AtomSubmoleculeInducedEdgeForm source _ edge.1
    ((molecule source hWF child).incidence.edgeForm
      ((realization source hWF child).edgeEquiv (retainedEdge source hWF child edge)))
  rw [(realization source hWF child).edgeForm_map]
  change AtomSubmoleculeInducedEdgeForm source _ edge.1
    ((source.allLineAtomPrefixRawIncidence (source.incidence.descendantsOf child)).edgeForm
      (source.allLineAtomPrefixEdgeEquivIdentity (source.incidence.descendantsOf child) (.inl edge)))
  rw [source.allLineAtomPrefixRawIncidence_edgeForm_naming]
  exact source.allLineAtomPrefixEdgeForm_retained _ edge

end
end Boltzmann.Molecule.Section14DescendantSubmolecule
