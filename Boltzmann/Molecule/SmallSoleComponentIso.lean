module

public import Boltzmann.Molecule.ActualEmptyCutCollapse
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.Molecule.ComponentRestrictionBranchPresentation
public import Boltzmann.Molecule.Definition73IncidenceIsoRegularState
public import Boltzmann.Molecule.DisjointUnionComponents
public import Boltzmann.Molecule.EdgeEquivOfPortKernel

/-!
# The actual sole complete component of a small no-empty molecule

Zero atoms and absence of empty-end edges give no complete components.
At most one atom and the same no-empty condition give at most one complete
component. When a component is supplied, its canonical restriction retains
every actual carrier and has the literal inverse restriction decoders.

This is incidence and coordinate geometry only. No independent retained-law
identity, chronological execution identity, or empty-edge mass is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SmallSoleComponentIso

open Classical ComponentRestrictionConstruction ActualEmptyCutCollapse

noncomputable section

/-- A zero-atom no-empty molecule has genuinely no complete components,
because there are no edges on which to form the component quotient. -/
theorem isEmpty_components_of_zero_atoms_noEmpty
    (data : MoleculeData) (wf : data.WellFormed)
    (zero : data.incidence.atomCount = 0)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) :
    IsEmpty data.incidence.MoleculeComponent := by
  letI := isEmpty_edges_of_zero_atoms_noEmpty data wf zero noEmpty
  refine ⟨fun component => ?_⟩
  obtain ⟨edge, _⟩ := Quotient.exists_rep component
  exact isEmptyElim edge

/-- Every genuine edge has a port, hence an atom owner. Smallness identifies
these actual owners and therefore the complete edge components. -/
theorem subsingleton_components_of_small_noEmpty
    (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) :
    Subsingleton data.incidence.MoleculeComponent := by
  letI : Subsingleton data.incidence.Atom :=
    Fintype.card_le_one_iff_subsingleton.mp (by simpa only [Identity.card] using small)
  refine ⟨fun left right => ?_⟩
  obtain ⟨edge, hleft⟩ := Quotient.exists_rep left
  obtain ⟨other, hright⟩ := Quotient.exists_rep right
  change data.incidence.moleculeComponentOfEdge edge = left at hleft
  change data.incidence.moleculeComponentOfEdge other = right at hright
  obtain ⟨port, attached⟩ :=
    (data.incidence.edge_ne_emptyEnd_iff_exists_port wf.linePathWellFormed edge).mp
      (noEmpty edge)
  obtain ⟨otherPort, otherAttached⟩ :=
    (data.incidence.edge_ne_emptyEnd_iff_exists_port wf.linePathWellFormed other).mp
      (noEmpty other)
  have firstOwner := data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    wf.atomsHaveTwoBottomPorts (data.incidence.portAtom port)
    (data.incidence.portSide port) edge
    ((data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, attached⟩)
  have secondOwner := data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    wf.atomsHaveTwoBottomPorts (data.incidence.portAtom otherPort)
    (data.incidence.portSide otherPort) other
    ((data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨otherPort, rfl, rfl, otherAttached⟩)
  calc
    left = data.incidence.moleculeComponentOfEdge edge := hleft.symm
    _ = data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts
        (data.incidence.portAtom port) := firstOwner
    _ = data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts
        (data.incidence.portAtom otherPort) :=
      congrArg (data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts)
        (Subsingleton.elim _ _)
    _ = data.incidence.moleculeComponentOfEdge other := secondOwner.symm
    _ = right := hright

/-- A supplied component is all the complete components; this retains every
edge, not merely every atom. No component is silently discarded. -/
theorem singleton_components_eq_univ
    (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (component : data.incidence.MoleculeComponent) :
    ({component} : Finset data.incidence.MoleculeComponent) = Finset.univ := by
  letI := subsingleton_components_of_small_noEmpty data wf small noEmpty
  apply Finset.eq_univ_of_forall
  intro other
  exact Finset.mem_singleton.mpr (Subsingleton.elim _ _)

private def totalRestrictionIso {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (total : components = Finset.univ) : RawIncidenceIso target.incidence source.incidence := by
  have atoms : ∀ atom, atom ∈ source.atomsInMoleculeComponents components := by
    intro atom
    rw [total, source.mem_atomsInMoleculeComponents_iff]
    let pair := source.incidence.bottomPortPair r.sourceWellFormed.atomsHaveTwoBottomPorts atom
    exact ⟨source.incidence.portEdge pair.first, .bottom, Finset.mem_univ _,
      RawIncidence.edgeAtAtomOnBottom_portEdge pair.first_mem⟩
  have edges : ∀ edge, edge ∈ source.edgesInMoleculeComponents components := by
    intro edge
    simp [total, MoleculeData.EdgeInMoleculeComponents]
  have ports : ∀ port, port ∈ source.portsInMoleculeComponents components := by
    intro port
    simp [total, MoleculeData.PortInMoleculeComponents, MoleculeData.EdgeInMoleculeComponents]
  have lines : ∀ line, line ∈ source.linesInMoleculeComponents
      r.sourceWellFormed.lineEndWellFormed components := by
    intro line
    simp [total, MoleculeData.LineInMoleculeComponents]
  have links : ∀ link, link ∈ source.initialLinksInternalToMoleculeComponents components := by
    intro link
    simp [total, MoleculeData.InitialLinkInternalToMoleculeComponents,
      MoleculeData.EdgeInMoleculeComponents]
  refine
    { atomEquiv := r.atomEquiv.symm.trans (Equiv.subtypeUnivEquiv atoms)
      edgeEquiv := r.edgeEquiv.symm.trans (Equiv.subtypeUnivEquiv edges)
      portEquiv := r.portEquiv.symm.trans (Equiv.subtypeUnivEquiv ports)
      lineEquiv := r.lineEquiv.symm.trans (Equiv.subtypeUnivEquiv lines)
      linkEquiv := r.linkEquiv.symm.trans (Equiv.subtypeUnivEquiv links)
      atomKind_map := ?_
      edgeForm_map := ?_
      portEdge_map := ?_
      portAtom_map := ?_
      portSide_map := ?_
      lineOfEdge_map := ?_ }
  · intro atom
    exact (r.atomKind_map (r.atomEquiv.symm atom)).symm.trans
      (congrArg target.incidence.atomKind (r.atomEquiv.apply_symm_apply atom))
  · intro edge
    exact (r.edgeForm_map (r.edgeEquiv.symm edge)).symm.trans
      (congrArg target.incidence.edgeForm (r.edgeEquiv.apply_symm_apply edge))
  · intro port
    change source.incidence.portEdge (r.portEquiv.symm port).val =
      (r.edgeEquiv.symm (target.incidence.portEdge port)).val
    have same : (r.portEquiv.symm port).edge =
        r.edgeEquiv.symm (target.incidence.portEdge port) := by
      apply r.edgeEquiv.injective
      rw [← r.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val same
  · intro port
    change source.incidence.portAtom (r.portEquiv.symm port).val =
      (r.atomEquiv.symm (target.incidence.portAtom port)).val
    have same : (r.portEquiv.symm port).atom =
        r.atomEquiv.symm (target.incidence.portAtom port) := by
      apply r.atomEquiv.injective
      rw [← r.portAtom_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val same
  · intro port
    exact (r.portSide_map (r.portEquiv.symm port)).symm.trans
      (congrArg target.incidence.portSide (r.portEquiv.apply_symm_apply port))
  · intro edge
    change source.incidence.lineOfEdge (r.edgeEquiv.symm edge).val =
      (r.lineEquiv.symm (target.incidence.lineOfEdge edge)).val
    have same : (r.edgeEquiv.symm edge).line r.sourceWellFormed =
        r.lineEquiv.symm (target.incidence.lineOfEdge edge) := by
      apply r.lineEquiv.injective
      rw [← r.lineOfEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val same

/-- Source-to-actual-component incidence equivalence through the canonical
restriction realization, with every actual atom/edge/port/line/link retained. -/
def soleComponentIso
    (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (component : data.incidence.MoleculeComponent) :
    RawIncidenceIso data.incidence
      (componentRestrictionData data wf {component}).incidence :=
  (totalRestrictionIso (canonicalComponentRestrictionRealization wf {component})
    (singleton_components_eq_univ data wf small noEmpty component)).symm

variable (data : MoleculeData) (wf : data.WellFormed)
  (small : data.incidence.atomCount ≤ 1)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  (component : data.incidence.MoleculeComponent)

/-- The inverse atom coordinate is exactly the canonical retained-atom decoder. -/
theorem soleComponentIso_atom
    (atom : (componentRestrictionData data wf {component}).incidence.Atom) :
    (soleComponentIso data wf small noEmpty component).atomEquiv.symm atom =
      ((canonicalComponentRestrictionRealization wf {component}).atomEquiv.symm atom).val :=
  rfl

/-- The inverse edge coordinate is exactly the canonical retained-edge decoder. -/
theorem soleComponentIso_edge
    (edge : (componentRestrictionData data wf {component}).incidence.Edge) :
    (soleComponentIso data wf small noEmpty component).edgeEquiv.symm edge =
      ((canonicalComponentRestrictionRealization wf {component}).edgeEquiv.symm edge).val :=
  rfl

/-- The inverse port coordinate keeps the actual ordered-port labels available. -/
theorem soleComponentIso_port
    (port : (componentRestrictionData data wf {component}).incidence.Port) :
    (soleComponentIso data wf small noEmpty component).portEquiv.symm port =
      ((canonicalComponentRestrictionRealization wf {component}).portEquiv.symm port).val :=
  rfl

/-- Line spectators use their actual canonical inverse names. -/
theorem soleComponentIso_line
    (line : (componentRestrictionData data wf {component}).incidence.Line) :
    (soleComponentIso data wf small noEmpty component).lineEquiv.symm line =
      ((canonicalComponentRestrictionRealization wf {component}).lineEquiv.symm line).val :=
  rfl

/-- Initial-link spectators use their actual canonical inverse names. -/
theorem soleComponentIso_link
    (link : (componentRestrictionData data wf {component}).incidence.Link) :
    (soleComponentIso data wf small noEmpty component).linkEquiv.symm link =
      ((canonicalComponentRestrictionRealization wf {component}).linkEquiv.symm link).val :=
  rfl

/-- STAR and fixed membership are unchanged at each mapped actual edge. -/
theorem soleComponentIso_edge_roles (edge : data.incidence.Edge) :
    ((soleComponentIso data wf small noEmpty component).edgeEquiv edge ∈
        (componentRestrictionData data wf {component}).incidence.starEdges ↔
      edge ∈ data.incidence.starEdges) ∧
    ((soleComponentIso data wf small noEmpty component).edgeEquiv edge ∈
        (componentRestrictionData data wf {component}).incidence.fixedEndEdges ↔
      edge ∈ data.incidence.fixedEndEdges) := by
  simp [RawIncidence.mem_starEdges, RawIncidence.mem_fixedEndEdges,
    (soleComponentIso data wf small noEmpty component).edgeForm_map]

/-- The actual top-end property is preserved, in addition to fixed status. -/
theorem soleComponentIso_isTopEnd (edge : data.incidence.Edge) :
    (componentRestrictionData data wf {component}).incidence.IsTopEnd
        ((soleComponentIso data wf small noEmpty component).edgeEquiv edge) ↔
      data.incidence.IsTopEnd edge :=
  (soleComponentIso data wf small noEmpty component).isTopEnd_iff edge

/-- The induced all-edge/real-clock equivalence is the literal canonical
restriction reader. This is a pointwise coordinate identity, not a source law. -/
theorem soleComponentIso_rawState {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (soleComponentIso data wf small noEmpty component).definition73RealStateMeasurableEquiv d
        state =
      (canonicalComponentRestrictionRealization wf {component}).pullbackAllEdgeRealAssociatedState
        state := by
  apply Prod.ext
  · funext edge
    have read := (soleComponentIso data wf small noEmpty component).definition73RealStateMeasurableEquiv_phase state
        ((soleComponentIso data wf small noEmpty component).edgeEquiv.symm edge)
    rw [Equiv.apply_symm_apply] at read
    exact read
  · funext atom
    have read := (soleComponentIso data wf small noEmpty component).definition73RealStateMeasurableEquiv_time state
        ((soleComponentIso data wf small noEmpty component).atomEquiv.symm atom)
    rw [Equiv.apply_symm_apply] at read
    exact read

end

end Boltzmann.Molecule.SmallSoleComponentIso
