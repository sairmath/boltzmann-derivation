module

public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalStatement
public import Boltzmann.Molecule.ComponentRestrictionLineGraph

/-!
# Section 15 tree, file 9: the carriers of `M°`

Locked source: arXiv:2408.07818v3, printed page 178 (removal of the isolated
empty top roots), with the layered molecules of Definitions 3.1 and 3.18
(printed pages 25 and 31) and the author initial-gain correction C1729.

An isolated top root meets no atom, so its complete molecule component
contains no other particle line (`eq_of_componentOfLine_eq_isolated`). Hence
the complete components of the lines outside `J(M)` retain exactly:
* every atom and every port (each port lies on a line through its atom);
* every edge whose owner line is outside `J(M)`;
* every particle line outside `J(M)`;
* every initial link (a linked line has initial support).

The maps `removalAtomFor`, ... name an original atom, ... in `M°`. Incidence,
parent bonds, layers, labels, initial links and gains are read back exactly,
and the counting part of target R1 (`removalCarriers`) is proved.

Nonclaims: no Definition 3.20 clause and no layer quantity is stated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeRemoval

open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open Boltzmann.Estimates.Section15QuantitativeCount

noncomputable section

variable {source : InitialGainMolecule}

/-! ## The component of an isolated top root -/

/-- A line in the complete component of an isolated top root is that root. -/
theorem eq_of_componentOfLine_eq_isolated {line other : source.molecule.data.incidence.Line}
    (isolated : IsIsolatedTopRootLine source line)
    (same : source.molecule.data.incidence.moleculeComponentOfLine
        source.molecule.wellFormed.lineEndWellFormed other =
      source.molecule.data.incidence.moleculeComponentOfLine
        source.molecule.wellFormed.lineEndWellFormed line) :
    other = line := by
  have wf := source.molecule.wellFormed
  have graph := (source.molecule.data.incidence.sameComponent_lineCollision_iff_moleculeComponentOfLine_eq
    wf.linePathWellFormed wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts other line).mpr same
  have key : ∀ first second, (source.molecule.data.incidence.lineCollisionGraph
      wf.atomsHaveTwoBottomPorts).SameComponent first second → (first = line ↔ second = line) := by
    intro first second connected
    induction connected with
    | rel first second adjacent =>
        obtain ⟨atom, endpoints⟩ := adjacent
        have pair : source.molecule.data.incidence.lineEndpoints wf.atomsHaveTwoBottomPorts atom =
            Sym2.mk first second := endpoints
        have firstOn : source.molecule.data.incidence.AtomOnLine atom first :=
          (source.molecule.data.incidence.mem_lineEndpoints_iff_atomOnLine wf.linePathWellFormed
            wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts atom first).mp
            (by rw [pair]; exact Sym2.mem_mk_left _ _)
        have secondOn : source.molecule.data.incidence.AtomOnLine atom second :=
          (source.molecule.data.incidence.mem_lineEndpoints_iff_atomOnLine wf.linePathWellFormed
            wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts atom second).mp
            (by rw [pair]; exact Sym2.mem_mk_right _ _)
        constructor
        · intro equal
          rw [equal] at firstOn
          exact absurd isolated (IsIsolatedTopRootLine.not_of_atomOnLine firstOn)
        · intro equal
          rw [equal] at secondOn
          exact absurd isolated (IsIsolatedTopRootLine.not_of_atomOnLine secondOn)
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ firstIH secondIH => exact firstIH.trans secondIH
  exact (key other line graph).mpr rfl

/-! ## The retained carriers -/

theorem lineIn_keptComponents_iff (line : source.molecule.data.incidence.Line) :
    source.molecule.data.LineInMoleculeComponents source.molecule.wellFormed.lineEndWellFormed
        (keptComponents source) line ↔ ¬ IsIsolatedTopRootLine source line := by
  unfold MoleculeData.LineInMoleculeComponents keptComponents
  constructor
  · intro member isolated
    obtain ⟨other, otherMember, same⟩ := Finset.mem_image.mp member
    have equal := eq_of_componentOfLine_eq_isolated isolated same
    rw [equal] at otherMember
    exact (Finset.mem_filter.mp otherMember).2 isolated
  · intro notIsolated
    exact Finset.mem_image.mpr
      ⟨line, Finset.mem_filter.mpr ⟨RawIncidence.mem_lineFinset _ _, notIsolated⟩, rfl⟩

theorem mem_keptLines_iff (line : source.molecule.data.incidence.Line) :
    line ∈ source.molecule.data.linesInMoleculeComponents
        source.molecule.wellFormed.lineEndWellFormed (keptComponents source) ↔
      ¬ IsIsolatedTopRootLine source line := by
  rw [MoleculeData.mem_linesInMoleculeComponents_iff]
  exact lineIn_keptComponents_iff line

theorem edgeIn_keptComponents_iff (edge : source.molecule.data.incidence.Edge) :
    source.molecule.data.EdgeInMoleculeComponents (keptComponents source) edge ↔
      ¬ IsIsolatedTopRootLine source (source.molecule.data.incidence.lineOfEdge edge) := by
  unfold MoleculeData.EdgeInMoleculeComponents
  rw [source.molecule.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
    source.molecule.wellFormed.linePathWellFormed (source.molecule.data.incidence.lineOfEdge edge)
    edge rfl]
  exact lineIn_keptComponents_iff _

theorem mem_keptEdges_iff (edge : source.molecule.data.incidence.Edge) :
    edge ∈ source.molecule.data.edgesInMoleculeComponents (keptComponents source) ↔
      ¬ IsIsolatedTopRootLine source (source.molecule.data.incidence.lineOfEdge edge) := by
  rw [MoleculeData.mem_edgesInMoleculeComponents_iff]
  exact edgeIn_keptComponents_iff edge

/-- The line of the edge of a port passes through the atom of the port. -/
theorem atomOnLine_portEdge (port : source.molecule.data.incidence.Port) :
    source.molecule.data.incidence.AtomOnLine (source.molecule.data.incidence.portAtom port)
      (source.molecule.data.incidence.lineOfEdge (source.molecule.data.incidence.portEdge port)) :=
  ⟨port, rfl, rfl⟩

/-- Every port is retained. -/
theorem mem_keptPorts (port : source.molecule.data.incidence.Port) :
    port ∈ source.molecule.data.portsInMoleculeComponents (keptComponents source) := by
  rw [MoleculeData.mem_portsInMoleculeComponents_iff]
  exact (edgeIn_keptComponents_iff _).mpr
    (IsIsolatedTopRootLine.not_of_atomOnLine (atomOnLine_portEdge port))

/-- Every atom is retained. -/
theorem mem_keptAtoms (atom : source.molecule.data.incidence.Atom) :
    atom ∈ source.molecule.data.atomsInMoleculeComponents (keptComponents source) := by
  rw [MoleculeData.mem_atomsInMoleculeComponents_iff]
  let pair := source.molecule.data.incidence.bottomPortPair
    source.molecule.wellFormed.atomsHaveTwoBottomPorts atom
  have atPort := (source.molecule.data.incidence.mem_bottomPortsAt atom pair.first).mp pair.first_mem
  refine ⟨source.molecule.data.incidence.portEdge pair.first, .bottom, ?_, ?_⟩
  · have := mem_keptPorts (source := source) pair.first
    exact (MoleculeData.mem_portsInMoleculeComponents_iff _ _ _).mp this
  · exact (source.molecule.data.incidence.edgeAtAtomOnSide_iff atom .bottom _).mpr
      ⟨pair.first, atPort.1, atPort.2, rfl⟩

/-- A line with an initial link is not an isolated top root. -/
theorem not_isolated_of_lineHasInitialLink {line : source.molecule.data.incidence.Line}
    (linked : source.molecule.data.LineHasInitialLink source.molecule.wellFormed line) :
    ¬ IsIsolatedTopRootLine source line :=
  IsIsolatedTopRootLine.not_of_support (Or.inl linked)

/-- Every initial link is retained. -/
theorem mem_keptLinks (link : source.molecule.data.incidence.Link) :
    link ∈ source.molecule.data.initialLinksInternalToMoleculeComponents (keptComponents source) := by
  rw [MoleculeData.mem_initialLinksInternalToMoleculeComponents_iff]
  intro endEdge incident
  apply (edgeIn_keptComponents_iff _).mpr
  apply not_isolated_of_lineHasInitialLink
  exact ⟨link, (source.molecule.data.links.lineIncident_iff_exists_end
    source.molecule.wellFormed.lineEndWellFormed link _).mpr ⟨endEdge, incident, rfl⟩⟩

/-! ## Naming original carriers in `M°` -/

variable (source)

/-- An original atom, named in `M°`. -/
def removalAtomFor (atom : source.molecule.data.incidence.Atom) :
    (removal source).molecule.data.incidence.Atom :=
  componentRestrictionAtomNaming source.molecule.data (keptComponents source)
    ⟨atom, mem_keptAtoms atom⟩

/-- An original port, named in `M°`. -/
def removalPortFor (port : source.molecule.data.incidence.Port) :
    (removal source).molecule.data.incidence.Port :=
  componentRestrictionPortNaming source.molecule.data (keptComponents source)
    ⟨port, mem_keptPorts port⟩

/-- An original initial link, named in `M°`. -/
def removalLinkFor (link : source.molecule.data.incidence.Link) :
    (removal source).molecule.data.incidence.Link :=
  componentRestrictionLinkNaming source.molecule.data (keptComponents source)
    ⟨link, mem_keptLinks link⟩

/-- An original line outside `J(M)`, named in `M°`. -/
def removalLineFor (line : source.molecule.data.incidence.Line)
    (notIsolated : ¬ IsIsolatedTopRootLine source line) :
    (removal source).molecule.data.incidence.Line :=
  componentRestrictionLineNaming source.molecule.data source.molecule.wellFormed
    (keptComponents source) ⟨line, (mem_keptLines_iff line).mpr notIsolated⟩

/-- An original edge of a line outside `J(M)`, named in `M°`. -/
def removalEdgeFor (edge : source.molecule.data.incidence.Edge)
    (notIsolated : ¬ IsIsolatedTopRootLine source (source.molecule.data.incidence.lineOfEdge edge)) :
    (removal source).molecule.data.incidence.Edge :=
  componentRestrictionEdgeNaming source.molecule.data (keptComponents source)
    ⟨edge, (mem_keptEdges_iff edge).mpr notIsolated⟩

@[simp] theorem removalAtomOf_removalAtomFor (atom : source.molecule.data.incidence.Atom) :
    removalAtomOf source (removalAtomFor source atom) = atom := by
  unfold removalAtomOf removalAtomFor
  rw [Equiv.symm_apply_apply]

@[simp] theorem removalPortOf_removalPortFor (port : source.molecule.data.incidence.Port) :
    removalPortOf source (removalPortFor source port) = port := by
  unfold removalPortOf removalPortFor
  rw [Equiv.symm_apply_apply]

@[simp] theorem removalLinkOf_removalLinkFor (link : source.molecule.data.incidence.Link) :
    removalLinkOf source (removalLinkFor source link) = link := by
  unfold removalLinkOf removalLinkFor
  rw [Equiv.symm_apply_apply]

@[simp] theorem removalLineOf_removalLineFor (line : source.molecule.data.incidence.Line)
    (notIsolated : ¬ IsIsolatedTopRootLine source line) :
    removalLineOf source (removalLineFor source line notIsolated) = line := by
  unfold removalLineOf removalLineFor
  rw [Equiv.symm_apply_apply]

@[simp] theorem removalEdgeOf_removalEdgeFor (edge : source.molecule.data.incidence.Edge)
    (notIsolated : ¬ IsIsolatedTopRootLine source (source.molecule.data.incidence.lineOfEdge edge)) :
    removalEdgeOf source (removalEdgeFor source edge notIsolated) = edge := by
  unfold removalEdgeOf removalEdgeFor
  rw [Equiv.symm_apply_apply]

theorem removalAtomOf_injective : Function.Injective (removalAtomOf source) := fun _ _ same =>
  (componentRestrictionAtomNaming source.molecule.data (keptComponents source)).symm.injective
    (Subtype.ext same)

theorem removalPortOf_injective : Function.Injective (removalPortOf source) := fun _ _ same =>
  (componentRestrictionPortNaming source.molecule.data (keptComponents source)).symm.injective
    (Subtype.ext same)

theorem removalLinkOf_injective : Function.Injective (removalLinkOf source) := fun _ _ same =>
  (componentRestrictionLinkNaming source.molecule.data (keptComponents source)).symm.injective
    (Subtype.ext same)

theorem removalLineOf_injective : Function.Injective (removalLineOf source) := fun _ _ same =>
  (componentRestrictionLineNaming source.molecule.data source.molecule.wellFormed
    (keptComponents source)).symm.injective (Subtype.ext same)

theorem removalEdgeOf_injective : Function.Injective (removalEdgeOf source) := fun _ _ same =>
  (componentRestrictionEdgeNaming source.molecule.data (keptComponents source)).symm.injective
    (Subtype.ext same)

@[simp] theorem removalAtomFor_removalAtomOf (atom : (removal source).molecule.data.incidence.Atom) :
    removalAtomFor source (removalAtomOf source atom) = atom :=
  removalAtomOf_injective source (removalAtomOf_removalAtomFor source _)

@[simp] theorem removalPortFor_removalPortOf (port : (removal source).molecule.data.incidence.Port) :
    removalPortFor source (removalPortOf source port) = port :=
  removalPortOf_injective source (removalPortOf_removalPortFor source _)

@[simp] theorem removalLinkFor_removalLinkOf (link : (removal source).molecule.data.incidence.Link) :
    removalLinkFor source (removalLinkOf source link) = link :=
  removalLinkOf_injective source (removalLinkOf_removalLinkFor source _)

theorem removalAtomOf_bijective : Function.Bijective (removalAtomOf source) :=
  ⟨removalAtomOf_injective source, fun atom => ⟨_, removalAtomOf_removalAtomFor source atom⟩⟩

theorem removalPortOf_bijective : Function.Bijective (removalPortOf source) :=
  ⟨removalPortOf_injective source, fun port => ⟨_, removalPortOf_removalPortFor source port⟩⟩

theorem removalLinkOf_bijective : Function.Bijective (removalLinkOf source) :=
  ⟨removalLinkOf_injective source, fun link => ⟨_, removalLinkOf_removalLinkFor source link⟩⟩

/-- The retained lines are exactly the lines outside `J(M)`. -/
theorem exists_removalLineOf_iff (line : source.molecule.data.incidence.Line) :
    (∃ kept, removalLineOf source kept = line) ↔ ¬ IsIsolatedTopRootLine source line := by
  constructor
  · rintro ⟨kept, rfl⟩
    exact (mem_keptLines_iff _).mp
      ((componentRestrictionLineNaming source.molecule.data source.molecule.wellFormed
        (keptComponents source)).symm kept).2
  · intro notIsolated
    exact ⟨_, removalLineOf_removalLineFor source line notIsolated⟩

theorem removalLineOf_not_isolated (line : (removal source).molecule.data.incidence.Line) :
    ¬ IsIsolatedTopRootLine source (removalLineOf source line) :=
  (exists_removalLineOf_iff source _).mp ⟨line, rfl⟩

theorem removalEdgeOf_not_isolated (edge : (removal source).molecule.data.incidence.Edge) :
    ¬ IsIsolatedTopRootLine source
      (source.molecule.data.incidence.lineOfEdge (removalEdgeOf source edge)) :=
  (mem_keptEdges_iff _).mp
    ((componentRestrictionEdgeNaming source.molecule.data (keptComponents source)).symm edge).2

/-- Every edge of a line outside `J(M)` is a retained edge. -/
theorem removalEdgeOf_surjective (edge : source.molecule.data.incidence.Edge)
    (notIsolated : ¬ IsIsolatedTopRootLine source (source.molecule.data.incidence.lineOfEdge edge)) :
    ∃ kept, removalEdgeOf source kept = edge :=
  ⟨_, removalEdgeOf_removalEdgeFor source edge notIsolated⟩

/-! ## Primitive fields read back -/

@[simp] theorem removal_atomKind (atom : (removal source).molecule.data.incidence.Atom) :
    (removal source).molecule.data.incidence.atomKind atom =
      source.molecule.data.incidence.atomKind (removalAtomOf source atom) := rfl

@[simp] theorem removal_edgeForm (edge : (removal source).molecule.data.incidence.Edge) :
    (removal source).molecule.data.incidence.edgeForm edge =
      source.molecule.data.incidence.edgeForm (removalEdgeOf source edge) := rfl

@[simp] theorem removal_portSide (port : (removal source).molecule.data.incidence.Port) :
    (removal source).molecule.data.incidence.portSide port =
      source.molecule.data.incidence.portSide (removalPortOf source port) := rfl

@[simp] theorem removalEdgeOf_portEdge (port : (removal source).molecule.data.incidence.Port) :
    removalEdgeOf source ((removal source).molecule.data.incidence.portEdge port) =
      source.molecule.data.incidence.portEdge (removalPortOf source port) := by
  change ((componentRestrictionEdgeNaming source.molecule.data (keptComponents source)).symm
    (componentRestrictionEdgeNaming source.molecule.data (keptComponents source)
      ((componentRestrictionPortNaming source.molecule.data (keptComponents source)).symm
        port).edge)).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem removalAtomOf_portAtom (port : (removal source).molecule.data.incidence.Port) :
    removalAtomOf source ((removal source).molecule.data.incidence.portAtom port) =
      source.molecule.data.incidence.portAtom (removalPortOf source port) := by
  change ((componentRestrictionAtomNaming source.molecule.data (keptComponents source)).symm
    (componentRestrictionAtomNaming source.molecule.data (keptComponents source)
      ((componentRestrictionPortNaming source.molecule.data (keptComponents source)).symm
        port).atom)).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem removalLineOf_lineOfEdge (edge : (removal source).molecule.data.incidence.Edge) :
    removalLineOf source ((removal source).molecule.data.incidence.lineOfEdge edge) =
      source.molecule.data.incidence.lineOfEdge (removalEdgeOf source edge) := by
  change ((componentRestrictionLineNaming source.molecule.data source.molecule.wellFormed
      (keptComponents source)).symm
    (componentRestrictionLineNaming source.molecule.data source.molecule.wellFormed
      (keptComponents source)
      (((componentRestrictionEdgeNaming source.molecule.data (keptComponents source)).symm
        edge).line source.molecule.wellFormed))).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem removal_atomLayer_val (atom : (removal source).molecule.data.incidence.Atom) :
    ((removal source).molecule.data.layers.atomLayer atom).1 =
      (source.molecule.data.layers.atomLayer (removalAtomOf source atom)).1 := rfl

@[simp] theorem removal_startLayer_val (line : (removal source).molecule.data.incidence.Line) :
    ((removal source).molecule.data.layers.startLayer line).1 =
      (source.molecule.data.layers.startLayer (removalLineOf source line)).1 := rfl

theorem removal_atomLayer (atom : (removal source).molecule.data.incidence.Atom) :
    (removal source).molecule.data.layers.atomLayer atom =
      source.molecule.data.layers.atomLayer (removalAtomOf source atom) := rfl

theorem removal_startLayer (line : (removal source).molecule.data.incidence.Line) :
    (removal source).molecule.data.layers.startLayer line =
      source.molecule.data.layers.startLayer (removalLineOf source line) := rfl

theorem removal_finishLayer (line : (removal source).molecule.data.incidence.Line) :
    (removal source).molecule.data.layers.finishLayer line =
      source.molecule.data.layers.finishLayer (removalLineOf source line) := rfl

theorem removal_bounds :
    (removal source).molecule.data.layers.bounds = source.molecule.data.layers.bounds := rfl

theorem removal_labels (line : (removal source).molecule.data.incidence.Line) :
    (removal source).molecule.labels line = source.molecule.labels (removalLineOf source line) :=
  rfl

/-! ## Incidence read back -/

theorem removal_atomOnLine_iff (atom : (removal source).molecule.data.incidence.Atom)
    (line : (removal source).molecule.data.incidence.Line) :
    (removal source).molecule.data.incidence.AtomOnLine atom line ↔
      source.molecule.data.incidence.AtomOnLine (removalAtomOf source atom)
        (removalLineOf source line) := by
  constructor
  · rintro ⟨port, atAtom, onLine⟩
    refine ⟨removalPortOf source port, ?_, ?_⟩
    · rw [← removalAtomOf_portAtom, atAtom]
    · rw [← removalEdgeOf_portEdge, ← removalLineOf_lineOfEdge, onLine]
  · rintro ⟨port, atAtom, onLine⟩
    refine ⟨removalPortFor source port, ?_, ?_⟩
    · apply removalAtomOf_injective source
      rw [removalAtomOf_portAtom, removalPortOf_removalPortFor, atAtom]
    · apply removalLineOf_injective source
      rw [removalLineOf_lineOfEdge, removalEdgeOf_portEdge, removalPortOf_removalPortFor, onLine]

theorem removal_edgeAtAtomOnSide_iff (atom : (removal source).molecule.data.incidence.Atom)
    (side : Side) (edge : (removal source).molecule.data.incidence.Edge) :
    (removal source).molecule.data.incidence.EdgeAtAtomOnSide atom side edge ↔
      source.molecule.data.incidence.EdgeAtAtomOnSide (removalAtomOf source atom) side
        (removalEdgeOf source edge) := by
  rw [RawIncidence.edgeAtAtomOnSide_iff, RawIncidence.edgeAtAtomOnSide_iff]
  constructor
  · rintro ⟨port, atAtom, atSide, atEdge⟩
    refine ⟨removalPortOf source port, ?_, atSide, ?_⟩
    · rw [← removalAtomOf_portAtom, atAtom]
    · rw [← removalEdgeOf_portEdge, atEdge]
  · rintro ⟨port, atAtom, atSide, atEdge⟩
    refine ⟨removalPortFor source port, ?_, ?_, ?_⟩
    · apply removalAtomOf_injective source
      rw [removalAtomOf_portAtom, removalPortOf_removalPortFor, atAtom]
    · rw [removal_portSide, removalPortOf_removalPortFor, atSide]
    · apply removalEdgeOf_injective source
      rw [removalEdgeOf_portEdge, removalPortOf_removalPortFor, atEdge]

/-- An original edge at an atom lies on a line outside `J(M)`. -/
theorem not_isolated_of_edgeAtAtomOnSide {atom : source.molecule.data.incidence.Atom} {side : Side}
    {edge : source.molecule.data.incidence.Edge}
    (incident : source.molecule.data.incidence.EdgeAtAtomOnSide atom side edge) :
    ¬ IsIsolatedTopRootLine source (source.molecule.data.incidence.lineOfEdge edge) := by
  obtain ⟨port, atAtom, _, atEdge⟩ :=
    (source.molecule.data.incidence.edgeAtAtomOnSide_iff _ _ _).mp incident
  exact IsIsolatedTopRootLine.not_of_atomOnLine (⟨port, atAtom, by rw [atEdge]⟩ :
    source.molecule.data.incidence.AtomOnLine atom (source.molecule.data.incidence.lineOfEdge edge))

theorem removal_parent_iff (parent child : (removal source).molecule.data.incidence.Atom) :
    (removal source).molecule.data.incidence.Parent parent child ↔
      source.molecule.data.incidence.Parent (removalAtomOf source parent)
        (removalAtomOf source child) := by
  constructor
  · rintro ⟨edge, form, atParent, atChild⟩
    exact ⟨removalEdgeOf source edge, form,
      (removal_edgeAtAtomOnSide_iff source parent .bottom edge).mp atParent,
      (removal_edgeAtAtomOnSide_iff source child .top edge).mp atChild⟩
  · rintro ⟨edge, form, atParent, atChild⟩
    have notIsolated := not_isolated_of_edgeAtAtomOnSide source atParent
    refine ⟨removalEdgeFor source edge notIsolated, ?_, ?_, ?_⟩
    · rw [removal_edgeForm, removalEdgeOf_removalEdgeFor]
      exact form
    · apply (removal_edgeAtAtomOnSide_iff source parent .bottom _).mpr
      rw [removalEdgeOf_removalEdgeFor]
      exact atParent
    · apply (removal_edgeAtAtomOnSide_iff source child .top _).mpr
      rw [removalEdgeOf_removalEdgeFor]
      exact atChild

theorem removal_bondAdjacent_iff (first second : (removal source).molecule.data.incidence.Atom) :
    (removal source).molecule.data.incidence.BondAdjacent first second ↔
      source.molecule.data.incidence.BondAdjacent (removalAtomOf source first)
        (removalAtomOf source second) := by
  unfold RawIncidence.BondAdjacent
  rw [removal_parent_iff source, removal_parent_iff source]

/-! ## Initial links and gains read back -/

/-- The initial-link line pairs of `M°` are the original ones. -/
theorem removal_linkLines (link : (removal source).molecule.data.incidence.Link) :
    Sym2.map (removalLineOf source)
        ((removal source).molecule.data.links.linkLines
          (removal source).molecule.wellFormed.lineEndWellFormed link) =
      source.molecule.data.links.linkLines source.molecule.wellFormed.lineEndWellFormed
        (removalLinkOf source link) := by
  let retained := (componentRestrictionLinkNaming source.molecule.data (keptComponents source)).symm
    link
  have ends : (removal source).molecule.data.links.linkEnds link =
      Sym2.map (bottomEndNaming source.molecule.wellFormed (keptComponents source))
        retained.linkEnds := rfl
  have original : source.molecule.data.links.linkEnds (removalLinkOf source link) = Sym2.map
      (fun endEdge : ComponentRestrictionBottomEnd source.molecule.data (keptComponents source) =>
        endEdge.1) retained.linkEnds :=
    (ComponentRestrictionLink.linkEnds_map_val retained).symm
  have read (endEdge : ComponentRestrictionBottomEnd source.molecule.data (keptComponents source)) :
      removalLineOf source ((removal source).molecule.data.incidence.lineOfEdge
        (bottomEndNaming source.molecule.wellFormed (keptComponents source) endEdge).1) =
        source.molecule.data.incidence.lineOfEdge endEdge.1.1 := by
    rw [removalLineOf_lineOfEdge, bottomEndNaming_edge]
    unfold removalEdgeOf
    rw [Equiv.symm_apply_apply]
  unfold InitialLinkData.linkLines
  rw [ends, original]
  generalize retained.linkEnds = pair
  refine Sym2.inductionOn pair ?_
  intro first second
  show Sym2.mk
      (removalLineOf source ((removal source).molecule.data.incidence.lineOfEdge
        (bottomEndNaming source.molecule.wellFormed (keptComponents source) first).1))
      (removalLineOf source ((removal source).molecule.data.incidence.lineOfEdge
        (bottomEndNaming source.molecule.wellFormed (keptComponents source) second).1)) =
    Sym2.mk (source.molecule.data.incidence.lineOfEdge first.1.1)
      (source.molecule.data.incidence.lineOfEdge second.1.1)
  rw [read first, read second]

theorem removal_lineHasInitialLink_iff (line : (removal source).molecule.data.incidence.Line) :
    (removal source).molecule.data.LineHasInitialLink (removal source).molecule.wellFormed line ↔
      source.molecule.data.LineHasInitialLink source.molecule.wellFormed
        (removalLineOf source line) := by
  constructor
  · rintro ⟨link, incident⟩
    refine ⟨removalLinkOf source link, ?_⟩
    change removalLineOf source line ∈ source.molecule.data.links.linkLines
      source.molecule.wellFormed.lineEndWellFormed (removalLinkOf source link)
    rw [← removal_linkLines source link]
    exact Sym2.mem_map.mpr ⟨line, incident, rfl⟩
  · rintro ⟨link, incident⟩
    refine ⟨removalLinkFor source link, ?_⟩
    change removalLineOf source line ∈ source.molecule.data.links.linkLines
      source.molecule.wellFormed.lineEndWellFormed link at incident
    rw [← removalLinkOf_removalLinkFor source link, ← removal_linkLines source] at incident
    obtain ⟨other, member, same⟩ := Sym2.mem_map.mp incident
    rw [removalLineOf_injective source same] at member
    exact member

theorem removal_lineHasGain_iff (line : (removal source).molecule.data.incidence.Line) :
    (removal source).gain.LineHasGain (removal source).molecule.wellFormed line ↔
      source.gain.LineHasGain source.molecule.wellFormed (removalLineOf source line) := by
  let realization := canonicalComponentRestrictionRealization source.molecule.wellFormed
    (keptComponents source)
  let retained := realization.lineEquiv.symm line
  have named : realization.lineEquiv retained = line := realization.lineEquiv.apply_symm_apply line
  have bottom := realization.bottomEndOf_map retained
  rw [named] at bottom
  unfold InitialGainSet.LineHasGain
  change realization.targetWellFormed.lineEndWellFormed.bottomEndOf line ∈
      (realization.restrictInitialGain source.gain).ends ↔ _
  rw [bottom, ComponentRestrictionRealization.mem_restrictInitialGain]
  rfl

theorem removal_lineHasInitialSupport_iff (line : (removal source).molecule.data.incidence.Line) :
    (removal source).gain.LineHasInitialSupport (removal source).molecule.wellFormed line ↔
      source.gain.LineHasInitialSupport source.molecule.wellFormed (removalLineOf source line) := by
  unfold InitialGainSet.LineHasInitialSupport
  rw [removal_lineHasInitialLink_iff source, removal_lineHasGain_iff source]

/-! ## Counts -/

/-- No gain is dropped. -/
theorem removal_gain_card :
    (removal source).gain.ends.card = source.gain.ends.card := by
  change ((canonicalComponentRestrictionRealization source.molecule.wellFormed
    (keptComponents source)).restrictInitialGain source.gain).ends.card = _
  rw [ComponentRestrictionRealization.restrictInitialGain_card_eq_filter]
  congr 1
  apply Finset.filter_true_of_mem
  intro bottom member
  apply (edgeIn_keptComponents_iff bottom.val).mpr
  apply IsIsolatedTopRootLine.not_of_support
  apply Or.inr
  unfold InitialGainSet.LineHasGain
  have owner : source.molecule.wellFormed.lineEndWellFormed.bottomEndOf
      (source.molecule.data.incidence.lineOfEdge bottom.val) = bottom := by
    apply source.molecule.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm.injective
    exact source.molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf _
  rw [owner]
  exact member

/-- `J(M)` is the set of isolated lines (each is a root). -/
theorem isoLines_eq_filter :
    isoLines source = source.molecule.data.incidence.lineFinset.filter
      (IsIsolatedTopRootLine source) := by
  ext line
  unfold isoLines
  simp only [Finset.mem_filter, LayerData.mem_rootLines, RawIncidence.mem_lineFinset, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem removal_lineCount :
    (removal source).molecule.data.incidence.lineCount + (isoLines source).card =
      source.molecule.data.incidence.lineCount := by
  change (source.molecule.data.linesInMoleculeComponents
      source.molecule.wellFormed.lineEndWellFormed (keptComponents source)).card +
    (isoLines source).card = _
  have kept : source.molecule.data.linesInMoleculeComponents
      source.molecule.wellFormed.lineEndWellFormed (keptComponents source) =
      source.molecule.data.incidence.lineFinset.filter
        (fun line => ¬ IsIsolatedTopRootLine source line) := by
    ext line
    rw [mem_keptLines_iff, Finset.mem_filter]
    exact ⟨fun h => ⟨RawIncidence.mem_lineFinset _ _, h⟩, fun h => h.2⟩
  rw [kept, isoLines_eq_filter, add_comm, Finset.card_filter_add_card_filter_not]
  simp [RawIncidence.lineFinset]

/-- The corrected `|H₀|` is unchanged. -/
theorem removal_initialSupportParticleNumber :
    (removal source).initialSupportParticleNumber = source.initialSupportParticleNumber := by
  unfold InitialGainMolecule.initialSupportParticleNumber
  have image : ((removal source).molecule.data.incidence.lineFinset.filter fun line =>
      (removal source).gain.LineHasInitialSupport (removal source).molecule.wellFormed line).map
        ⟨removalLineOf source, removalLineOf_injective source⟩ =
      source.molecule.data.incidence.lineFinset.filter fun line =>
        source.gain.LineHasInitialSupport source.molecule.wellFormed line := by
    ext line
    simp only [Finset.mem_map, Finset.mem_filter, RawIncidence.mem_lineFinset, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨kept, supported, rfl⟩
      exact (removal_lineHasInitialSupport_iff source kept).mp supported
    · intro supported
      have notIsolated := IsIsolatedTopRootLine.not_of_support supported
      refine ⟨removalLineFor source line notIsolated, ?_, removalLineOf_removalLineFor _ _ _⟩
      rw [removal_lineHasInitialSupport_iff, removalLineOf_removalLineFor]
      exact supported
  rw [← image, Finset.card_map]

/-- Target R1. -/
theorem removalCarriers : RemovalCarriers := by
  intro source
  exact ⟨removalAtomOf_bijective source, removalPortOf_bijective source,
    removalLinkOf_bijective source, removalLineOf_injective source,
    exists_removalLineOf_iff source, removal_labels source,
    removal_lineHasInitialSupport_iff source, removal_gain_card source,
    removal_lineCount source, removal_initialSupportParticleNumber source⟩

end

end Boltzmann.Estimates.Section15QuantitativeTreeRemoval
