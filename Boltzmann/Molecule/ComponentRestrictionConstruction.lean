module

public import Boltzmann.Molecule.ComponentRestriction

/-!
# Canonical construction of complete-component restrictions

This file constructs canonical `Fin`-named carriers for the restriction of a
well-formed molecule to a finite set of its complete molecule components.
The construction retains precisely the atom, edge, port, line, and internal
initial-link subtypes from `ComponentRestriction.lean`.  In particular, lines
and edges are selected independently of atoms, so an atom-free one-edge line
is retained without any special case.

The raw incidence and layer fields are transported definitionally through
canonical finite-carrier equivalences.  No simple-graph encoding is used:
edge identities are retained before renaming, hence loops and parallel edges
remain distinct.  The final section exposes the exact remaining certificate
needed to package the constructed data as a fully well-formed molecule.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

/-! ## Canonical finite names -/

/-- Canonical finite names for retained atoms. -/
def componentRestrictionAtomNaming (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :
    ComponentRestrictionAtom source components ≃
      AtomId (source.atomsInMoleculeComponents components).card :=
  (source.atomsInMoleculeComponents components).equivFin.trans
    Identity.equivFin.symm

/-- Canonical finite names for retained edges. -/
def componentRestrictionEdgeNaming (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :
    ComponentRestrictionEdge source components ≃
      EdgeId (source.edgesInMoleculeComponents components).card :=
  (source.edgesInMoleculeComponents components).equivFin.trans
    Identity.equivFin.symm

/-- Canonical finite names for retained ports. -/
def componentRestrictionPortNaming (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :
    ComponentRestrictionPort source components ≃
      PortId (source.portsInMoleculeComponents components).card :=
  (source.portsInMoleculeComponents components).equivFin.trans
    Identity.equivFin.symm

/-- Canonical finite names for retained particle lines. -/
def componentRestrictionLineNaming (source : MoleculeData)
    (hsource : source.WellFormed)
    (components : Finset source.incidence.MoleculeComponent) :
    ComponentRestrictionLine source hsource.lineEndWellFormed components ≃
      LineId (source.linesInMoleculeComponents
        hsource.lineEndWellFormed components).card :=
  (source.linesInMoleculeComponents
    hsource.lineEndWellFormed components).equivFin.trans
      Identity.equivFin.symm

/-- Canonical finite names for retained internal initial links. -/
def componentRestrictionLinkNaming (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :
    ComponentRestrictionLink source components ≃
      LinkId (source.initialLinksInternalToMoleculeComponents
        components).card :=
  (source.initialLinksInternalToMoleculeComponents components).equivFin.trans
    Identity.equivFin.symm

/-! ## Raw incidence construction -/

/-- The canonically named raw incidence restriction to complete components. -/
def componentRestrictionIncidence (source : MoleculeData)
    (hsource : source.WellFormed)
    (components : Finset source.incidence.MoleculeComponent) : RawIncidence where
  atomCount := (source.atomsInMoleculeComponents components).card
  edgeCount := (source.edgesInMoleculeComponents components).card
  portCount := (source.portsInMoleculeComponents components).card
  lineCount := (source.linesInMoleculeComponents
    hsource.lineEndWellFormed components).card
  linkCount := (source.initialLinksInternalToMoleculeComponents components).card
  atomKind atom := source.incidence.atomKind
    ((componentRestrictionAtomNaming source components).symm atom).1
  edgeForm edge := source.incidence.edgeForm
    ((componentRestrictionEdgeNaming source components).symm edge).1
  portEdge port := componentRestrictionEdgeNaming source components
    ((componentRestrictionPortNaming source components).symm port).edge
  portAtom port := componentRestrictionAtomNaming source components
    ((componentRestrictionPortNaming source components).symm port).atom
  portSide port := source.incidence.portSide
    ((componentRestrictionPortNaming source components).symm port).1
  lineOfEdge edge := componentRestrictionLineNaming source hsource components
    (((componentRestrictionEdgeNaming source components).symm edge).line hsource)

namespace ComponentRestrictionConstruction

variable {source : MoleculeData} (hsource : source.WellFormed)
  (components : Finset source.incidence.MoleculeComponent)

private abbrev targetIncidence : RawIncidence :=
  componentRestrictionIncidence source hsource components

@[simp]
theorem atomKind_naming (atom : ComponentRestrictionAtom source components) :
    (targetIncidence hsource components).atomKind
        (componentRestrictionAtomNaming source components atom) =
      source.incidence.atomKind atom.1 := by
  simp [targetIncidence, componentRestrictionIncidence]

@[simp]
theorem edgeForm_naming (edge : ComponentRestrictionEdge source components) :
    (targetIncidence hsource components).edgeForm
        (componentRestrictionEdgeNaming source components edge) =
      source.incidence.edgeForm edge.1 := by
  simp [targetIncidence, componentRestrictionIncidence]

@[simp]
theorem portEdge_naming (port : ComponentRestrictionPort source components) :
    (targetIncidence hsource components).portEdge
        (componentRestrictionPortNaming source components port) =
      componentRestrictionEdgeNaming source components port.edge := by
  simp [targetIncidence, componentRestrictionIncidence]

@[simp]
theorem portAtom_naming (port : ComponentRestrictionPort source components) :
    (targetIncidence hsource components).portAtom
        (componentRestrictionPortNaming source components port) =
      componentRestrictionAtomNaming source components port.atom := by
  simp [targetIncidence, componentRestrictionIncidence]

@[simp]
theorem portSide_naming (port : ComponentRestrictionPort source components) :
    (targetIncidence hsource components).portSide
        (componentRestrictionPortNaming source components port) =
      source.incidence.portSide port.1 := by
  simp [targetIncidence, componentRestrictionIncidence]

@[simp]
theorem lineOfEdge_naming
    (edge : ComponentRestrictionEdge source components) :
    (targetIncidence hsource components).lineOfEdge
        (componentRestrictionEdgeNaming source components edge) =
      componentRestrictionLineNaming source hsource components
        (edge.line hsource) := by
  simp [targetIncidence, componentRestrictionIncidence]

@[simp]
theorem portEdge_eq_naming_iff
    (port : ComponentRestrictionPort source components)
    (edge : ComponentRestrictionEdge source components) :
    (targetIncidence hsource components).portEdge
        (componentRestrictionPortNaming source components port) =
        componentRestrictionEdgeNaming source components edge ↔
      source.incidence.portEdge port.1 = edge.1 := by
  rw [portEdge_naming]
  constructor
  · intro h
    exact congrArg Subtype.val
      ((componentRestrictionEdgeNaming source components).injective h)
  · intro h
    apply congrArg (componentRestrictionEdgeNaming source components)
    exact Subtype.ext h

@[simp]
theorem portAtom_eq_naming_iff
    (port : ComponentRestrictionPort source components)
    (atom : ComponentRestrictionAtom source components) :
    (targetIncidence hsource components).portAtom
        (componentRestrictionPortNaming source components port) =
        componentRestrictionAtomNaming source components atom ↔
      source.incidence.portAtom port.1 = atom.1 := by
  rw [portAtom_naming]
  constructor
  · intro h
    exact congrArg Subtype.val
      ((componentRestrictionAtomNaming source components).injective h)
  · intro h
    apply congrArg (componentRestrictionAtomNaming source components)
    exact Subtype.ext h

/-- Exact preservation and reflection of raw side incidence. -/
theorem edgeAtAtomOnSide_naming_iff
    (atom : ComponentRestrictionAtom source components) (side : Side)
    (edge : ComponentRestrictionEdge source components) :
    (targetIncidence hsource components).EdgeAtAtomOnSide
        (componentRestrictionAtomNaming source components atom) side
        (componentRestrictionEdgeNaming source components edge) ↔
      source.incidence.EdgeAtAtomOnSide atom.1 side edge.1 := by
  constructor
  · intro htarget
    rcases ((targetIncidence hsource components).edgeAtAtomOnSide_iff _ _ _).mp
        htarget with ⟨targetPort, hAtom, hSide, hEdge⟩
    let port := (componentRestrictionPortNaming source components).symm
      targetPort
    have hPortName : componentRestrictionPortNaming source components port =
        targetPort :=
      (componentRestrictionPortNaming source components).apply_symm_apply _
    rw [source.incidence.edgeAtAtomOnSide_iff]
    refine ⟨port.1, ?_, ?_, ?_⟩
    · apply (portAtom_eq_naming_iff hsource components port atom).mp
      simpa [hPortName] using hAtom
    · have hPortSide := portSide_naming hsource components port
      rw [hPortName] at hPortSide
      exact hPortSide.symm.trans hSide
    · apply (portEdge_eq_naming_iff hsource components port edge).mp
      simpa [hPortName] using hEdge
  · intro hsourceIncidence
    rcases (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp
        hsourceIncidence with ⟨port, hAtom, hSide, hEdge⟩
    have hselected : source.PortInMoleculeComponents components port := by
      unfold MoleculeData.PortInMoleculeComponents
      rw [hEdge]
      exact (source.mem_edgesInMoleculeComponents_iff components edge.1).mp
        edge.2
    let retainedPort : ComponentRestrictionPort source components :=
      ⟨port, (source.mem_portsInMoleculeComponents_iff components port).mpr
        hselected⟩
    rw [(targetIncidence hsource components).edgeAtAtomOnSide_iff]
    refine ⟨componentRestrictionPortNaming source components retainedPort,
      ?_, ?_, ?_⟩
    · exact (portAtom_eq_naming_iff hsource components retainedPort atom).mpr
        hAtom
    · exact (portSide_naming hsource components retainedPort).trans hSide
    · exact (portEdge_eq_naming_iff hsource components retainedPort edge).mpr
        hEdge

/-- Exact preservation and reflection of end status on either local side. -/
theorem isEndOnSide_naming_iff (side : Side)
    (edge : ComponentRestrictionEdge source components) :
    (targetIncidence hsource components).IsEndOnSide side
        (componentRestrictionEdgeNaming source components edge) ↔
      source.incidence.IsEndOnSide side edge.1 := by
  rw [(targetIncidence hsource components).isEndOnSide_iff,
    source.incidence.isEndOnSide_iff]
  simp only [RawIncidence.mem_endEdges, edgeForm_naming]
  apply and_congr_right
  intro _
  apply or_congr_right
  constructor
  · rintro ⟨targetPort, hTargetPort, hSide⟩
    let port := (componentRestrictionPortNaming source components).symm
      targetPort
    have hPortName : componentRestrictionPortNaming source components port =
        targetPort :=
      (componentRestrictionPortNaming source components).apply_symm_apply _
    refine ⟨port.1, ?_, ?_⟩
    · rw [source.incidence.mem_portsOfEdge]
      apply (portEdge_eq_naming_iff hsource components port edge).mp
      have := (targetIncidence hsource components).mem_portsOfEdge
        (componentRestrictionEdgeNaming source components edge) targetPort
      rw [this] at hTargetPort
      simpa [hPortName] using hTargetPort
    · have hPortSide := portSide_naming hsource components port
      rw [hPortName] at hPortSide
      exact hPortSide.symm.trans hSide
  · rintro ⟨port, hPort, hSide⟩
    have hEdge : source.incidence.portEdge port = edge.1 :=
      (source.incidence.mem_portsOfEdge edge.1 port).mp hPort
    have hselected : source.PortInMoleculeComponents components port := by
      unfold MoleculeData.PortInMoleculeComponents
      rw [hEdge]
      exact (source.mem_edgesInMoleculeComponents_iff components edge.1).mp
        edge.2
    let retainedPort : ComponentRestrictionPort source components :=
      ⟨port, (source.mem_portsInMoleculeComponents_iff components port).mpr
        hselected⟩
    refine ⟨componentRestrictionPortNaming source components retainedPort,
      ?_, ?_⟩
    · rw [(targetIncidence hsource components).mem_portsOfEdge]
      exact (portEdge_eq_naming_iff hsource components retainedPort edge).mpr
        hEdge
    · exact (portSide_naming hsource components retainedPort).trans hSide

@[simp]
theorem isBottomEnd_naming_iff
    (edge : ComponentRestrictionEdge source components) :
    (targetIncidence hsource components).IsBottomEnd
        (componentRestrictionEdgeNaming source components edge) ↔
      source.incidence.IsBottomEnd edge.1 :=
  isEndOnSide_naming_iff hsource components .bottom edge

@[simp]
theorem isTopEnd_naming_iff
    (edge : ComponentRestrictionEdge source components) :
    (targetIncidence hsource components).IsTopEnd
        (componentRestrictionEdgeNaming source components edge) ↔
      source.incidence.IsTopEnd edge.1 :=
  isEndOnSide_naming_iff hsource components .top edge

/-- Canonical renaming of retained bottom ends.  Empty bottom ends are
included because the source and target predicates are transported exactly. -/
def bottomEndNaming :
    ComponentRestrictionBottomEnd source components ≃
      (targetIncidence hsource components).BottomEnd where
  toFun endEdge := by
    let retainedEdge : ComponentRestrictionEdge source components :=
      ⟨endEdge.1.1,
        (source.mem_edgesInMoleculeComponents_iff components
          endEdge.1.1).mpr endEdge.2⟩
    exact ⟨componentRestrictionEdgeNaming source components retainedEdge,
      (isBottomEnd_naming_iff hsource components retainedEdge).mpr
        endEdge.1.2⟩
  invFun targetEnd := by
    let retainedEdge := (componentRestrictionEdgeNaming source components).symm
      targetEnd.1
    have hEdgeName : componentRestrictionEdgeNaming source components
        retainedEdge = targetEnd.1 :=
      (componentRestrictionEdgeNaming source components).apply_symm_apply _
    have hTargetEnd : (targetIncidence hsource components).IsBottomEnd
        (componentRestrictionEdgeNaming source components retainedEdge) := by
      rw [hEdgeName]
      exact targetEnd.2
    exact ⟨⟨retainedEdge.1,
      (isBottomEnd_naming_iff hsource components retainedEdge).mp hTargetEnd⟩,
      (source.mem_edgesInMoleculeComponents_iff components retainedEdge.1).mp
        retainedEdge.2⟩
  left_inv endEdge := by
    apply Subtype.ext
    apply Subtype.ext
    simp
  right_inv targetEnd := by
    apply Subtype.ext
    simp

/-- Canonical renaming of retained top ends.  Empty top ends are included
because empty ends belong to both source and target end carriers. -/
def topEndNaming :
    ComponentRestrictionTopEnd source components ≃
      (targetIncidence hsource components).TopEnd where
  toFun endEdge := by
    let retainedEdge : ComponentRestrictionEdge source components :=
      ⟨endEdge.1.1,
        (source.mem_edgesInMoleculeComponents_iff components
          endEdge.1.1).mpr endEdge.2⟩
    exact ⟨componentRestrictionEdgeNaming source components retainedEdge,
      (isTopEnd_naming_iff hsource components retainedEdge).mpr
        endEdge.1.2⟩
  invFun targetEnd := by
    let retainedEdge := (componentRestrictionEdgeNaming source components).symm
      targetEnd.1
    have hEdgeName : componentRestrictionEdgeNaming source components
        retainedEdge = targetEnd.1 :=
      (componentRestrictionEdgeNaming source components).apply_symm_apply _
    have hTargetEnd : (targetIncidence hsource components).IsTopEnd
        (componentRestrictionEdgeNaming source components retainedEdge) := by
      rw [hEdgeName]
      exact targetEnd.2
    exact ⟨⟨retainedEdge.1,
      (isTopEnd_naming_iff hsource components retainedEdge).mp hTargetEnd⟩,
      (source.mem_edgesInMoleculeComponents_iff components retainedEdge.1).mp
        retainedEdge.2⟩
  left_inv endEdge := by
    apply Subtype.ext
    apply Subtype.ext
    simp
  right_inv targetEnd := by
    apply Subtype.ext
    simp

@[simp]
theorem bottomEndNaming_edge
    (endEdge : ComponentRestrictionBottomEnd source components) :
    (bottomEndNaming hsource components endEdge).1 =
      componentRestrictionEdgeNaming source components
        ⟨endEdge.1.1,
          (source.mem_edgesInMoleculeComponents_iff components
            endEdge.1.1).mpr endEdge.2⟩ :=
  rfl

@[simp]
theorem topEndNaming_edge
    (endEdge : ComponentRestrictionTopEnd source components) :
    (topEndNaming hsource components endEdge).1 =
      componentRestrictionEdgeNaming source components
        ⟨endEdge.1.1,
          (source.mem_edgesInMoleculeComponents_iff components
            endEdge.1.1).mpr endEdge.2⟩ :=
  rfl

end ComponentRestrictionConstruction

/-! ## Layer, initial-link, and bundled data construction -/

/-- Layer data transported exactly to the canonical restriction. -/
def componentRestrictionLayers (source : MoleculeData)
    (hsource : source.WellFormed)
    (components : Finset source.incidence.MoleculeComponent) :
    LayerData (componentRestrictionIncidence source hsource components) where
  bounds := source.layers.bounds
  atomLayer atom := source.layers.atomLayer
    ((componentRestrictionAtomNaming source components).symm atom).1
  startLayer line := source.layers.startLayer
    ((componentRestrictionLineNaming source hsource components).symm line).1
  finishLayer line := source.layers.finishLayer
    ((componentRestrictionLineNaming source hsource components).symm line).1

/-- Internal initial-link data transported through the exact retained
bottom-end equivalence. -/
def componentRestrictionLinks (source : MoleculeData)
    (hsource : source.WellFormed)
    (components : Finset source.incidence.MoleculeComponent) :
    InitialLinkData (componentRestrictionIncidence source hsource components) where
  linkEnds link :=
    Sym2.map (ComponentRestrictionConstruction.bottomEndNaming hsource components)
      (((componentRestrictionLinkNaming source components).symm link).linkEnds)

/-- Canonical standalone data underlying a complete-component restriction. -/
def componentRestrictionData (source : MoleculeData)
    (hsource : source.WellFormed)
    (components : Finset source.incidence.MoleculeComponent) : MoleculeData where
  incidence := componentRestrictionIncidence source hsource components
  layers := componentRestrictionLayers source hsource components
  links := componentRestrictionLinks source hsource components

namespace ComponentRestrictionConstruction

variable {source : MoleculeData} (hsource : source.WellFormed)
  (components : Finset source.incidence.MoleculeComponent)

private abbrev target : MoleculeData :=
  componentRestrictionData source hsource components

@[simp]
theorem atomLayer_naming (atom : ComponentRestrictionAtom source components) :
    (target hsource components).layers.atomLayer
        (componentRestrictionAtomNaming source components atom) =
      source.layers.atomLayer atom.1 := by
  simp [target, componentRestrictionData, componentRestrictionLayers]

@[simp]
theorem startLayer_naming
    (line : ComponentRestrictionLine source hsource.lineEndWellFormed
      components) :
    (target hsource components).layers.startLayer
        (componentRestrictionLineNaming source hsource components line) =
      source.layers.startLayer line.1 := by
  simp [target, componentRestrictionData, componentRestrictionLayers]

@[simp]
theorem finishLayer_naming
    (line : ComponentRestrictionLine source hsource.lineEndWellFormed
      components) :
    (target hsource components).layers.finishLayer
        (componentRestrictionLineNaming source hsource components line) =
      source.layers.finishLayer line.1 := by
  simp [target, componentRestrictionData, componentRestrictionLayers]

@[simp]
theorem linkEnds_naming
    (link : ComponentRestrictionLink source components) :
    (target hsource components).links.linkEnds
        (componentRestrictionLinkNaming source components link) =
      Sym2.map (bottomEndNaming hsource components) link.linkEnds := by
  simp [target, componentRestrictionData, componentRestrictionLinks]

/-! ## Exact traversal transport before well-formedness packaging -/

/-- Exact preservation and reflection of local seriality. -/
theorem serialAt_naming_iff
    (atom : ComponentRestrictionAtom source components)
    (bottom top : ComponentRestrictionEdge source components) :
    (target hsource components).incidence.SerialAt
        (componentRestrictionAtomNaming source components atom)
        (componentRestrictionEdgeNaming source components bottom)
        (componentRestrictionEdgeNaming source components top) ↔
      source.incidence.SerialAt atom.1 bottom.1 top.1 := by
  change (targetIncidence hsource components).SerialAt
      (componentRestrictionAtomNaming source components atom)
      (componentRestrictionEdgeNaming source components bottom)
      (componentRestrictionEdgeNaming source components top) ↔ _
  unfold RawIncidence.SerialAt
  rw [edgeAtAtomOnSide_naming_iff hsource components atom .bottom bottom,
    edgeAtAtomOnSide_naming_iff hsource components atom .top top,
    lineOfEdge_naming, lineOfEdge_naming]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro hline
    exact congrArg Subtype.val
      ((componentRestrictionLineNaming source hsource components).injective
        hline)
  · intro hline
    apply congrArg (componentRestrictionLineNaming source hsource components)
    exact Subtype.ext hline

/-- Exact preservation and reflection of an oriented parent bond. -/
theorem parentVia_naming_iff
    (edge : ComponentRestrictionEdge source components)
    (parent child : ComponentRestrictionAtom source components) :
    (target hsource components).incidence.ParentVia
        (componentRestrictionEdgeNaming source components edge)
        (componentRestrictionAtomNaming source components parent)
        (componentRestrictionAtomNaming source components child) ↔
      source.incidence.ParentVia edge.1 parent.1 child.1 := by
  change (targetIncidence hsource components).ParentVia
      (componentRestrictionEdgeNaming source components edge)
      (componentRestrictionAtomNaming source components parent)
      (componentRestrictionAtomNaming source components child) ↔ _
  unfold RawIncidence.ParentVia
  rw [edgeForm_naming,
    edgeAtAtomOnSide_naming_iff hsource components parent .bottom edge,
    edgeAtAtomOnSide_naming_iff hsource components child .top edge]

private def mapTraversalAux
    {incoming top : source.incidence.Edge} {atom : source.incidence.Atom}
    (walk : source.incidence.LineTraversal incoming atom top) :
    (hincoming : incoming ∈ source.edgesInMoleculeComponents components) →
    (hatom : atom ∈ source.atomsInMoleculeComponents components) →
    (htop : top ∈ source.edgesInMoleculeComponents components) →
    (target hsource components).incidence.LineTraversal
      (componentRestrictionEdgeNaming source components ⟨incoming, hincoming⟩)
      (componentRestrictionAtomNaming source components ⟨atom, hatom⟩)
      (componentRestrictionEdgeNaming source components ⟨top, htop⟩) := by
  induction walk with
  | finish serial =>
      intro hincoming hatom htop
      exact .finish
        ((serialAt_naming_iff hsource components ⟨_, hatom⟩
          ⟨_, hincoming⟩ ⟨_, htop⟩).mpr serial)
  | @step incoming bond top child parent serial parentVia rest ih =>
      intro hincoming hatom htop
      let retainedIncoming : ComponentRestrictionEdge source components :=
        ⟨incoming, hincoming⟩
      let retainedChild : ComponentRestrictionAtom source components :=
        ⟨child, hatom⟩
      have hsame : source.incidence.SameMoleculeComponent incoming bond :=
        Relation.EqvGen.rel _ _
          ⟨child, .bottom, .top, serial.1, serial.2.1⟩
      let retainedBond : ComponentRestrictionEdge source components :=
        retainedIncoming.ofSameMoleculeComponent bond hsame
      let retainedParent : ComponentRestrictionAtom source components :=
        ComponentRestrictionAtom.ofEdgeAt retainedBond parent .bottom
          parentVia.2.1
      exact .step
        ((serialAt_naming_iff hsource components retainedChild
          retainedIncoming retainedBond).mpr serial)
        ((parentVia_naming_iff hsource components retainedBond retainedParent
          retainedChild).mpr parentVia)
        (ih retainedBond.2 retainedParent.2 htop)

/-- Map a retained source traversal to the canonical target, preserving every
recursive serial and parent witness. -/
def mapTraversal
    {incoming top : ComponentRestrictionEdge source components}
    {atom : ComponentRestrictionAtom source components}
    (walk : source.incidence.LineTraversal incoming.1 atom.1 top.1) :
    (target hsource components).incidence.LineTraversal
      (componentRestrictionEdgeNaming source components incoming)
      (componentRestrictionAtomNaming source components atom)
      (componentRestrictionEdgeNaming source components top) :=
  mapTraversalAux hsource components walk incoming.2 atom.2 top.2

/-! ## Exact completion criterion -/

/-- The exact, unweakened remaining obligation for the canonical data.

All carriers and stored fields have already been constructed.  This predicate
asks precisely for the ordinary `MoleculeData.WellFormed` certificate of that
constructed value; it introduces no alternative path, end, layer, or link
semantics. -/
abbrev CanonicalRestrictionWellFormed : Prop :=
  (target hsource components).WellFormed

/-- A well-formed canonical restriction realizes the exact carrier interface
from `ComponentRestriction.lean`.  Thus proving
`CanonicalRestrictionWellFormed` is the only remaining construction
obligation; there is no further choice of target carriers or fields. -/
def realizationOfWellFormed
    (htarget : CanonicalRestrictionWellFormed hsource components) :
    ComponentRestrictionRealization source (target hsource components)
      components where
  sourceWellFormed := hsource
  targetWellFormed := htarget
  atomEquiv := componentRestrictionAtomNaming source components
  edgeEquiv := componentRestrictionEdgeNaming source components
  portEquiv := componentRestrictionPortNaming source components
  lineEquiv := componentRestrictionLineNaming source hsource components
  linkEquiv := componentRestrictionLinkNaming source components
  atomKind_map := atomKind_naming hsource components
  edgeForm_map := edgeForm_naming hsource components
  portEdge_map := portEdge_naming hsource components
  portAtom_map := portAtom_naming hsource components
  portSide_map := portSide_naming hsource components
  lineOfEdge_map := lineOfEdge_naming hsource components
  bounds_eq := rfl
  atomLayer_map atom := by
    change (target hsource components).layers.atomLayer
        (componentRestrictionAtomNaming source components atom) =
      source.layers.atomLayer atom.1
    exact atomLayer_naming hsource components atom
  startLayer_map line := by
    change (target hsource components).layers.startLayer
        (componentRestrictionLineNaming source hsource components line) =
      source.layers.startLayer line.1
    exact startLayer_naming hsource components line
  finishLayer_map line := by
    change (target hsource components).layers.finishLayer
        (componentRestrictionLineNaming source hsource components line) =
      source.layers.finishLayer line.1
    exact finishLayer_naming hsource components line
  bottomEndEquiv := bottomEndNaming hsource components
  bottomEndEquiv_edge := bottomEndNaming_edge hsource components
  topEndEquiv := topEndNaming hsource components
  topEndEquiv_edge := topEndNaming_edge hsource components
  bottomEndOf_map line := by
    let candidate := bottomEndNaming hsource components
      (line.bottomEnd hsource)
    have hOwner : (target hsource components).incidence.lineOfEdge
        candidate.1 = componentRestrictionLineNaming source hsource components
          line := by
      change (targetIncidence hsource components).lineOfEdge candidate.1 =
        componentRestrictionLineNaming source hsource components line
      rw [bottomEndNaming_edge, lineOfEdge_naming]
      apply congrArg (componentRestrictionLineNaming source hsource components)
      apply Subtype.ext
      exact hsource.lineEndWellFormed.lineOfEdge_bottomEndOf line.1
    have hChosen := htarget.lineEndWellFormed.bottomEndOf_lineOfEdge candidate
    rw [hOwner] at hChosen
    exact hChosen
  topEndOf_map line := by
    let candidate := topEndNaming hsource components (line.topEnd hsource)
    have hOwner : (target hsource components).incidence.lineOfEdge
        candidate.1 = componentRestrictionLineNaming source hsource components
          line := by
      change (targetIncidence hsource components).lineOfEdge candidate.1 =
        componentRestrictionLineNaming source hsource components line
      rw [topEndNaming_edge, lineOfEdge_naming]
      apply congrArg (componentRestrictionLineNaming source hsource components)
      apply Subtype.ext
      exact hsource.lineEndWellFormed.lineOfEdge_topEndOf line.1
    have hChosen := htarget.lineEndWellFormed.topEndOf_lineOfEdge candidate
    rw [hOwner] at hChosen
    exact hChosen
  linkEnds_map := linkEnds_naming hsource components

/-- The canonical construction is realizable exactly when its single
remaining well-formedness obligation is inhabited. -/
theorem realizes_iff_canonicalRestrictionWellFormed :
    RealizesMoleculeComponentRestriction source (target hsource components)
        components ↔
      CanonicalRestrictionWellFormed hsource components := by
  constructor
  · rintro ⟨realization⟩
    exact realization.targetWellFormed
  · intro htarget
    exact ⟨realizationOfWellFormed hsource components htarget⟩

end ComponentRestrictionConstruction

end

end Boltzmann.Molecule
