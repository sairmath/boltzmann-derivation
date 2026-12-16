module

public import Boltzmann.HardSphere.TruncatedDynamics
public import Boltzmann.Molecule.Isomorphism

/-!
# Restriction to complete molecule components

This file gives a carrier-exact interface for realizing the restriction of a
well-formed molecule to a finite collection of its complete edge-incidence
components.  Complete components, rather than an atom subset, are essential:
an isolated empty particle line has an edge and a component but no atom.

The five retained source carriers are specified independently and exactly.
Atoms and ports are retained through incidence with a selected component,
edges and lines through their complete-component owner, and initial links
only when both members of their unordered bottom-end pair are retained.  In
particular, a link joining a selected component to a discarded component is
not silently truncated to a one-ended object.

`ComponentRestrictionRealization` is evidence about two already supplied
`MoleculeData` values.  It is not an existence theorem.  Its fields include
well-formedness of both values, equivalences from every exact retained source
carrier onto the complete target carrier, all primitive incidence and layer
commuting laws, exact bottom/top endpoint transport, and exact internal-link
transport.  Consequently a witness describes a genuine standalone target,
including atom-free lines; no claim is made that such a witness can always be
constructed from a component finset without a separate finite-carrier
allocation.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

/-! ## Exact retained finite carriers -/

namespace MoleculeData

/-- A source edge belongs to one of the selected complete components. -/
def EdgeInMoleculeComponents (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent)
    (edge : source.incidence.Edge) : Prop :=
  source.incidence.moleculeComponentOfEdge edge ∈ components

/-- Exact finite edge carrier of a whole-component restriction. -/
def edgesInMoleculeComponents (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :
    Finset source.incidence.Edge := by
  classical
  exact source.incidence.edgeFinset.filter
    (source.EdgeInMoleculeComponents components)

/-- A source atom belongs to the restriction exactly when one of its
incidences lies in a selected complete component. -/
def AtomInMoleculeComponents (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent)
    (atom : source.incidence.Atom) : Prop :=
  ∃ (edge : source.incidence.Edge) (side : Side),
    source.EdgeInMoleculeComponents components edge ∧
      source.incidence.EdgeAtAtomOnSide atom side edge

/-- Exact finite atom carrier of a whole-component restriction. -/
def atomsInMoleculeComponents (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :
    Finset source.incidence.Atom := by
  classical
  exact source.incidence.atomFinset.filter
    (source.AtomInMoleculeComponents components)

/-- A source port belongs to the restriction exactly when its edge does. -/
def PortInMoleculeComponents (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent)
    (port : source.incidence.Port) : Prop :=
  source.EdgeInMoleculeComponents components
    (source.incidence.portEdge port)

/-- Exact finite port carrier of a whole-component restriction. -/
def portsInMoleculeComponents (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :
    Finset source.incidence.Port := by
  classical
  exact source.incidence.portFinset.filter
    (source.PortInMoleculeComponents components)

/-- A source particle line belongs to the restriction exactly when the
complete component of its certified bottom end is selected. -/
def LineInMoleculeComponents (source : MoleculeData)
    (ends : source.incidence.LineEndWellFormed)
    (components : Finset source.incidence.MoleculeComponent)
    (line : source.incidence.Line) : Prop :=
  source.incidence.moleculeComponentOfLine ends line ∈ components

/-- Exact finite particle-line carrier of a whole-component restriction.
This definition includes atom-free one-edge lines. -/
def linesInMoleculeComponents (source : MoleculeData)
    (ends : source.incidence.LineEndWellFormed)
    (components : Finset source.incidence.MoleculeComponent) :
    Finset source.incidence.Line := by
  classical
  exact source.incidence.lineFinset.filter
    (source.LineInMoleculeComponents ends components)

/-- A source initial link is internal to the selected components when every
member of its unordered bottom-end pair belongs to a selected component. -/
def InitialLinkInternalToMoleculeComponents (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent)
    (link : source.incidence.Link) : Prop :=
  ∀ endEdge : source.incidence.BottomEnd,
    source.links.EndIncident link endEdge →
      source.EdgeInMoleculeComponents components endEdge.1

/-- Exact finite carrier of internal initial links. -/
def initialLinksInternalToMoleculeComponents (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :
    Finset source.incidence.Link := by
  classical
  exact source.incidence.linkFinset.filter
    (source.InitialLinkInternalToMoleculeComponents components)

@[simp]
theorem mem_edgesInMoleculeComponents_iff (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent)
    (edge : source.incidence.Edge) :
    edge ∈ source.edgesInMoleculeComponents components ↔
      source.EdgeInMoleculeComponents components edge := by
  simp [edgesInMoleculeComponents]

@[simp]
theorem mem_atomsInMoleculeComponents_iff (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent)
    (atom : source.incidence.Atom) :
    atom ∈ source.atomsInMoleculeComponents components ↔
      source.AtomInMoleculeComponents components atom := by
  simp [atomsInMoleculeComponents]

@[simp]
theorem mem_portsInMoleculeComponents_iff (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent)
    (port : source.incidence.Port) :
    port ∈ source.portsInMoleculeComponents components ↔
      source.PortInMoleculeComponents components port := by
  simp [portsInMoleculeComponents]

@[simp]
theorem mem_linesInMoleculeComponents_iff (source : MoleculeData)
    (ends : source.incidence.LineEndWellFormed)
    (components : Finset source.incidence.MoleculeComponent)
    (line : source.incidence.Line) :
    line ∈ source.linesInMoleculeComponents ends components ↔
      source.LineInMoleculeComponents ends components line := by
  simp [linesInMoleculeComponents]

@[simp]
theorem mem_initialLinksInternalToMoleculeComponents_iff
    (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent)
    (link : source.incidence.Link) :
    link ∈ source.initialLinksInternalToMoleculeComponents components ↔
      source.InitialLinkInternalToMoleculeComponents components link := by
  simp [initialLinksInternalToMoleculeComponents]

end MoleculeData

/-- Nominal retained atom carrier. -/
abbrev ComponentRestrictionAtom (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :=
  {atom : source.incidence.Atom //
    atom ∈ source.atomsInMoleculeComponents components}

/-- Nominal retained edge carrier. -/
abbrev ComponentRestrictionEdge (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :=
  {edge : source.incidence.Edge //
    edge ∈ source.edgesInMoleculeComponents components}

/-- Nominal retained port carrier. -/
abbrev ComponentRestrictionPort (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :=
  {port : source.incidence.Port //
    port ∈ source.portsInMoleculeComponents components}

/-- Nominal retained line carrier. -/
abbrev ComponentRestrictionLine (source : MoleculeData)
    (ends : source.incidence.LineEndWellFormed)
    (components : Finset source.incidence.MoleculeComponent) :=
  {line : source.incidence.Line //
    line ∈ source.linesInMoleculeComponents ends components}

/-- Nominal retained internal-link carrier. -/
abbrev ComponentRestrictionLink (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :=
  {link : source.incidence.Link //
    link ∈ source.initialLinksInternalToMoleculeComponents components}

/-- Retained bottom ends, including retained empty ends. -/
abbrev ComponentRestrictionBottomEnd (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :=
  {endEdge : source.incidence.BottomEnd //
    source.EdgeInMoleculeComponents components endEdge.1}

/-- Retained top ends, including retained empty ends. -/
abbrev ComponentRestrictionTopEnd (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :=
  {endEdge : source.incidence.TopEnd //
    source.EdgeInMoleculeComponents components endEdge.1}

namespace ComponentRestrictionPort

/-- The retained edge underlying a retained port. -/
def edge {source : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (port : ComponentRestrictionPort source components) :
    ComponentRestrictionEdge source components := by
  refine ⟨source.incidence.portEdge port.1, ?_⟩
  rw [source.mem_edgesInMoleculeComponents_iff]
  exact (source.mem_portsInMoleculeComponents_iff components port.1).mp port.2

/-- The retained atom underlying a retained port. -/
def atom {source : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (port : ComponentRestrictionPort source components) :
    ComponentRestrictionAtom source components := by
  refine ⟨source.incidence.portAtom port.1, ?_⟩
  rw [source.mem_atomsInMoleculeComponents_iff]
  refine ⟨source.incidence.portEdge port.1,
    source.incidence.portSide port.1, ?_, ?_⟩
  · exact (source.mem_portsInMoleculeComponents_iff components port.1).mp
      port.2
  · rw [source.incidence.edgeAtAtomOnSide_iff]
    exact ⟨port.1, rfl, rfl, rfl⟩

end ComponentRestrictionPort

namespace ComponentRestrictionEdge

/-- Transport selected-component membership along complete molecule
connectivity. -/
def ofSameMoleculeComponent {source : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (anchor : ComponentRestrictionEdge source components)
    (edge : source.incidence.Edge)
    (hsame : source.incidence.SameMoleculeComponent anchor.1 edge) :
    ComponentRestrictionEdge source components := by
  refine ⟨edge, ?_⟩
  rw [source.mem_edgesInMoleculeComponents_iff]
  unfold MoleculeData.EdgeInMoleculeComponents
  rw [← (source.incidence.moleculeComponentOfEdge_eq_iff
    anchor.1 edge).mpr hsame]
  exact (source.mem_edgesInMoleculeComponents_iff components anchor.1).mp
    anchor.2

@[simp]
theorem coe_ofSameMoleculeComponent {source : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (anchor : ComponentRestrictionEdge source components)
    (edge : source.incidence.Edge)
    (hsame : source.incidence.SameMoleculeComponent anchor.1 edge) :
    (anchor.ofSameMoleculeComponent edge hsame).1 = edge :=
  rfl

/-- The retained owner line of a retained edge.  Whole-component selection
is what makes this total, including for an empty end. -/
def line {source : MoleculeData} (hsource : source.WellFormed)
    {components : Finset source.incidence.MoleculeComponent}
    (edge : ComponentRestrictionEdge source components) :
    ComponentRestrictionLine source hsource.lineEndWellFormed components := by
  refine ⟨source.incidence.lineOfEdge edge.1, ?_⟩
  rw [source.mem_linesInMoleculeComponents_iff]
  unfold MoleculeData.LineInMoleculeComponents
  rw [← source.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
    hsource.linePathWellFormed (source.incidence.lineOfEdge edge.1) edge.1 rfl]
  exact (source.mem_edgesInMoleculeComponents_iff components edge.1).mp edge.2

end ComponentRestrictionEdge

namespace ComponentRestrictionAtom

/-- An atom incident to a retained edge is itself retained. -/
def ofEdgeAt {source : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (edge : ComponentRestrictionEdge source components)
    (atom : source.incidence.Atom) (side : Side)
    (hincidence : source.incidence.EdgeAtAtomOnSide atom side edge.1) :
    ComponentRestrictionAtom source components := by
  refine ⟨atom, ?_⟩
  rw [source.mem_atomsInMoleculeComponents_iff]
  exact ⟨edge.1, side,
    (source.mem_edgesInMoleculeComponents_iff components edge.1).mp edge.2,
    hincidence⟩

@[simp]
theorem coe_ofEdgeAt {source : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (edge : ComponentRestrictionEdge source components)
    (atom : source.incidence.Atom) (side : Side)
    (hincidence : source.incidence.EdgeAtAtomOnSide atom side edge.1) :
    (ComponentRestrictionAtom.ofEdgeAt edge atom side hincidence).1 = atom :=
  rfl

end ComponentRestrictionAtom

namespace ComponentRestrictionLine

/-- The retained certified bottom end of a retained particle line. -/
def bottomEnd {source : MoleculeData} (hsource : source.WellFormed)
    {components : Finset source.incidence.MoleculeComponent}
    (line : ComponentRestrictionLine source hsource.lineEndWellFormed
      components) :
    ComponentRestrictionBottomEnd source components := by
  let endEdge := hsource.lineEndWellFormed.bottomEndOf line.1
  refine ⟨endEdge, ?_⟩
  unfold MoleculeData.EdgeInMoleculeComponents
  rw [source.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
    hsource.linePathWellFormed line.1 endEdge.1
    (hsource.lineEndWellFormed.lineOfEdge_bottomEndOf line.1)]
  exact (source.mem_linesInMoleculeComponents_iff
    hsource.lineEndWellFormed components line.1).mp line.2

/-- The retained certified top end of a retained particle line. -/
def topEnd {source : MoleculeData} (hsource : source.WellFormed)
    {components : Finset source.incidence.MoleculeComponent}
    (line : ComponentRestrictionLine source hsource.lineEndWellFormed
      components) :
    ComponentRestrictionTopEnd source components := by
  let endEdge := hsource.lineEndWellFormed.topEndOf line.1
  refine ⟨endEdge, ?_⟩
  unfold MoleculeData.EdgeInMoleculeComponents
  rw [source.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
    hsource.linePathWellFormed line.1 endEdge.1
    (hsource.lineEndWellFormed.lineOfEdge_topEndOf line.1)]
  exact (source.mem_linesInMoleculeComponents_iff
    hsource.lineEndWellFormed components line.1).mp line.2

end ComponentRestrictionLine

namespace ComponentRestrictionLink

/-- The exact unordered retained bottom-end pair of an internal source link. -/
def linkEnds {source : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (link : ComponentRestrictionLink source components) :
    Sym2 (ComponentRestrictionBottomEnd source components) :=
  (source.links.linkEnds link.1).attachWith (by
    intro endEdge hend
    exact (source.mem_initialLinksInternalToMoleculeComponents_iff
      components link.1).mp link.2 endEdge hend)

@[simp]
theorem linkEnds_map_val {source : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (link : ComponentRestrictionLink source components) :
    Sym2.map (fun endEdge : ComponentRestrictionBottomEnd source components =>
      endEdge.1) link.linkEnds = source.links.linkEnds link.1 := by
  exact Sym2.attachWith_map_subtypeVal _

end ComponentRestrictionLink

/-! ## Exact realization by standalone molecule data -/

/-- Exact realization of a restriction to whole complete components.

The structure is intentionally evidence, not a constructor.  The target is
required to be independently well formed, while the commuting laws identify
every one of its stored carriers and fields with the exact retained source
subtypes. -/
structure ComponentRestrictionRealization (source target : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) where
  sourceWellFormed : source.WellFormed
  targetWellFormed : target.WellFormed
  atomEquiv :
    ComponentRestrictionAtom source components ≃ target.incidence.Atom
  edgeEquiv :
    ComponentRestrictionEdge source components ≃ target.incidence.Edge
  portEquiv :
    ComponentRestrictionPort source components ≃ target.incidence.Port
  lineEquiv :
    ComponentRestrictionLine source sourceWellFormed.lineEndWellFormed
      components ≃ target.incidence.Line
  linkEquiv :
    ComponentRestrictionLink source components ≃ target.incidence.Link
  atomKind_map : ∀ atom,
    target.incidence.atomKind (atomEquiv atom) =
      source.incidence.atomKind atom.1
  edgeForm_map : ∀ edge,
    target.incidence.edgeForm (edgeEquiv edge) =
      source.incidence.edgeForm edge.1
  portEdge_map : ∀ port,
    target.incidence.portEdge (portEquiv port) = edgeEquiv port.edge
  portAtom_map : ∀ port,
    target.incidence.portAtom (portEquiv port) = atomEquiv port.atom
  portSide_map : ∀ port,
    target.incidence.portSide (portEquiv port) =
      source.incidence.portSide port.1
  lineOfEdge_map : ∀ edge,
    target.incidence.lineOfEdge (edgeEquiv edge) =
      lineEquiv (edge.line sourceWellFormed)
  bounds_eq : source.layers.bounds = target.layers.bounds
  atomLayer_map : ∀ atom,
    target.layers.atomLayer (atomEquiv atom) =
      AtomLayer.cast bounds_eq (source.layers.atomLayer atom.1)
  startLayer_map : ∀ line,
    target.layers.startLayer (lineEquiv line) =
      AtomLayer.cast bounds_eq (source.layers.startLayer line.1)
  finishLayer_map : ∀ line,
    target.layers.finishLayer (lineEquiv line) =
      FinishLayer.cast bounds_eq (source.layers.finishLayer line.1)
  bottomEndEquiv :
    ComponentRestrictionBottomEnd source components ≃
      target.incidence.BottomEnd
  bottomEndEquiv_edge : ∀ endEdge,
    (bottomEndEquiv endEdge).1 =
      edgeEquiv ⟨endEdge.1.1,
        (source.mem_edgesInMoleculeComponents_iff components
          endEdge.1.1).mpr endEdge.2⟩
  topEndEquiv :
    ComponentRestrictionTopEnd source components ≃ target.incidence.TopEnd
  topEndEquiv_edge : ∀ endEdge,
    (topEndEquiv endEdge).1 =
      edgeEquiv ⟨endEdge.1.1,
        (source.mem_edgesInMoleculeComponents_iff components
          endEdge.1.1).mpr endEdge.2⟩
  bottomEndOf_map : ∀ line,
    targetWellFormed.lineEndWellFormed.bottomEndOf (lineEquiv line) =
      bottomEndEquiv (line.bottomEnd sourceWellFormed)
  topEndOf_map : ∀ line,
    targetWellFormed.lineEndWellFormed.topEndOf (lineEquiv line) =
      topEndEquiv (line.topEnd sourceWellFormed)
  linkEnds_map : ∀ link,
    target.links.linkEnds (linkEquiv link) =
      Sym2.map bottomEndEquiv link.linkEnds

/-- Proposition-valued realizability relation.  It introduces no choice of a
target and therefore asserts no unconditional existence. -/
def RealizesMoleculeComponentRestriction (source target : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) : Prop :=
  Nonempty (ComponentRestrictionRealization source target components)

namespace ComponentRestrictionRealization

variable {source target : MoleculeData}
  {components : Finset source.incidence.MoleculeComponent}

/-! ## Carrier completeness and cardinalities -/

/-- Every target atom has a unique retained source atom. -/
theorem targetAtom_hasUniqueSource
    (realization : ComponentRestrictionRealization source target components)
    (atom : target.incidence.Atom) :
    ∃! sourceAtom : ComponentRestrictionAtom source components,
      realization.atomEquiv sourceAtom = atom := by
  refine ⟨realization.atomEquiv.symm atom, by simp, ?_⟩
  intro candidate hcandidate
  exact realization.atomEquiv.injective (by simpa using hcandidate)

/-- Every target edge has a unique retained source edge. -/
theorem targetEdge_hasUniqueSource
    (realization : ComponentRestrictionRealization source target components)
    (edge : target.incidence.Edge) :
    ∃! sourceEdge : ComponentRestrictionEdge source components,
      realization.edgeEquiv sourceEdge = edge := by
  refine ⟨realization.edgeEquiv.symm edge, by simp, ?_⟩
  intro candidate hcandidate
  exact realization.edgeEquiv.injective (by simpa using hcandidate)

/-- Every target port has a unique retained source port. -/
theorem targetPort_hasUniqueSource
    (realization : ComponentRestrictionRealization source target components)
    (port : target.incidence.Port) :
    ∃! sourcePort : ComponentRestrictionPort source components,
      realization.portEquiv sourcePort = port := by
  refine ⟨realization.portEquiv.symm port, by simp, ?_⟩
  intro candidate hcandidate
  exact realization.portEquiv.injective (by simpa using hcandidate)

/-- Every target line has a unique retained source line, including an
atom-free target line. -/
theorem targetLine_hasUniqueSource
    (realization : ComponentRestrictionRealization source target components)
    (line : target.incidence.Line) :
    ∃! sourceLine : ComponentRestrictionLine source
        realization.sourceWellFormed.lineEndWellFormed components,
      realization.lineEquiv sourceLine = line := by
  refine ⟨realization.lineEquiv.symm line, by simp, ?_⟩
  intro candidate hcandidate
  exact realization.lineEquiv.injective (by simpa using hcandidate)

/-- Every target link has a unique internal source link. -/
theorem targetLink_hasUniqueSource
    (realization : ComponentRestrictionRealization source target components)
    (link : target.incidence.Link) :
    ∃! sourceLink : ComponentRestrictionLink source components,
      realization.linkEquiv sourceLink = link := by
  refine ⟨realization.linkEquiv.symm link, by simp, ?_⟩
  intro candidate hcandidate
  exact realization.linkEquiv.injective (by simpa using hcandidate)

/-- Exact atom-carrier cardinality of the standalone target. -/
theorem atomCount_eq_card
    (realization : ComponentRestrictionRealization source target components) :
    target.incidence.atomCount =
      (source.atomsInMoleculeComponents components).card := by
  calc
    target.incidence.atomCount =
        Fintype.card target.incidence.Atom :=
      (Identity.card (kind := .atom)
        (count := target.incidence.atomCount)).symm
    _ = Fintype.card (ComponentRestrictionAtom source components) :=
      (Fintype.card_congr realization.atomEquiv).symm
    _ = (source.atomsInMoleculeComponents components).card :=
      Fintype.card_coe _

/-- Exact edge-carrier cardinality of the standalone target. -/
theorem edgeCount_eq_card
    (realization : ComponentRestrictionRealization source target components) :
    target.incidence.edgeCount =
      (source.edgesInMoleculeComponents components).card := by
  calc
    target.incidence.edgeCount =
        Fintype.card target.incidence.Edge :=
      (Identity.card (kind := .edge)
        (count := target.incidence.edgeCount)).symm
    _ = Fintype.card (ComponentRestrictionEdge source components) :=
      (Fintype.card_congr realization.edgeEquiv).symm
    _ = (source.edgesInMoleculeComponents components).card :=
      Fintype.card_coe _

/-- Exact port-carrier cardinality of the standalone target. -/
theorem portCount_eq_card
    (realization : ComponentRestrictionRealization source target components) :
    target.incidence.portCount =
      (source.portsInMoleculeComponents components).card := by
  calc
    target.incidence.portCount =
        Fintype.card target.incidence.Port :=
      (Identity.card (kind := .port)
        (count := target.incidence.portCount)).symm
    _ = Fintype.card (ComponentRestrictionPort source components) :=
      (Fintype.card_congr realization.portEquiv).symm
    _ = (source.portsInMoleculeComponents components).card :=
      Fintype.card_coe _

/-- Exact line-carrier cardinality, including atom-free lines. -/
theorem lineCount_eq_card
    (realization : ComponentRestrictionRealization source target components) :
    target.incidence.lineCount =
      (source.linesInMoleculeComponents
        realization.sourceWellFormed.lineEndWellFormed components).card := by
  calc
    target.incidence.lineCount =
        Fintype.card target.incidence.Line :=
      (Identity.card (kind := .line)
        (count := target.incidence.lineCount)).symm
    _ = Fintype.card (ComponentRestrictionLine source
        realization.sourceWellFormed.lineEndWellFormed components) :=
      (Fintype.card_congr realization.lineEquiv).symm
    _ = (source.linesInMoleculeComponents
          realization.sourceWellFormed.lineEndWellFormed components).card :=
      Fintype.card_coe _

/-- Exact internal-link carrier cardinality. -/
theorem linkCount_eq_card
    (realization : ComponentRestrictionRealization source target components) :
    target.incidence.linkCount =
      (source.initialLinksInternalToMoleculeComponents components).card := by
  calc
    target.incidence.linkCount =
        Fintype.card target.incidence.Link :=
      (Identity.card (kind := .link)
        (count := target.incidence.linkCount)).symm
    _ = Fintype.card (ComponentRestrictionLink source components) :=
      (Fintype.card_congr realization.linkEquiv).symm
    _ = (source.initialLinksInternalToMoleculeComponents components).card :=
      Fintype.card_coe _

/-! ## Incidence, seriality, and parent structure -/

/-- Exact preservation and reflection of one local edge incidence. -/
theorem edgeAtAtomOnSide_iff
    (realization : ComponentRestrictionRealization source target components)
    (atom : ComponentRestrictionAtom source components) (side : Side)
    (edge : ComponentRestrictionEdge source components) :
    target.incidence.EdgeAtAtomOnSide (realization.atomEquiv atom) side
        (realization.edgeEquiv edge) ↔
      source.incidence.EdgeAtAtomOnSide atom.1 side edge.1 := by
  constructor
  · intro htarget
    rcases (target.incidence.edgeAtAtomOnSide_iff _ _ _).mp htarget with
      ⟨targetPort, hAtom, hSide, hEdge⟩
    let sourcePort := realization.portEquiv.symm targetPort
    have hPortMap : realization.portEquiv sourcePort = targetPort :=
      realization.portEquiv.apply_symm_apply targetPort
    rw [source.incidence.edgeAtAtomOnSide_iff]
    refine ⟨sourcePort.1, ?_, ?_, ?_⟩
    · have hRetained : sourcePort.atom = atom := by
        apply realization.atomEquiv.injective
        rw [← realization.portAtom_map sourcePort, hPortMap, hAtom]
      exact congrArg Subtype.val hRetained
    · rw [← realization.portSide_map sourcePort, hPortMap, hSide]
    · have hRetained : sourcePort.edge = edge := by
        apply realization.edgeEquiv.injective
        rw [← realization.portEdge_map sourcePort, hPortMap, hEdge]
      exact congrArg Subtype.val hRetained
  · intro hsource
    rcases (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp hsource with
      ⟨sourcePort, hAtom, hSide, hEdge⟩
    have hselected : source.PortInMoleculeComponents components sourcePort := by
      unfold MoleculeData.PortInMoleculeComponents
      rw [hEdge]
      exact (source.mem_edgesInMoleculeComponents_iff components edge.1).mp
        edge.2
    let retainedPort : ComponentRestrictionPort source components :=
      ⟨sourcePort,
        (source.mem_portsInMoleculeComponents_iff components sourcePort).mpr
          hselected⟩
    rw [target.incidence.edgeAtAtomOnSide_iff]
    refine ⟨realization.portEquiv retainedPort, ?_, ?_, ?_⟩
    · rw [realization.portAtom_map]
      apply congrArg realization.atomEquiv
      apply Subtype.ext
      exact hAtom
    · exact (realization.portSide_map retainedPort).trans hSide
    · rw [realization.portEdge_map]
      apply congrArg realization.edgeEquiv
      apply Subtype.ext
      exact hEdge

/-- Exact preservation and reflection of seriality on a particle line. -/
theorem serialAt_iff
    (realization : ComponentRestrictionRealization source target components)
    (atom : ComponentRestrictionAtom source components)
    (bottom top : ComponentRestrictionEdge source components) :
    target.incidence.SerialAt (realization.atomEquiv atom)
        (realization.edgeEquiv bottom) (realization.edgeEquiv top) ↔
      source.incidence.SerialAt atom.1 bottom.1 top.1 := by
  unfold RawIncidence.SerialAt
  rw [realization.edgeAtAtomOnSide_iff atom .bottom bottom,
    realization.edgeAtAtomOnSide_iff atom .top top,
    realization.lineOfEdge_map, realization.lineOfEdge_map]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro hline
    exact congrArg Subtype.val (realization.lineEquiv.injective hline)
  · intro hline
    apply congrArg realization.lineEquiv
    exact Subtype.ext hline

/-- Exact preservation and reflection of a particular oriented parent bond. -/
theorem parentVia_iff
    (realization : ComponentRestrictionRealization source target components)
    (edge : ComponentRestrictionEdge source components)
    (parent child : ComponentRestrictionAtom source components) :
    target.incidence.ParentVia (realization.edgeEquiv edge)
        (realization.atomEquiv parent) (realization.atomEquiv child) ↔
      source.incidence.ParentVia edge.1 parent.1 child.1 := by
  unfold RawIncidence.ParentVia
  rw [realization.edgeForm_map,
    realization.edgeAtAtomOnSide_iff parent .bottom edge,
    realization.edgeAtAtomOnSide_iff child .top edge]

private def mapLineTraversalRawAux
    (realization : ComponentRestrictionRealization source target components)
    {incoming top : source.incidence.Edge} {atom : source.incidence.Atom}
    (walk : source.incidence.LineTraversal incoming atom top) :
    (hincoming : incoming ∈ source.edgesInMoleculeComponents components) →
    (hatom : atom ∈ source.atomsInMoleculeComponents components) →
    (htop : top ∈ source.edgesInMoleculeComponents components) →
    target.incidence.LineTraversal
      (realization.edgeEquiv ⟨incoming, hincoming⟩)
      (realization.atomEquiv ⟨atom, hatom⟩)
      (realization.edgeEquiv ⟨top, htop⟩) := by
  induction walk with
  | finish serial =>
      intro hincoming hatom htop
      exact .finish
        ((realization.serialAt_iff ⟨_, hatom⟩ ⟨_, hincoming⟩
          ⟨_, htop⟩).mpr serial)
  | @step incoming bond top child parent serial parentVia rest ih =>
      intro hincoming hatom htop
      let retainedIncoming : ComponentRestrictionEdge source components :=
        ⟨incoming, hincoming⟩
      let retainedAtom : ComponentRestrictionAtom source components :=
        ⟨child, hatom⟩
      have hsame : source.incidence.SameMoleculeComponent incoming bond :=
        Relation.EqvGen.rel _ _
          ⟨child, .bottom, .top, serial.1, serial.2.1⟩
      let retainedBond : ComponentRestrictionEdge source components :=
        retainedIncoming.ofSameMoleculeComponent bond hsame
      let retainedParent : ComponentRestrictionAtom source components :=
        ComponentRestrictionAtom.ofEdgeAt retainedBond parent .bottom
          parentVia.2.1
      have hserialTarget :
          target.incidence.SerialAt (realization.atomEquiv retainedAtom)
            (realization.edgeEquiv retainedIncoming)
            (realization.edgeEquiv retainedBond) :=
        (realization.serialAt_iff retainedAtom retainedIncoming
          retainedBond).mpr (by
            change source.incidence.SerialAt child incoming bond
            exact serial)
      have hparentTarget :
          target.incidence.ParentVia (realization.edgeEquiv retainedBond)
            (realization.atomEquiv retainedParent)
            (realization.atomEquiv retainedAtom) :=
        (realization.parentVia_iff retainedBond retainedParent
          retainedAtom).mpr (by
            change source.incidence.ParentVia bond parent child
            exact parentVia)
      exact .step hserialTarget hparentTarget
        (ih retainedBond.2 retainedParent.2 htop)

/-- Map an exact source line traversal to the target traversal with the same
recursive serial/parent structure.  Membership of every intermediate bond
and parent atom is derived from the selected component of the incoming edge;
it is not an additional closure assumption. -/
def mapLineTraversalRaw
    (realization : ComponentRestrictionRealization source target components)
    {incoming top : source.incidence.Edge} {atom : source.incidence.Atom}
    (hincoming : incoming ∈ source.edgesInMoleculeComponents components)
    (hatom : atom ∈ source.atomsInMoleculeComponents components)
    (htop : top ∈ source.edgesInMoleculeComponents components)
    (walk : source.incidence.LineTraversal incoming atom top) :
    target.incidence.LineTraversal
      (realization.edgeEquiv ⟨incoming, hincoming⟩)
      (realization.atomEquiv ⟨atom, hatom⟩)
      (realization.edgeEquiv ⟨top, htop⟩) :=
  mapLineTraversalRawAux realization walk hincoming hatom htop

/-- Subtype-indexed wrapper for `mapLineTraversalRaw`. -/
def mapLineTraversal
    (realization : ComponentRestrictionRealization source target components)
    {incoming top : ComponentRestrictionEdge source components}
    {atom : ComponentRestrictionAtom source components}
    (walk : source.incidence.LineTraversal incoming.1 atom.1 top.1) :
    target.incidence.LineTraversal (realization.edgeEquiv incoming)
      (realization.atomEquiv atom) (realization.edgeEquiv top) :=
  realization.mapLineTraversalRaw incoming.2 atom.2 top.2 walk

/-- Mapping a traversal preserves its complete ordered edge list.  Applying
the inverse retained-edge equivalence to the target list recovers the source
list literally, including parallel edge identities. -/
theorem mapLineTraversalRaw_edges
    (realization : ComponentRestrictionRealization source target components)
    {incoming top : source.incidence.Edge} {atom : source.incidence.Atom}
    (hincoming : incoming ∈ source.edgesInMoleculeComponents components)
    (hatom : atom ∈ source.atomsInMoleculeComponents components)
    (htop : top ∈ source.edgesInMoleculeComponents components)
    (walk : source.incidence.LineTraversal incoming atom top) :
    (realization.mapLineTraversalRaw hincoming hatom htop walk).edges.map
        (fun edge => (realization.edgeEquiv.symm edge).1) =
      walk.edges := by
  induction walk with
  | finish serial => simp [mapLineTraversalRaw, mapLineTraversalRawAux]
  | step serial parentVia rest ih =>
      simp [mapLineTraversalRaw, mapLineTraversalRawAux]
      change (realization.mapLineTraversalRaw _ _ _ rest).edges.map
        (fun edge => (realization.edgeEquiv.symm edge).1) = rest.edges
      exact ih _ _ _

/-- Subtype-indexed edge-list form of `mapLineTraversalRaw_edges`. -/
theorem mapLineTraversal_edges
    (realization : ComponentRestrictionRealization source target components)
    {incoming top : ComponentRestrictionEdge source components}
    {atom : ComponentRestrictionAtom source components}
    (walk : source.incidence.LineTraversal incoming.1 atom.1 top.1) :
    (realization.mapLineTraversal walk).edges.map
        (fun edge => (realization.edgeEquiv.symm edge).1) =
      walk.edges :=
  realization.mapLineTraversalRaw_edges incoming.2 atom.2 top.2 walk

/-- Mapping a traversal preserves its complete ordered atom list. -/
theorem mapLineTraversalRaw_atoms
    (realization : ComponentRestrictionRealization source target components)
    {incoming top : source.incidence.Edge} {atom : source.incidence.Atom}
    (hincoming : incoming ∈ source.edgesInMoleculeComponents components)
    (hatom : atom ∈ source.atomsInMoleculeComponents components)
    (htop : top ∈ source.edgesInMoleculeComponents components)
    (walk : source.incidence.LineTraversal incoming atom top) :
    (realization.mapLineTraversalRaw hincoming hatom htop walk).atoms.map
        (fun targetAtom => (realization.atomEquiv.symm targetAtom).1) =
      walk.atoms := by
  induction walk with
  | finish serial => simp [mapLineTraversalRaw, mapLineTraversalRawAux]
  | step serial parentVia rest ih =>
      simp [mapLineTraversalRaw, mapLineTraversalRawAux]
      change (realization.mapLineTraversalRaw _ _ _ rest).atoms.map
        (fun targetAtom => (realization.atomEquiv.symm targetAtom).1) =
          rest.atoms
      exact ih _ _ _

/-- Subtype-indexed atom-list form of `mapLineTraversalRaw_atoms`. -/
theorem mapLineTraversal_atoms
    (realization : ComponentRestrictionRealization source target components)
    {incoming top : ComponentRestrictionEdge source components}
    {atom : ComponentRestrictionAtom source components}
    (walk : source.incidence.LineTraversal incoming.1 atom.1 top.1) :
    (realization.mapLineTraversal walk).atoms.map
        (fun targetAtom => (realization.atomEquiv.symm targetAtom).1) =
      walk.atoms :=
  realization.mapLineTraversalRaw_atoms incoming.2 atom.2 top.2 walk

/-- If a source traversal exhausts the exact edge fiber of a retained line,
its mapped traversal exhausts the exact target edge fiber.  Together with
`mapLineTraversal_edges` and `mapLineTraversal_atoms`, this is the explicit
line-path preservation law of the component restriction. -/
theorem mapLineTraversal_toFinset_eq_edgesOfLine
    (realization : ComponentRestrictionRealization source target components)
    (line : ComponentRestrictionLine source
      realization.sourceWellFormed.lineEndWellFormed components)
    {incoming top : ComponentRestrictionEdge source components}
    {atom : ComponentRestrictionAtom source components}
    (walk : source.incidence.LineTraversal incoming.1 atom.1 top.1)
    (hexact : walk.edges.toFinset = source.incidence.edgesOfLine line.1) :
    (realization.mapLineTraversal walk).edges.toFinset =
      target.incidence.edgesOfLine (realization.lineEquiv line) := by
  classical
  ext targetEdge
  let sourceEdge : ComponentRestrictionEdge source components :=
    realization.edgeEquiv.symm targetEdge
  let forgetSource : target.incidence.Edge → source.incidence.Edge :=
    fun edge => (realization.edgeEquiv.symm edge).1
  have hforgetInjective : Function.Injective forgetSource := by
    intro first second heq
    apply realization.edgeEquiv.symm.injective
    apply Subtype.ext
    exact heq
  have hmemWalk :
      targetEdge ∈ (realization.mapLineTraversal walk).edges ↔
        sourceEdge.1 ∈ walk.edges := by
    have hmap := realization.mapLineTraversal_edges walk
    have hinjective := List.mem_map_of_injective hforgetInjective
      (a := targetEdge) (l := (realization.mapLineTraversal walk).edges)
    change targetEdge ∈ (realization.mapLineTraversal walk).edges ↔
      forgetSource targetEdge ∈ walk.edges
    rw [← hmap]
    exact hinjective.symm
  have howner :
      target.incidence.lineOfEdge targetEdge = realization.lineEquiv line ↔
        source.incidence.lineOfEdge sourceEdge.1 = line.1 := by
    rw [← realization.edgeEquiv.apply_symm_apply targetEdge,
      realization.lineOfEdge_map]
    constructor
    · intro hline
      exact congrArg Subtype.val (realization.lineEquiv.injective hline)
    · intro hline
      apply congrArg realization.lineEquiv
      exact Subtype.ext hline
  simp only [List.mem_toFinset, target.incidence.mem_edgesOfLine,
    hmemWalk, howner]
  rw [← List.mem_toFinset, hexact,
    source.incidence.mem_edgesOfLine]

/-! ## Exact line fibers and endpoints -/

/-- Exact equivalence of the complete edge fibers owned by one retained line.
For an atom-free line both sides contain its unique empty end. -/
def edgeFiberEquiv
    (realization : ComponentRestrictionRealization source target components)
    (line : ComponentRestrictionLine source
      realization.sourceWellFormed.lineEndWellFormed components) :
    {edge : ComponentRestrictionEdge source components //
        source.incidence.lineOfEdge edge.1 = line.1} ≃
      {edge : target.incidence.Edge //
        target.incidence.lineOfEdge edge = realization.lineEquiv line} :=
  Equiv.subtypeEquiv realization.edgeEquiv (fun edge => by
    rw [realization.lineOfEdge_map]
    constructor
    · intro hsource
      apply congrArg realization.lineEquiv
      exact Subtype.ext hsource
    · intro htarget
      exact congrArg Subtype.val
        (realization.lineEquiv.injective htarget))

@[simp]
theorem edgeFiberEquiv_apply_val
    (realization : ComponentRestrictionRealization source target components)
    (line : ComponentRestrictionLine source
      realization.sourceWellFormed.lineEndWellFormed components)
    (edge : {edge : ComponentRestrictionEdge source components //
      source.incidence.lineOfEdge edge.1 = line.1}) :
    (realization.edgeFiberEquiv line edge).1 =
      realization.edgeEquiv edge.1 :=
  rfl

/-- The target bottom end is exactly the image of the retained source bottom
end, not merely an end with the same form. -/
theorem bottomEndOf_eq
    (realization : ComponentRestrictionRealization source target components)
    (line : ComponentRestrictionLine source
      realization.sourceWellFormed.lineEndWellFormed components) :
    realization.targetWellFormed.lineEndWellFormed.bottomEndOf
        (realization.lineEquiv line) =
      realization.bottomEndEquiv
        (line.bottomEnd realization.sourceWellFormed) :=
  realization.bottomEndOf_map line

/-- The target top end is exactly the image of the retained source top end. -/
theorem topEndOf_eq
    (realization : ComponentRestrictionRealization source target components)
    (line : ComponentRestrictionLine source
      realization.sourceWellFormed.lineEndWellFormed components) :
    realization.targetWellFormed.lineEndWellFormed.topEndOf
        (realization.lineEquiv line) =
      realization.topEndEquiv
        (line.topEnd realization.sourceWellFormed) :=
  realization.topEndOf_map line

/-- The exact source path alternative for every retained line. -/
theorem source_formsOrientedLinePath
    (realization : ComponentRestrictionRealization source target components)
    (line : ComponentRestrictionLine source
      realization.sourceWellFormed.lineEndWellFormed components) :
    source.incidence.FormsOrientedLinePath
      realization.sourceWellFormed.lineEndWellFormed line.1 :=
  realization.sourceWellFormed.formsOrientedLinePath line.1

/-- The independently certified exact target path alternative for the image
of every retained line.  The carrier-level identification with the mapped
source path is supplied by `edgeFiberEquiv`, `mapLineTraversal`, and
`mapLineTraversal_toFinset_eq_edgesOfLine`. -/
theorem target_formsOrientedLinePath
    (realization : ComponentRestrictionRealization source target components)
    (line : ComponentRestrictionLine source
      realization.sourceWellFormed.lineEndWellFormed components) :
    target.incidence.FormsOrientedLinePath
      realization.targetWellFormed.lineEndWellFormed
      (realization.lineEquiv line) :=
  realization.targetWellFormed.formsOrientedLinePath
    (realization.lineEquiv line)

/-! ## Source component ownership of target carriers -/

/-- The unique retained source edge of any target edge has a selected
complete-component owner. -/
theorem sourceComponentOf_targetEdge_mem
    (realization : ComponentRestrictionRealization source target components)
    (edge : target.incidence.Edge) :
    source.incidence.moleculeComponentOfEdge
        (realization.edgeEquiv.symm edge).1 ∈ components := by
  exact (source.mem_edgesInMoleculeComponents_iff components
    (realization.edgeEquiv.symm edge).1).mp
      (realization.edgeEquiv.symm edge).2

/-- The unique retained source line of any target line has a selected
complete-component owner. -/
theorem sourceComponentOf_targetLine_mem
    (realization : ComponentRestrictionRealization source target components)
    (line : target.incidence.Line) :
    source.incidence.moleculeComponentOfLine
        realization.sourceWellFormed.lineEndWellFormed
        (realization.lineEquiv.symm line).1 ∈ components := by
  exact (source.mem_linesInMoleculeComponents_iff
    realization.sourceWellFormed.lineEndWellFormed components
    (realization.lineEquiv.symm line).1).mp
      (realization.lineEquiv.symm line).2

/-- The source port underlying any target port lies on an edge in a selected
component. -/
theorem sourcePortEdgeComponentOf_targetPort_mem
    (realization : ComponentRestrictionRealization source target components)
    (port : target.incidence.Port) :
    source.incidence.moleculeComponentOfEdge
        (source.incidence.portEdge
          (realization.portEquiv.symm port).1) ∈ components := by
  exact (source.mem_portsInMoleculeComponents_iff components
    (realization.portEquiv.symm port).1).mp
      (realization.portEquiv.symm port).2

/-- The source atom underlying any target atom has a concrete incidence in a
selected component. -/
theorem sourceAtom_hasSelectedIncidence
    (realization : ComponentRestrictionRealization source target components)
    (atom : target.incidence.Atom) :
    source.AtomInMoleculeComponents components
      (realization.atomEquiv.symm atom).1 := by
  exact (source.mem_atomsInMoleculeComponents_iff components
    (realization.atomEquiv.symm atom).1).mp
      (realization.atomEquiv.symm atom).2

/-! ## Layer and initial-link consequences -/

/-- Root-line status is preserved and reflected exactly. -/
theorem isRootLine_iff
    (realization : ComponentRestrictionRealization source target components)
    (line : ComponentRestrictionLine source
      realization.sourceWellFormed.lineEndWellFormed components) :
    target.layers.IsRootLine (realization.lineEquiv line) ↔
      source.layers.IsRootLine line.1 := by
  unfold LayerData.IsRootLine
  rw [realization.finishLayer_map]
  exact FinishLayer.cast_eq_rootSentinel_iff realization.bounds_eq _

/-- Every target link is the exact image of a source link whose two endpoint
components are selected. -/
theorem targetLink_isInternal
    (realization : ComponentRestrictionRealization source target components)
    (targetLink : target.incidence.Link) :
    source.InitialLinkInternalToMoleculeComponents components
      (realization.linkEquiv.symm targetLink).1 := by
  let sourceLink := realization.linkEquiv.symm targetLink
  exact (source.mem_initialLinksInternalToMoleculeComponents_iff components
    sourceLink.1).mp sourceLink.2

/-- Exact unordered endpoint-pair transport for an internal source link. -/
theorem linkEnds_eq
    (realization : ComponentRestrictionRealization source target components)
    (link : ComponentRestrictionLink source components) :
    target.links.linkEnds (realization.linkEquiv link) =
      Sym2.map realization.bottomEndEquiv link.linkEnds :=
  realization.linkEnds_map link

end ComponentRestrictionRealization

end

end Boltzmann.Molecule
