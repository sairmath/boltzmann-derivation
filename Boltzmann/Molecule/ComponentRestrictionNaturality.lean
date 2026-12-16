module

public import Boltzmann.HardSphere.ExactPenrosePhysicalIsoTransport
public import Boltzmann.HardSphere.RootedPenroseCanonicalComponentRestrictions

/-!
# Naturality of canonical complete-component restrictions

Canonical complete-component restrictions use fresh `Fin` names for every
retained atom, edge, port, particle line, and internal initial link.  This
file proves that those names are presentation data: a physical labeled-
molecule isomorphism of ambient molecules induces a physical labeled-
molecule isomorphism of their canonical restrictions, provided the target
component finset is the exact image of the source component finset.

The construction transports all five retained carriers before applying the
canonical naming equivalences.  It preserves every primitive incidence
field, atom and line layers, unordered initial-link endpoints, and every
physical particle label.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace PhysicalLabeledMoleculeIso

variable {source target : LabeledMolecule}

private abbrev mappedComponents
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent) :
    Finset target.data.incidence.MoleculeComponent :=
  components.map iso.exactComponentEquiv.toEmbedding

/-! ## Transport of the retained ambient carriers -/

theorem edgeInMappedComponents_iff
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (edge : source.data.incidence.Edge) :
    target.data.EdgeInMoleculeComponents (mappedComponents iso components)
        (iso.dataIso.incidenceIso.edgeEquiv edge) ↔
      source.data.EdgeInMoleculeComponents components edge := by
  unfold MoleculeData.EdgeInMoleculeComponents
  rw [← iso.exactComponentEquiv_componentOfEdge edge]
  constructor
  · intro hmapped
    obtain ⟨component, hcomponent, heq⟩ := Finset.mem_map.mp hmapped
    have : component = source.data.incidence.moleculeComponentOfEdge edge :=
      iso.exactComponentEquiv.injective heq
    simpa [this] using hcomponent
  · intro hcomponent
    exact Finset.mem_map.mpr
      ⟨source.data.incidence.moleculeComponentOfEdge edge,
        hcomponent, rfl⟩

theorem atomInMappedComponents_iff
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (atom : source.data.incidence.Atom) :
    target.data.AtomInMoleculeComponents (mappedComponents iso components)
        (iso.dataIso.incidenceIso.atomEquiv atom) ↔
      source.data.AtomInMoleculeComponents components atom := by
  let raw := iso.dataIso.incidenceIso
  constructor
  · rintro ⟨targetEdge, side, hselected, hincidence⟩
    let sourceEdge := raw.edgeEquiv.symm targetEdge
    have htargetEdge : raw.edgeEquiv sourceEdge = targetEdge :=
      raw.edgeEquiv.apply_symm_apply targetEdge
    refine ⟨sourceEdge, side, ?_, ?_⟩
    · apply (iso.edgeInMappedComponents_iff components sourceEdge).mp
      rw [htargetEdge]
      exact hselected
    · apply (raw.edgeAtAtomOnSide_iff atom side sourceEdge).mp
      rw [htargetEdge]
      exact hincidence
  · rintro ⟨edge, side, hselected, hincidence⟩
    refine ⟨raw.edgeEquiv edge, side, ?_, ?_⟩
    · exact (iso.edgeInMappedComponents_iff components edge).mpr hselected
    · exact raw.edgeAtAtomOnSide hincidence

theorem portInMappedComponents_iff
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (port : source.data.incidence.Port) :
    target.data.PortInMoleculeComponents (mappedComponents iso components)
        (iso.dataIso.incidenceIso.portEquiv port) ↔
      source.data.PortInMoleculeComponents components port := by
  unfold MoleculeData.PortInMoleculeComponents
  rw [iso.dataIso.incidenceIso.portEdge_map]
  exact iso.edgeInMappedComponents_iff components
    (source.data.incidence.portEdge port)

theorem lineInMappedComponents_iff
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (line : source.data.incidence.Line) :
    target.data.LineInMoleculeComponents
        target.wellFormed.lineEndWellFormed (mappedComponents iso components)
        (iso.dataIso.incidenceIso.lineEquiv line) ↔
      source.data.LineInMoleculeComponents
        source.wellFormed.lineEndWellFormed components line := by
  let raw := iso.dataIso.incidenceIso
  have hEnds : raw.lineEndWellFormed source.wellFormed.lineEndWellFormed =
      target.wellFormed.lineEndWellFormed := Subsingleton.elim _ _
  unfold MoleculeData.LineInMoleculeComponents
  rw [← hEnds, ← raw.moleculeComponentEquiv_componentOfLine
    source.wellFormed.lineEndWellFormed line]
  constructor
  · intro hmapped
    obtain ⟨component, hcomponent, heq⟩ := Finset.mem_map.mp hmapped
    have : component = source.data.incidence.moleculeComponentOfLine
        source.wellFormed.lineEndWellFormed line :=
      iso.exactComponentEquiv.injective heq
    simpa [this] using hcomponent
  · intro hcomponent
    exact Finset.mem_map.mpr
      ⟨source.data.incidence.moleculeComponentOfLine
          source.wellFormed.lineEndWellFormed line,
        hcomponent, rfl⟩

theorem initialLinkInternalToMappedComponents_iff
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (link : source.data.incidence.Link) :
    target.data.InitialLinkInternalToMoleculeComponents
        (mappedComponents iso components)
        (iso.dataIso.incidenceIso.linkEquiv link) ↔
      source.data.InitialLinkInternalToMoleculeComponents components link := by
  let raw := iso.dataIso.incidenceIso
  constructor
  · intro hinternal sourceEnd hincident
    have htargetIncident :=
      (iso.dataIso.endIncident_iff link sourceEnd).mpr hincident
    have hselected := hinternal (raw.bottomEndEquiv sourceEnd) htargetIncident
    apply (iso.edgeInMappedComponents_iff components sourceEnd.1).mp
    simpa using hselected
  · intro hinternal targetEnd hincident
    let sourceEnd := raw.bottomEndEquiv.symm targetEnd
    have htargetEnd : raw.bottomEndEquiv sourceEnd = targetEnd :=
      raw.bottomEndEquiv.apply_symm_apply targetEnd
    rw [← htargetEnd] at hincident ⊢
    have hsourceIncident : source.data.links.EndIncident link sourceEnd :=
      (iso.dataIso.endIncident_iff link sourceEnd).mp
        hincident
    have hselected := hinternal sourceEnd hsourceIncident
    have hmapped :=
      (iso.edgeInMappedComponents_iff components sourceEnd.1).mpr hselected
    simpa only [RawIncidenceIso.coe_bottomEndEquiv] using hmapped

/-- Transport of retained ambient atoms before canonical `Fin` naming. -/
def retainedAtomEquiv
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent) :
    ComponentRestrictionAtom source.data components ≃
      ComponentRestrictionAtom target.data (mappedComponents iso components) :=
  Equiv.subtypeEquiv iso.dataIso.incidenceIso.atomEquiv fun atom => by
    rw [source.data.mem_atomsInMoleculeComponents_iff,
      target.data.mem_atomsInMoleculeComponents_iff]
    exact (iso.atomInMappedComponents_iff components atom).symm

/-- Transport of retained ambient edges before canonical `Fin` naming. -/
def retainedEdgeEquiv
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent) :
    ComponentRestrictionEdge source.data components ≃
      ComponentRestrictionEdge target.data (mappedComponents iso components) :=
  Equiv.subtypeEquiv iso.dataIso.incidenceIso.edgeEquiv fun edge => by
    rw [source.data.mem_edgesInMoleculeComponents_iff,
      target.data.mem_edgesInMoleculeComponents_iff]
    exact (iso.edgeInMappedComponents_iff components edge).symm

/-- Transport of retained ambient ports before canonical `Fin` naming. -/
def retainedPortEquiv
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent) :
    ComponentRestrictionPort source.data components ≃
      ComponentRestrictionPort target.data (mappedComponents iso components) :=
  Equiv.subtypeEquiv iso.dataIso.incidenceIso.portEquiv fun port => by
    rw [source.data.mem_portsInMoleculeComponents_iff,
      target.data.mem_portsInMoleculeComponents_iff]
    exact (iso.portInMappedComponents_iff components port).symm

/-- Transport of retained ambient lines before canonical `Fin` naming. -/
def retainedLineEquiv
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent) :
    ComponentRestrictionLine source.data
        source.wellFormed.lineEndWellFormed components ≃
      ComponentRestrictionLine target.data
        target.wellFormed.lineEndWellFormed (mappedComponents iso components) :=
  Equiv.subtypeEquiv iso.dataIso.incidenceIso.lineEquiv fun line => by
    rw [source.data.mem_linesInMoleculeComponents_iff,
      target.data.mem_linesInMoleculeComponents_iff]
    exact (iso.lineInMappedComponents_iff components line).symm

/-- Transport of retained ambient bottom ends. -/
def retainedBottomEndEquiv
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent) :
    ComponentRestrictionBottomEnd source.data components ≃
      ComponentRestrictionBottomEnd target.data
        (mappedComponents iso components) :=
  Equiv.subtypeEquiv iso.dataIso.incidenceIso.bottomEndEquiv fun endEdge => by
    rw [RawIncidenceIso.coe_bottomEndEquiv]
    exact (iso.edgeInMappedComponents_iff components endEdge.1).symm

/-- Transport of retained ambient initial links before canonical naming. -/
def retainedLinkEquiv
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent) :
    ComponentRestrictionLink source.data components ≃
      ComponentRestrictionLink target.data (mappedComponents iso components) :=
  Equiv.subtypeEquiv iso.dataIso.incidenceIso.linkEquiv fun link => by
    rw [source.data.mem_initialLinksInternalToMoleculeComponents_iff,
      target.data.mem_initialLinksInternalToMoleculeComponents_iff]
    exact
      (iso.initialLinkInternalToMappedComponents_iff components link).symm

@[simp]
theorem retainedAtomEquiv_val
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (atom : ComponentRestrictionAtom source.data components) :
    (iso.retainedAtomEquiv components atom).1 =
      iso.dataIso.incidenceIso.atomEquiv atom.1 :=
  rfl

@[simp]
theorem retainedEdgeEquiv_val
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (edge : ComponentRestrictionEdge source.data components) :
    (iso.retainedEdgeEquiv components edge).1 =
      iso.dataIso.incidenceIso.edgeEquiv edge.1 :=
  rfl

@[simp]
theorem retainedPortEquiv_val
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (port : ComponentRestrictionPort source.data components) :
    (iso.retainedPortEquiv components port).1 =
      iso.dataIso.incidenceIso.portEquiv port.1 :=
  rfl

@[simp]
theorem retainedLineEquiv_val
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (line : ComponentRestrictionLine source.data
      source.wellFormed.lineEndWellFormed components) :
    (iso.retainedLineEquiv components line).1 =
      iso.dataIso.incidenceIso.lineEquiv line.1 :=
  rfl

@[simp]
theorem retainedBottomEndEquiv_val
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (endEdge : ComponentRestrictionBottomEnd source.data components) :
    (iso.retainedBottomEndEquiv components endEdge).1 =
      iso.dataIso.incidenceIso.bottomEndEquiv endEdge.1 :=
  rfl

@[simp]
theorem retainedLinkEquiv_val
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (link : ComponentRestrictionLink source.data components) :
    (iso.retainedLinkEquiv components link).1 =
      iso.dataIso.incidenceIso.linkEquiv link.1 :=
  rfl

@[simp]
theorem retainedPortEquiv_edge
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (port : ComponentRestrictionPort source.data components) :
    (iso.retainedPortEquiv components port).edge =
      iso.retainedEdgeEquiv components port.edge := by
  apply Subtype.ext
  exact iso.dataIso.incidenceIso.portEdge_map port.1

@[simp]
theorem retainedPortEquiv_atom
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (port : ComponentRestrictionPort source.data components) :
    (iso.retainedPortEquiv components port).atom =
      iso.retainedAtomEquiv components port.atom := by
  apply Subtype.ext
  exact iso.dataIso.incidenceIso.portAtom_map port.1

@[simp]
theorem retainedEdgeEquiv_line
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (edge : ComponentRestrictionEdge source.data components) :
    (iso.retainedEdgeEquiv components edge).line target.wellFormed =
      iso.retainedLineEquiv components (edge.line source.wellFormed) := by
  apply Subtype.ext
  exact iso.dataIso.incidenceIso.lineOfEdge_map edge.1

@[simp]
theorem retainedLinkEquiv_linkEnds
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (link : ComponentRestrictionLink source.data components) :
    (iso.retainedLinkEquiv components link).linkEnds =
      Sym2.map (iso.retainedBottomEndEquiv components) link.linkEnds := by
  apply Sym2.map.injective Subtype.val_injective
  rw [ComponentRestrictionLink.linkEnds_map_val]
  change target.data.links.linkEnds
      (iso.dataIso.incidenceIso.linkEquiv link.1) = _
  rw [iso.dataIso.linkEnds_map]
  calc
    Sym2.map iso.dataIso.incidenceIso.bottomEndEquiv
        (source.data.links.linkEnds link.1) =
        Sym2.map iso.dataIso.incidenceIso.bottomEndEquiv
          (Sym2.map Subtype.val link.linkEnds) := by
      exact congrArg (Sym2.map iso.dataIso.incidenceIso.bottomEndEquiv)
        (ComponentRestrictionLink.linkEnds_map_val link).symm
    _ = Sym2.map Subtype.val
          (Sym2.map (iso.retainedBottomEndEquiv components)
            link.linkEnds) := by
      induction link.linkEnds using Sym2.inductionOn with
      | _ first second => rfl

/-! ## Canonically named carrier equivalences -/

/-- Canonical restricted atoms commute with the ambient isomorphism. -/
def componentRestrictionAtomEquiv
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent) :
    (componentRestrictionIncidence source.data source.wellFormed
        components).Atom ≃
      (componentRestrictionIncidence target.data target.wellFormed
        (mappedComponents iso components)).Atom :=
  (componentRestrictionAtomNaming source.data components).symm |>.trans
    ((iso.retainedAtomEquiv components).trans
      (componentRestrictionAtomNaming target.data
        (mappedComponents iso components)))

/-- Canonical restricted edges commute with the ambient isomorphism. -/
def componentRestrictionEdgeEquiv
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent) :
    (componentRestrictionIncidence source.data source.wellFormed
        components).Edge ≃
      (componentRestrictionIncidence target.data target.wellFormed
        (mappedComponents iso components)).Edge :=
  (componentRestrictionEdgeNaming source.data components).symm |>.trans
    ((iso.retainedEdgeEquiv components).trans
      (componentRestrictionEdgeNaming target.data
        (mappedComponents iso components)))

/-- Canonical restricted ports commute with the ambient isomorphism. -/
def componentRestrictionPortEquiv
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent) :
    (componentRestrictionIncidence source.data source.wellFormed
        components).Port ≃
      (componentRestrictionIncidence target.data target.wellFormed
        (mappedComponents iso components)).Port :=
  (componentRestrictionPortNaming source.data components).symm |>.trans
    ((iso.retainedPortEquiv components).trans
      (componentRestrictionPortNaming target.data
        (mappedComponents iso components)))

/-- Canonical restricted lines commute with the ambient isomorphism. -/
def componentRestrictionLineEquiv
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent) :
    (componentRestrictionIncidence source.data source.wellFormed
        components).Line ≃
      (componentRestrictionIncidence target.data target.wellFormed
        (mappedComponents iso components)).Line :=
  (componentRestrictionLineNaming source.data source.wellFormed
      components).symm |>.trans
    ((iso.retainedLineEquiv components).trans
      (componentRestrictionLineNaming target.data target.wellFormed
        (mappedComponents iso components)))

/-- Canonical restricted internal links commute with the ambient
isomorphism. -/
def componentRestrictionLinkEquiv
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent) :
    (componentRestrictionIncidence source.data source.wellFormed
        components).Link ≃
      (componentRestrictionIncidence target.data target.wellFormed
        (mappedComponents iso components)).Link :=
  (componentRestrictionLinkNaming source.data components).symm |>.trans
    ((iso.retainedLinkEquiv components).trans
      (componentRestrictionLinkNaming target.data
        (mappedComponents iso components)))

@[simp]
theorem componentRestrictionAtomEquiv_naming
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (atom : ComponentRestrictionAtom source.data components) :
    iso.componentRestrictionAtomEquiv components
        (componentRestrictionAtomNaming source.data components atom) =
      componentRestrictionAtomNaming target.data
        (mappedComponents iso components)
        (iso.retainedAtomEquiv components atom) := by
  change componentRestrictionAtomNaming target.data
      (mappedComponents iso components)
      (iso.retainedAtomEquiv components
        ((componentRestrictionAtomNaming source.data components).symm
          (componentRestrictionAtomNaming source.data components atom))) = _
  rw [Equiv.symm_apply_apply]

@[simp]
theorem componentRestrictionEdgeEquiv_naming
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (edge : ComponentRestrictionEdge source.data components) :
    iso.componentRestrictionEdgeEquiv components
        (componentRestrictionEdgeNaming source.data components edge) =
      componentRestrictionEdgeNaming target.data
        (mappedComponents iso components)
        (iso.retainedEdgeEquiv components edge) := by
  change componentRestrictionEdgeNaming target.data
      (mappedComponents iso components)
      (iso.retainedEdgeEquiv components
        ((componentRestrictionEdgeNaming source.data components).symm
          (componentRestrictionEdgeNaming source.data components edge))) = _
  rw [Equiv.symm_apply_apply]

@[simp]
theorem componentRestrictionPortEquiv_naming
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (port : ComponentRestrictionPort source.data components) :
    iso.componentRestrictionPortEquiv components
        (componentRestrictionPortNaming source.data components port) =
      componentRestrictionPortNaming target.data
        (mappedComponents iso components)
        (iso.retainedPortEquiv components port) := by
  change componentRestrictionPortNaming target.data
      (mappedComponents iso components)
      (iso.retainedPortEquiv components
        ((componentRestrictionPortNaming source.data components).symm
          (componentRestrictionPortNaming source.data components port))) = _
  rw [Equiv.symm_apply_apply]

@[simp]
theorem componentRestrictionLineEquiv_naming
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (line : ComponentRestrictionLine source.data
      source.wellFormed.lineEndWellFormed components) :
    iso.componentRestrictionLineEquiv components
        (componentRestrictionLineNaming source.data source.wellFormed
          components line) =
      componentRestrictionLineNaming target.data target.wellFormed
        (mappedComponents iso components)
        (iso.retainedLineEquiv components line) := by
  change componentRestrictionLineNaming target.data target.wellFormed
      (mappedComponents iso components)
      (iso.retainedLineEquiv components
        ((componentRestrictionLineNaming source.data source.wellFormed
          components).symm
          (componentRestrictionLineNaming source.data source.wellFormed
            components line))) = _
  rw [Equiv.symm_apply_apply]

@[simp]
theorem componentRestrictionLinkEquiv_naming
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (link : ComponentRestrictionLink source.data components) :
    iso.componentRestrictionLinkEquiv components
        (componentRestrictionLinkNaming source.data components link) =
      componentRestrictionLinkNaming target.data
        (mappedComponents iso components)
        (iso.retainedLinkEquiv components link) := by
  change componentRestrictionLinkNaming target.data
      (mappedComponents iso components)
      (iso.retainedLinkEquiv components
        ((componentRestrictionLinkNaming source.data components).symm
          (componentRestrictionLinkNaming source.data components link))) = _
  rw [Equiv.symm_apply_apply]

/-! ## Incidence and molecule-data naturality -/

/-- Exact raw-incidence isomorphism between the two canonically named
complete-component restrictions. -/
def componentRestrictionIncidenceIso
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent) :
    RawIncidenceIso
      (componentRestrictionIncidence source.data source.wellFormed components)
      (componentRestrictionIncidence target.data target.wellFormed
        (mappedComponents iso components)) where
  atomEquiv := iso.componentRestrictionAtomEquiv components
  edgeEquiv := iso.componentRestrictionEdgeEquiv components
  portEquiv := iso.componentRestrictionPortEquiv components
  lineEquiv := iso.componentRestrictionLineEquiv components
  linkEquiv := iso.componentRestrictionLinkEquiv components
  atomKind_map atom := by
    let retained :=
      (componentRestrictionAtomNaming source.data components).symm atom
    rw [← (componentRestrictionAtomNaming source.data components
      ).apply_symm_apply atom,
      iso.componentRestrictionAtomEquiv_naming,
      ComponentRestrictionConstruction.atomKind_naming,
      ComponentRestrictionConstruction.atomKind_naming]
    exact iso.dataIso.incidenceIso.atomKind_map retained.1
  edgeForm_map edge := by
    let retained :=
      (componentRestrictionEdgeNaming source.data components).symm edge
    rw [← (componentRestrictionEdgeNaming source.data components
      ).apply_symm_apply edge,
      iso.componentRestrictionEdgeEquiv_naming,
      ComponentRestrictionConstruction.edgeForm_naming,
      ComponentRestrictionConstruction.edgeForm_naming]
    exact iso.dataIso.incidenceIso.edgeForm_map retained.1
  portEdge_map port := by
    let retained :=
      (componentRestrictionPortNaming source.data components).symm port
    rw [← (componentRestrictionPortNaming source.data components
      ).apply_symm_apply port,
      iso.componentRestrictionPortEquiv_naming,
      ComponentRestrictionConstruction.portEdge_naming,
      ComponentRestrictionConstruction.portEdge_naming,
      iso.componentRestrictionEdgeEquiv_naming,
      iso.retainedPortEquiv_edge]
  portAtom_map port := by
    let retained :=
      (componentRestrictionPortNaming source.data components).symm port
    rw [← (componentRestrictionPortNaming source.data components
      ).apply_symm_apply port,
      iso.componentRestrictionPortEquiv_naming,
      ComponentRestrictionConstruction.portAtom_naming,
      ComponentRestrictionConstruction.portAtom_naming,
      iso.componentRestrictionAtomEquiv_naming,
      iso.retainedPortEquiv_atom]
  portSide_map port := by
    let retained :=
      (componentRestrictionPortNaming source.data components).symm port
    rw [← (componentRestrictionPortNaming source.data components
      ).apply_symm_apply port,
      iso.componentRestrictionPortEquiv_naming,
      ComponentRestrictionConstruction.portSide_naming,
      ComponentRestrictionConstruction.portSide_naming]
    exact iso.dataIso.incidenceIso.portSide_map retained.1
  lineOfEdge_map edge := by
    let retained :=
      (componentRestrictionEdgeNaming source.data components).symm edge
    rw [← (componentRestrictionEdgeNaming source.data components
      ).apply_symm_apply edge,
      iso.componentRestrictionEdgeEquiv_naming,
      ComponentRestrictionConstruction.lineOfEdge_naming,
      ComponentRestrictionConstruction.lineOfEdge_naming,
      iso.componentRestrictionLineEquiv_naming,
      iso.retainedEdgeEquiv_line]

@[simp]
theorem componentRestrictionIncidenceIso_bottomEndEquiv_naming
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (endEdge : ComponentRestrictionBottomEnd source.data components) :
    (iso.componentRestrictionIncidenceIso components).bottomEndEquiv
        (ComponentRestrictionConstruction.bottomEndNaming
          source.wellFormed components endEdge) =
      ComponentRestrictionConstruction.bottomEndNaming
        target.wellFormed (mappedComponents iso components)
        (iso.retainedBottomEndEquiv components endEdge) := by
  apply Subtype.ext
  rw [RawIncidenceIso.coe_bottomEndEquiv]
  change iso.componentRestrictionEdgeEquiv components
      (ComponentRestrictionConstruction.bottomEndNaming
        source.wellFormed components endEdge).1 = _
  rw [
    ComponentRestrictionConstruction.bottomEndNaming_edge,
    ComponentRestrictionConstruction.bottomEndNaming_edge,
    iso.componentRestrictionEdgeEquiv_naming]
  apply congrArg
    (componentRestrictionEdgeNaming target.data
      (mappedComponents iso components))
  apply Subtype.ext
  rfl

/-- Exact molecule-data isomorphism between canonical restrictions.  The
layer bounds and every stored initial-link endpoint pair are transported,
not reconstructed extensionally. -/
def componentRestrictionDataIso
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent) :
    MoleculeDataIso
      (componentRestrictionData source.data source.wellFormed components)
      (componentRestrictionData target.data target.wellFormed
        (mappedComponents iso components)) where
  incidenceIso := iso.componentRestrictionIncidenceIso components
  bounds_eq := iso.dataIso.bounds_eq
  atomLayer_map atom := by
    change AtomId
      (source.data.atomsInMoleculeComponents components).card at atom
    let retained :=
      (componentRestrictionAtomNaming source.data components).symm atom
    have hsourceName :
        componentRestrictionAtomNaming source.data components retained =
          atom :=
      (componentRestrictionAtomNaming source.data components
        ).apply_symm_apply atom
    have htargetName :
        (iso.componentRestrictionIncidenceIso components).atomEquiv atom =
          componentRestrictionAtomNaming target.data
            (mappedComponents iso components)
            (iso.retainedAtomEquiv components retained) := by
      rw [← hsourceName]
      exact iso.componentRestrictionAtomEquiv_naming components retained
    change
      ((componentRestrictionLayers target.data target.wellFormed
        (mappedComponents iso components)).atomLayer
          ((iso.componentRestrictionIncidenceIso components).atomEquiv
            atom)).1 =
        ((componentRestrictionLayers source.data source.wellFormed
          components).atomLayer atom).1
    rw [htargetName, ← hsourceName]
    simp only [componentRestrictionLayers, Equiv.symm_apply_apply,
      iso.retainedAtomEquiv_val]
    exact iso.dataIso.atomLayer_map retained.1
  startLayer_map line := by
    change LineId
      (source.data.linesInMoleculeComponents
        source.wellFormed.lineEndWellFormed components).card at line
    let retained :=
      (componentRestrictionLineNaming source.data source.wellFormed
        components).symm line
    have hsourceName :
        componentRestrictionLineNaming source.data source.wellFormed
            components retained = line :=
      (componentRestrictionLineNaming source.data source.wellFormed
        components).apply_symm_apply line
    have htargetName :
        (iso.componentRestrictionIncidenceIso components).lineEquiv line =
          componentRestrictionLineNaming target.data target.wellFormed
            (mappedComponents iso components)
            (iso.retainedLineEquiv components retained) := by
      rw [← hsourceName]
      exact iso.componentRestrictionLineEquiv_naming components retained
    change
      ((componentRestrictionLayers target.data target.wellFormed
        (mappedComponents iso components)).startLayer
          ((iso.componentRestrictionIncidenceIso components).lineEquiv
            line)).1 =
        ((componentRestrictionLayers source.data source.wellFormed
          components).startLayer line).1
    rw [htargetName, ← hsourceName]
    simp only [componentRestrictionLayers, Equiv.symm_apply_apply,
      iso.retainedLineEquiv_val]
    exact iso.dataIso.startLayer_map retained.1
  finishLayer_map line := by
    change LineId
      (source.data.linesInMoleculeComponents
        source.wellFormed.lineEndWellFormed components).card at line
    let retained :=
      (componentRestrictionLineNaming source.data source.wellFormed
        components).symm line
    have hsourceName :
        componentRestrictionLineNaming source.data source.wellFormed
            components retained = line :=
      (componentRestrictionLineNaming source.data source.wellFormed
        components).apply_symm_apply line
    have htargetName :
        (iso.componentRestrictionIncidenceIso components).lineEquiv line =
          componentRestrictionLineNaming target.data target.wellFormed
            (mappedComponents iso components)
            (iso.retainedLineEquiv components retained) := by
      rw [← hsourceName]
      exact iso.componentRestrictionLineEquiv_naming components retained
    change
      FinishLayer.exactCode
          ((componentRestrictionLayers target.data target.wellFormed
            (mappedComponents iso components)).finishLayer
              ((iso.componentRestrictionIncidenceIso components).lineEquiv
                line)) =
        FinishLayer.exactCode
          ((componentRestrictionLayers source.data source.wellFormed
            components).finishLayer line)
    rw [htargetName, ← hsourceName]
    simp only [componentRestrictionLayers, Equiv.symm_apply_apply,
      iso.retainedLineEquiv_val]
    exact iso.dataIso.finishLayer_map retained.1
  linkEnds_map link := by
    change LinkId
      (source.data.initialLinksInternalToMoleculeComponents
        components).card at link
    let retained :=
      (componentRestrictionLinkNaming source.data components).symm link
    have hsourceName :
        componentRestrictionLinkNaming source.data components retained =
          link :=
      (componentRestrictionLinkNaming source.data components
        ).apply_symm_apply link
    have htargetName :
        (iso.componentRestrictionIncidenceIso components).linkEquiv link =
          componentRestrictionLinkNaming target.data
            (mappedComponents iso components)
            (iso.retainedLinkEquiv components retained) := by
      rw [← hsourceName]
      exact iso.componentRestrictionLinkEquiv_naming components retained
    change
      (componentRestrictionLinks target.data target.wellFormed
          (mappedComponents iso components)).linkEnds
            ((iso.componentRestrictionIncidenceIso components).linkEquiv
              link) =
        Sym2.map
          (iso.componentRestrictionIncidenceIso components).bottomEndEquiv
          ((componentRestrictionLinks source.data source.wellFormed
            components).linkEnds link)
    rw [htargetName, ← hsourceName]
    simp only [componentRestrictionLinks, Equiv.symm_apply_apply]
    rw [iso.retainedLinkEquiv_linkEnds]
    induction retained.linkEnds using Sym2.inductionOn with
    | _ first second =>
        simp only [Sym2.map_mk]
        rw [iso.componentRestrictionIncidenceIso_bottomEndEquiv_naming,
          iso.componentRestrictionIncidenceIso_bottomEndEquiv_naming]

/-! ## Physical-label naturality -/

/-- Canonical restriction is natural under a physical labeled-molecule
isomorphism.  The target restriction uses the literal image of the selected
source complete components. -/
def canonicalComponentRestrictionPhysicalIso
    (iso : PhysicalLabeledMoleculeIso source target)
    (components : Finset source.data.incidence.MoleculeComponent) :
    PhysicalLabeledMoleculeIso
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        source components)
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        target (components.map iso.exactComponentEquiv.toEmbedding)) where
  dataIso := iso.componentRestrictionDataIso components
  label_map line := by
    change LineId
      (source.data.linesInMoleculeComponents
        source.wellFormed.lineEndWellFormed components).card at line
    let retained :=
      (componentRestrictionLineNaming source.data source.wellFormed
        components).symm line
    have hsourceName :
        componentRestrictionLineNaming source.data source.wellFormed
            components retained = line :=
      (componentRestrictionLineNaming source.data source.wellFormed
        components).apply_symm_apply line
    have htargetName :
        (iso.componentRestrictionDataIso components).incidenceIso.lineEquiv
            line =
          componentRestrictionLineNaming target.data target.wellFormed
            (mappedComponents iso components)
            (iso.retainedLineEquiv components retained) := by
      change (iso.componentRestrictionIncidenceIso components).lineEquiv
          line = _
      rw [← hsourceName]
      exact iso.componentRestrictionLineEquiv_naming components retained
    change
      ComponentRestrictionConstruction.componentRestrictionLabeling
          target (mappedComponents iso components)
          ((iso.componentRestrictionDataIso components).incidenceIso.lineEquiv
            line) =
        ComponentRestrictionConstruction.componentRestrictionLabeling
          source components line
    rw [htargetName, ← hsourceName]
    rw [
      ComponentRestrictionConstruction.componentRestrictionLabeling_naming,
      ComponentRestrictionConstruction.componentRestrictionLabeling_naming,
      iso.retainedLineEquiv_val]
    exact iso.label_map retained.1

/-- Explicit-target form of canonical restriction naturality.  This wrapper
accepts the component-finset equality produced by downstream partition
naturality theorems. -/
def canonicalComponentRestrictionPhysicalIsoOfMapEq
    (iso : PhysicalLabeledMoleculeIso source target)
    (sourceComponents : Finset source.data.incidence.MoleculeComponent)
    (targetComponents : Finset target.data.incidence.MoleculeComponent)
    (hcomponents :
      sourceComponents.map iso.exactComponentEquiv.toEmbedding =
        targetComponents) :
    PhysicalLabeledMoleculeIso
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        source sourceComponents)
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        target targetComponents) := by
  rw [← hcomponents]
  exact iso.canonicalComponentRestrictionPhysicalIso sourceComponents

end PhysicalLabeledMoleculeIso

end


end Boltzmann.Molecule
