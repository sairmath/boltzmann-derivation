module

public import Boltzmann.Molecule.LayerCutMolecule
public import Boltzmann.Molecule.Isomorphism
public import Boltzmann.Molecule.InitialLinkEndpointIsomorphism

/-!
# Literal carrier naturality for actual temporal cuts

Source: Definition 3.1, printed pages 25--26, and the native inverse to
the layer gluing in (5.88), pages 57--58, arXiv:2408.07818v3.
All maps below restrict the supplied molecule-data isomorphism to the
actual retained atom, port, edge, occurring-line and initial-link carriers.
Synthetic empty edges follow the actual occurring lines with no layer atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeDataIso.Section5LayerCut

noncomputable section

variable {source target : MoleculeData} (iso : MoleculeDataIso source target)
  (sourceLayer : AtomLayer source.layers.bounds) (targetLayer : AtomLayer target.layers.bounds)
  (sameLayer : sourceLayer.1 = targetLayer.1)

include sameLayer

theorem atomLayer_eq_iff (atom : source.incidence.Atom) :
    target.layers.atomLayer (iso.incidenceIso.atomEquiv atom) = targetLayer ↔
      source.layers.atomLayer atom = sourceLayer := by
  constructor
  · intro equal
    apply Subtype.ext
    exact (iso.atomLayer_map atom).symm.trans
      ((congrArg (fun layer : AtomLayer target.layers.bounds => layer.1) equal).trans sameLayer.symm)
  · intro equal
    apply Subtype.ext
    exact (iso.atomLayer_map atom).trans
      ((congrArg (fun layer : AtomLayer source.layers.bounds => layer.1) equal).trans sameLayer)

theorem atom_mem_iff (atom : source.incidence.Atom) :
    iso.incidenceIso.atomEquiv atom ∈ target.layers.atomsAt targetLayer ↔
      atom ∈ source.layers.atomsAt sourceLayer := by
  rw [target.layers.mem_atomsAt, source.layers.mem_atomsAt]
  exact atomLayer_eq_iff iso sourceLayer targetLayer sameLayer atom

theorem portLayer_eq_iff (port : source.incidence.Port) :
    target.layers.atomLayer (target.incidence.portAtom (iso.incidenceIso.portEquiv port)) = targetLayer ↔
      source.layers.atomLayer (source.incidence.portAtom port) = sourceLayer := by
  rw [iso.incidenceIso.portAtom_map]
  exact atomLayer_eq_iff iso sourceLayer targetLayer sameLayer _

theorem lineOccursAt_iff (line : source.incidence.Line) :
    target.layers.LineOccursAt (iso.incidenceIso.lineEquiv line) targetLayer ↔
      source.layers.LineOccursAt line sourceLayer := by
  have cast_eq : AtomLayer.cast iso.bounds_eq sourceLayer = targetLayer := Subtype.ext ((AtomLayer.val_cast iso.bounds_eq sourceLayer).trans sameLayer)
  rw [← cast_eq]
  exact iso.lineOccursAt_iff line sourceLayer

theorem lineCrossesAt_iff (line : source.incidence.Line) :
    target.layers.LineCrossesAt (iso.incidenceIso.lineEquiv line) targetLayer ↔
      source.layers.LineCrossesAt line sourceLayer := by
  have cast_eq : AtomLayer.cast iso.bounds_eq sourceLayer = targetLayer := Subtype.ext ((AtomLayer.val_cast iso.bounds_eq sourceLayer).trans sameLayer)
  rw [← cast_eq]
  exact iso.lineCrossesAt_iff line sourceLayer

theorem lineIntersects_iff (line : source.incidence.Line) :
    target.incidence.LineIntersectsAtomSet (target.layers.atomsAt targetLayer)
        (iso.incidenceIso.lineEquiv line) ↔
      source.incidence.LineIntersectsAtomSet (source.layers.atomsAt sourceLayer) line := by
  constructor
  · rintro ⟨atom, member, onLine⟩
    obtain ⟨original, rfl⟩ := iso.incidenceIso.atomEquiv.surjective atom
    exact ⟨original, (atom_mem_iff iso sourceLayer targetLayer sameLayer original).mp member,
      (iso.incidenceIso.atomOnLine_iff original line).mp onLine⟩
  · rintro ⟨atom, member, onLine⟩
    exact ⟨iso.incidenceIso.atomEquiv atom,
      (atom_mem_iff iso sourceLayer targetLayer sameLayer atom).mpr member,
      iso.incidenceIso.atomOnLine onLine⟩

theorem inducedEmpty_iff (line : source.incidence.Line) :
    target.IsInducedEmptyLineAt targetLayer (iso.incidenceIso.lineEquiv line) ↔
      source.IsInducedEmptyLineAt sourceLayer line := by
  rw [MoleculeData.isInducedEmptyLineAt_iff, MoleculeData.isInducedEmptyLineAt_iff,
    target.layers.mem_linesOccurringAt, source.layers.mem_linesOccurringAt,
    lineOccursAt_iff iso sourceLayer targetLayer sameLayer,
    lineIntersects_iff iso sourceLayer targetLayer sameLayer]

theorem edgeMeets_iff (edge : source.incidence.Edge) :
    EdgeMeetsAtomSubmolecule target (target.layers.atomsAt targetLayer)
        (iso.incidenceIso.edgeEquiv edge) ↔
      EdgeMeetsAtomSubmolecule source (source.layers.atomsAt sourceLayer) edge := by
  constructor
  · rintro ⟨port, edgeEq, member⟩
    obtain ⟨original, rfl⟩ := iso.incidenceIso.portEquiv.surjective port
    rw [iso.incidenceIso.portEdge_map] at edgeEq
    rw [iso.incidenceIso.portAtom_map] at member
    exact ⟨original, iso.incidenceIso.edgeEquiv.injective edgeEq,
      (atom_mem_iff iso sourceLayer targetLayer sameLayer _).mp member⟩
  · rintro ⟨port, edgeEq, member⟩
    refine ⟨iso.incidenceIso.portEquiv port, ?_, ?_⟩
    · rw [iso.incidenceIso.portEdge_map, edgeEq]
    · rw [iso.incidenceIso.portAtom_map]
      exact (atom_mem_iff iso sourceLayer targetLayer sameLayer _).mpr member

/-- Literal retained atoms, mapped by the original atom equivalence. -/
def atomEquiv :
    {atom : source.incidence.Atom // atom ∈ source.layers.atomsAt sourceLayer} ≃
      {atom : target.incidence.Atom // atom ∈ target.layers.atomsAt targetLayer} :=
  iso.incidenceIso.atomEquiv.subtypeEquiv
    (fun atom => (atom_mem_iff iso sourceLayer targetLayer sameLayer atom).symm)

/-- Literal retained ports, mapped by the original port equivalence. -/
def portEquiv : source.LayerPort sourceLayer ≃ target.LayerPort targetLayer :=
  iso.incidenceIso.portEquiv.subtypeEquiv
    (fun port => (portLayer_eq_iff iso sourceLayer targetLayer sameLayer port).symm)

/-- All occurring particle lines, including the atom-free ones. -/
def lineEquiv : source.ExactLayerLine sourceLayer ≃ target.ExactLayerLine targetLayer :=
  iso.incidenceIso.lineEquiv.subtypeEquiv (fun line => by
    rw [source.layers.mem_linesOccurringAt, target.layers.mem_linesOccurringAt]
    exact (lineOccursAt_iff iso sourceLayer targetLayer sameLayer line).symm)

/-- The original retained incident edges, not a cardinality replacement. -/
def incidentEdgeEquiv : source.LayerIncidentEdge sourceLayer ≃ target.LayerIncidentEdge targetLayer :=
  iso.incidenceIso.edgeEquiv.subtypeEquiv
    (fun edge => (edgeMeets_iff iso sourceLayer targetLayer sameLayer edge).symm)

/-- The synthetic empty-edge slot follows its actual underlying line. -/
def emptyEdgeEquiv : source.LayerEmptyEdge sourceLayer ≃ target.LayerEmptyEdge targetLayer :=
  iso.incidenceIso.lineEquiv.subtypeEquiv
    (fun line => (inducedEmpty_iff iso sourceLayer targetLayer sameLayer line).symm)

/-- The full two-branch native cut edge equivalence. -/
def edgeEquiv : source.LayerCutEdge sourceLayer ≃ target.LayerCutEdge targetLayer :=
  Equiv.sumCongr (incidentEdgeEquiv iso sourceLayer targetLayer sameLayer)
    (emptyEdgeEquiv iso sourceLayer targetLayer sameLayer)

/-- All original initial links at layer one, and the actual empty carrier
at every later layer, are transported by the original link equivalence. -/
def linkEquiv : source.LayerCutInitialLink sourceLayer ≃ target.LayerCutInitialLink targetLayer :=
  iso.incidenceIso.linkEquiv.subtypeEquiv (fun _ => by rw [sameLayer])

omit sameLayer in
theorem port_mem_edge_iff (edge : source.incidence.Edge) (port : source.incidence.Port) :
    iso.incidenceIso.portEquiv port ∈ target.incidence.portsOfEdge (iso.incidenceIso.edgeEquiv edge) ↔
      port ∈ source.incidence.portsOfEdge edge := by
  rw [target.incidence.mem_portsOfEdge, source.incidence.mem_portsOfEdge,
    iso.incidenceIso.portEdge_map, Equiv.apply_eq_iff_eq]

/-- The complete ordinary-submolecule form specification is transported,
including inherited fixed/free ends. No fullness is needed for naturality. -/
theorem inducedEdgeForm_map (edge : source.incidence.Edge) (form : EdgeForm)
    (specified : AtomSubmoleculeInducedEdgeForm source (source.layers.atomsAt sourceLayer) edge form) :
    AtomSubmoleculeInducedEdgeForm target (target.layers.atomsAt targetLayer)
      (iso.incidenceIso.edgeEquiv edge) form := by
  cases specified with
  | internalBond internal =>
      apply AtomSubmoleculeInducedEdgeForm.internalBond
      refine ⟨(iso.incidenceIso.edgeForm_map edge).trans internal.1, ?_⟩
      intro port onEdge
      obtain ⟨original, rfl⟩ := iso.incidenceIso.portEquiv.surjective port
      rw [iso.incidenceIso.portAtom_map]
      exact (atom_mem_iff iso sourceLayer targetLayer sameLayer _).mpr
        (internal.2 original ((port_mem_edge_iff iso edge original).mp onEdge))
  | crossingBond crossing =>
      apply AtomSubmoleculeInducedEdgeForm.crossingBond
      refine ⟨(iso.incidenceIso.edgeForm_map edge).trans crossing.1, ?_, ?_⟩
      · obtain ⟨port, onEdge, retained⟩ := crossing.2.1
        refine ⟨iso.incidenceIso.portEquiv port,
          (port_mem_edge_iff iso edge port).mpr onEdge, ?_⟩
        rw [iso.incidenceIso.portAtom_map]
        exact (atom_mem_iff iso sourceLayer targetLayer sameLayer _).mpr retained
      · obtain ⟨port, onEdge, omitted⟩ := crossing.2.2
        refine ⟨iso.incidenceIso.portEquiv port,
          (port_mem_edge_iff iso edge port).mpr onEdge, ?_⟩
        rw [iso.incidenceIso.portAtom_map]
        exact fun retained => omitted
          ((atom_mem_iff iso sourceLayer targetLayer sameLayer _).mp retained)
  | inheritedEnd notBond meets =>
      rw [← iso.incidenceIso.edgeForm_map edge]
      exact AtomSubmoleculeInducedEdgeForm.inheritedEnd
        (by simpa only [iso.incidenceIso.edgeForm_map] using notBond)
        ((edgeMeets_iff iso sourceLayer targetLayer sameLayer edge).mpr meets)

/-- Retained edge forms are determined by the original specification and
therefore commute with the actual edge restriction. -/
theorem incidentEdgeForm_map (edge : source.LayerIncidentEdge sourceLayer) :
    target.layerIncidentEdgeForm targetLayer
        (incidentEdgeEquiv iso sourceLayer targetLayer sameLayer edge) =
      source.layerIncidentEdgeForm sourceLayer edge := by
  apply (target.layerIncidentEdgeForm_eq_iff targetLayer _ _).mpr
  exact inducedEdgeForm_map iso sourceLayer targetLayer sameLayer edge.1 _
    (source.layerIncidentEdgeForm_spec sourceLayer edge)

/-- Both genuine branches of the complete native edge carrier retain form. -/
theorem edgeForm_map (edge : source.LayerCutEdge sourceLayer) :
    target.layerCutEdgeForm targetLayer (edgeEquiv iso sourceLayer targetLayer sameLayer edge) =
      source.layerCutEdgeForm sourceLayer edge := by
  cases edge with
  | inl retained => exact incidentEdgeForm_map iso sourceLayer targetLayer sameLayer retained
  | inr empty => rfl

variable (sourceWF : source.WellFormed) (targetWF : target.WellFormed)

def rawAtomEquiv (_sourceWF : source.WellFormed) (_targetWF : target.WellFormed) :
    Identity .atom (Fintype.card {atom : source.incidence.Atom // atom ∈ source.layers.atomsAt sourceLayer}) ≃
      Identity .atom (Fintype.card {atom : target.incidence.Atom // atom ∈ target.layers.atomsAt targetLayer}) :=
  (source.layerCutAtomEquivIdentity sourceLayer).symm.trans
    ((atomEquiv iso sourceLayer targetLayer sameLayer).trans (target.layerCutAtomEquivIdentity targetLayer))

def rawPortEquiv (_sourceWF : source.WellFormed) (_targetWF : target.WellFormed) :
    Identity .port (Fintype.card (source.LayerPort sourceLayer)) ≃
      Identity .port (Fintype.card (target.LayerPort targetLayer)) :=
  (source.layerCutPortEquivIdentity sourceLayer).symm.trans
    ((portEquiv iso sourceLayer targetLayer sameLayer).trans (target.layerCutPortEquivIdentity targetLayer))

def rawEdgeEquiv (_sourceWF : source.WellFormed) (_targetWF : target.WellFormed) :
    Identity .edge (Fintype.card (source.LayerCutEdge sourceLayer)) ≃
      Identity .edge (Fintype.card (target.LayerCutEdge targetLayer)) :=
  (source.layerCutEdgeEquivIdentity sourceLayer).symm.trans
    ((edgeEquiv iso sourceLayer targetLayer sameLayer).trans (target.layerCutEdgeEquivIdentity targetLayer))

def rawLineEquiv (_sourceWF : source.WellFormed) (_targetWF : target.WellFormed) :
    Identity .line (Fintype.card (source.ExactLayerLine sourceLayer)) ≃
      Identity .line (Fintype.card (target.ExactLayerLine targetLayer)) :=
  (source.layerCutLineEquivIdentity sourceLayer).symm.trans
    ((lineEquiv iso sourceLayer targetLayer sameLayer).trans (target.layerCutLineEquivIdentity targetLayer))

def rawLinkEquiv (_sourceWF : source.WellFormed) (_targetWF : target.WellFormed) :
    Identity .link (source.layerCutInitialLinkCount sourceLayer) ≃
      Identity .link (target.layerCutInitialLinkCount targetLayer) :=
  (source.layerCutInitialLinkEquivIdentity sourceLayer).symm.trans
    ((linkEquiv iso sourceLayer targetLayer sameLayer).trans (target.layerCutInitialLinkEquivIdentity targetLayer))

/-- Every mapped raw cut line decodes to its original ambient line image. -/
theorem rawLineEquiv_naming (line : source.ExactLayerLine sourceLayer) :
    rawLineEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
        (source.layerCutLineEquivIdentity sourceLayer line) =
      target.layerCutLineEquivIdentity targetLayer (lineEquiv iso sourceLayer targetLayer sameLayer line) := by
  change target.layerCutLineEquivIdentity targetLayer
    (lineEquiv iso sourceLayer targetLayer sameLayer
      ((source.layerCutLineEquivIdentity sourceLayer).symm
        (source.layerCutLineEquivIdentity sourceLayer line))) = _
  rw [Equiv.symm_apply_apply]

theorem rawAtomEquiv_naming
    (atom : {atom : source.incidence.Atom // atom ∈ source.layers.atomsAt sourceLayer}) :
    rawAtomEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
        (source.layerCutAtomEquivIdentity sourceLayer atom) =
      target.layerCutAtomEquivIdentity targetLayer (atomEquiv iso sourceLayer targetLayer sameLayer atom) := by
  change target.layerCutAtomEquivIdentity targetLayer
    (atomEquiv iso sourceLayer targetLayer sameLayer
      ((source.layerCutAtomEquivIdentity sourceLayer).symm
        (source.layerCutAtomEquivIdentity sourceLayer atom))) = _
  rw [Equiv.symm_apply_apply]

theorem rawPortEquiv_naming (port : source.LayerPort sourceLayer) :
    rawPortEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
        (source.layerCutPortEquivIdentity sourceLayer port) =
      target.layerCutPortEquivIdentity targetLayer (portEquiv iso sourceLayer targetLayer sameLayer port) := by
  change target.layerCutPortEquivIdentity targetLayer
    (portEquiv iso sourceLayer targetLayer sameLayer
      ((source.layerCutPortEquivIdentity sourceLayer).symm
        (source.layerCutPortEquivIdentity sourceLayer port))) = _
  rw [Equiv.symm_apply_apply]

theorem rawEdgeEquiv_naming (edge : source.LayerCutEdge sourceLayer) :
    rawEdgeEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
        (source.layerCutEdgeEquivIdentity sourceLayer edge) =
      target.layerCutEdgeEquivIdentity targetLayer (edgeEquiv iso sourceLayer targetLayer sameLayer edge) := by
  change target.layerCutEdgeEquivIdentity targetLayer
    (edgeEquiv iso sourceLayer targetLayer sameLayer
      ((source.layerCutEdgeEquivIdentity sourceLayer).symm
        (source.layerCutEdgeEquivIdentity sourceLayer edge))) = _
  rw [Equiv.symm_apply_apply]

theorem rawLinkEquiv_naming (link : source.LayerCutInitialLink sourceLayer) :
    rawLinkEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
        (source.layerCutInitialLinkEquivIdentity sourceLayer link) =
      target.layerCutInitialLinkEquivIdentity targetLayer
        (linkEquiv iso sourceLayer targetLayer sameLayer link) := by
  change target.layerCutInitialLinkEquivIdentity targetLayer
    (linkEquiv iso sourceLayer targetLayer sameLayer
      ((source.layerCutInitialLinkEquivIdentity sourceLayer).symm
        (source.layerCutInitialLinkEquivIdentity sourceLayer link))) = _
  rw [Equiv.symm_apply_apply]

/-- Decoding the actual mapped cut line gives the original ambient line
map, independently of either finite implementation naming. -/
theorem rawLineEquiv_decode
    (line : (source.layerCutMoleculeData sourceWF sourceLayer).incidence.Line) :
    ((target.layerCutLineEquivIdentity targetLayer).symm
      (rawLineEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF line)).1 =
      iso.incidenceIso.lineEquiv ((source.layerCutLineEquivIdentity sourceLayer).symm line).1 := by
  obtain ⟨original, rfl⟩ := (source.layerCutLineEquivIdentity sourceLayer).surjective line
  rw [rawLineEquiv_naming, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- All six raw fields commute under these exact five native carrier maps. -/
def rawIso : RawIncidenceIso (source.layerCutMoleculeData sourceWF sourceLayer).incidence
    (target.layerCutMoleculeData targetWF targetLayer).incidence where
  atomEquiv := rawAtomEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
  portEquiv := rawPortEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
  edgeEquiv := rawEdgeEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
  lineEquiv := rawLineEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
  linkEquiv := rawLinkEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
  atomKind_map atom := by
    obtain ⟨original, rfl⟩ := (source.layerCutAtomEquivIdentity sourceLayer).surjective atom
    change target.incidence.atomKind
      ((target.layerCutAtomEquivIdentity targetLayer).symm
        (rawAtomEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
          (source.layerCutAtomEquivIdentity sourceLayer original))).1 =
      source.incidence.atomKind
        ((source.layerCutAtomEquivIdentity sourceLayer).symm
          (source.layerCutAtomEquivIdentity sourceLayer original)).1
    rw [rawAtomEquiv_naming, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact iso.incidenceIso.atomKind_map original.1
  edgeForm_map edge := by
    obtain ⟨original, rfl⟩ := (source.layerCutEdgeEquivIdentity sourceLayer).surjective edge
    change target.layerCutEdgeForm targetLayer
      ((target.layerCutEdgeEquivIdentity targetLayer).symm
        (rawEdgeEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
          (source.layerCutEdgeEquivIdentity sourceLayer original))) =
      source.layerCutEdgeForm sourceLayer
        ((source.layerCutEdgeEquivIdentity sourceLayer).symm
          (source.layerCutEdgeEquivIdentity sourceLayer original))
    rw [rawEdgeEquiv_naming, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact edgeForm_map iso sourceLayer targetLayer sameLayer original
  portEdge_map port := by
    obtain ⟨original, rfl⟩ := (source.layerCutPortEquivIdentity sourceLayer).surjective port
    change target.layerCutEdgeEquivIdentity targetLayer
      (target.layerPortCutEdge targetLayer
        ((target.layerCutPortEquivIdentity targetLayer).symm
          (rawPortEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
            (source.layerCutPortEquivIdentity sourceLayer original)))) =
      rawEdgeEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
        (source.layerCutEdgeEquivIdentity sourceLayer
          (source.layerPortCutEdge sourceLayer
            ((source.layerCutPortEquivIdentity sourceLayer).symm
              (source.layerCutPortEquivIdentity sourceLayer original))))
    rw [rawPortEquiv_naming, Equiv.symm_apply_apply, Equiv.symm_apply_apply, rawEdgeEquiv_naming]
    apply congrArg (target.layerCutEdgeEquivIdentity targetLayer)
    apply congrArg Sum.inl
    exact Subtype.ext (iso.incidenceIso.portEdge_map original.1)
  portAtom_map port := by
    obtain ⟨original, rfl⟩ := (source.layerCutPortEquivIdentity sourceLayer).surjective port
    change target.layerCutAtomEquivIdentity targetLayer
      (target.layerPortAtom targetLayer
        ((target.layerCutPortEquivIdentity targetLayer).symm
          (rawPortEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
            (source.layerCutPortEquivIdentity sourceLayer original)))) =
      rawAtomEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
        (source.layerCutAtomEquivIdentity sourceLayer
          (source.layerPortAtom sourceLayer
            ((source.layerCutPortEquivIdentity sourceLayer).symm
              (source.layerCutPortEquivIdentity sourceLayer original))))
    rw [rawPortEquiv_naming, Equiv.symm_apply_apply, Equiv.symm_apply_apply, rawAtomEquiv_naming]
    apply congrArg (target.layerCutAtomEquivIdentity targetLayer)
    exact Subtype.ext (iso.incidenceIso.portAtom_map original.1)
  portSide_map port := by
    obtain ⟨original, rfl⟩ := (source.layerCutPortEquivIdentity sourceLayer).surjective port
    change target.incidence.portSide
      ((target.layerCutPortEquivIdentity targetLayer).symm
        (rawPortEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
          (source.layerCutPortEquivIdentity sourceLayer original))).1 =
      source.incidence.portSide
        ((source.layerCutPortEquivIdentity sourceLayer).symm
          (source.layerCutPortEquivIdentity sourceLayer original)).1
    rw [rawPortEquiv_naming, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact iso.incidenceIso.portSide_map original.1
  lineOfEdge_map edge := by
    obtain ⟨original, rfl⟩ := (source.layerCutEdgeEquivIdentity sourceLayer).surjective edge
    change target.layerCutLineEquivIdentity targetLayer
      (target.layerCutEdgeLine targetWF targetLayer
        ((target.layerCutEdgeEquivIdentity targetLayer).symm
          (rawEdgeEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
            (source.layerCutEdgeEquivIdentity sourceLayer original)))) =
      rawLineEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
        (source.layerCutLineEquivIdentity sourceLayer
          (source.layerCutEdgeLine sourceWF sourceLayer
            ((source.layerCutEdgeEquivIdentity sourceLayer).symm
              (source.layerCutEdgeEquivIdentity sourceLayer original))))
    rw [rawEdgeEquiv_naming, Equiv.symm_apply_apply, Equiv.symm_apply_apply, rawLineEquiv_naming]
    apply congrArg (target.layerCutLineEquivIdentity targetLayer)
    apply Subtype.ext
    cases original with
    | inl retained => exact iso.incidenceIso.lineOfEdge_map retained.1
    | inr empty => rfl

/-- Actual unordered initial-link pairs commute after restriction; no
ordering, multiplicity or endpoint information is forgotten. -/
theorem initialLinkLinePair_map (link : source.LayerCutInitialLink sourceLayer) :
    target.layerCutInitialLinkLinePair targetWF targetLayer
        (linkEquiv iso sourceLayer targetLayer sameLayer link) =
      Sym2.map (lineEquiv iso sourceLayer targetLayer sameLayer)
        (source.layerCutInitialLinkLinePair sourceWF sourceLayer link) := by
  apply Sym2.map.injective (fun a b equal => Subtype.ext equal)
    (f := (Subtype.val : target.ExactLayerLine targetLayer → target.incidence.Line))
  rw [target.layerCutInitialLinkLinePair_forget, Sym2.map_map]
  change target.links.linkLines targetWF.lineEndWellFormed (iso.incidenceIso.linkEquiv link.1) =
    Sym2.map (iso.incidenceIso.lineEquiv ∘ (Subtype.val : source.ExactLayerLine sourceLayer → _))
      (source.layerCutInitialLinkLinePair sourceWF sourceLayer link)
  rw [← Sym2.map_map, source.layerCutInitialLinkLinePair_forget]
  exact (iso.incidenceIso.linkEnds_map_iff_linkLines_map source.links target.links
    sourceWF.lineEndWellFormed targetWF.lineEndWellFormed link.1).mp (iso.linkEnds_map link.1)

/-- The original source isomorphism restricts to a COMPLETE native cut
isomorphism, including the physical/root finish constructor and every
initial-link bottom-end pair. -/
def dataIso : MoleculeDataIso (source.layerCutMoleculeData sourceWF sourceLayer)
    (target.layerCutMoleculeData targetWF targetLayer) where
  incidenceIso := rawIso iso sourceLayer targetLayer sameLayer sourceWF targetWF
  bounds_eq := by
    change source.layerCutBounds sourceLayer = target.layerCutBounds targetLayer
    unfold MoleculeData.layerCutBounds
    congr 1
  atomLayer_map _ := sameLayer.symm
  startLayer_map _ := sameLayer.symm
  finishLayer_map line := by
    obtain ⟨original, rfl⟩ := (source.layerCutLineEquivIdentity sourceLayer).surjective line
    change FinishLayer.exactCode
      ((target.layerCutLayerData targetWF targetLayer (target.layerCutInitialLinkCount targetLayer)).finishLayer
        (rawLineEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
          (source.layerCutLineEquivIdentity sourceLayer original))) =
      FinishLayer.exactCode
        ((source.layerCutLayerData sourceWF sourceLayer (source.layerCutInitialLinkCount sourceLayer)).finishLayer
          (source.layerCutLineEquivIdentity sourceLayer original))
    rw [rawLineEquiv_naming, target.layerCutLayerData_finishLayer_naming,
      source.layerCutLayerData_finishLayer_naming]
    change FinishLayer.exactCode
      (if target.layers.LineCrossesAt (iso.incidenceIso.lineEquiv original.1) targetLayer then
        FinishLayer.rootSentinel else FinishLayer.physical (target.layerCutSoleLayer targetLayer)) = _
    have crosses := lineCrossesAt_iff iso sourceLayer targetLayer sameLayer original.1
    by_cases sourceCrosses : source.layers.LineCrossesAt original.1 sourceLayer
    · simp only [ite_eq_left sourceCrosses, ite_eq_left (crosses.mpr sourceCrosses)]
      rfl
    · simp only [ite_eq_right sourceCrosses, ite_eq_right (fun h => sourceCrosses (crosses.mp h))]
      exact congrArg some sameLayer.symm
  linkEnds_map link := by
    apply ((rawIso iso sourceLayer targetLayer sameLayer sourceWF targetWF).linkEnds_map_iff_linkLines_map
      (source.layerCutMoleculeData sourceWF sourceLayer).links
      (target.layerCutMoleculeData targetWF targetLayer).links
      (source.layerCutMoleculeData_wellFormed sourceWF sourceLayer).lineEndWellFormed
      (target.layerCutMoleculeData_wellFormed targetWF targetLayer).lineEndWellFormed link).mpr
    obtain ⟨original, rfl⟩ := (source.layerCutInitialLinkEquivIdentity sourceLayer).surjective link
    change (target.layerCutInitialLinkData targetWF targetLayer).linkLines _
      (rawLinkEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF
        (source.layerCutInitialLinkEquivIdentity sourceLayer original)) =
      Sym2.map (rawLineEquiv iso sourceLayer targetLayer sameLayer sourceWF targetWF)
        ((source.layerCutInitialLinkData sourceWF sourceLayer).linkLines _
          (source.layerCutInitialLinkEquivIdentity sourceLayer original))
    rw [rawLinkEquiv_naming]
    rw [target.layerCutInitialLinkData_linkLines_naming,
      source.layerCutInitialLinkData_linkLines_naming,
      initialLinkLinePair_map iso sourceLayer targetLayer sameLayer sourceWF targetWF,
      Sym2.map_map, Sym2.map_map]
    apply congrArg (fun f => Sym2.map f
      (source.layerCutInitialLinkLinePair sourceWF sourceLayer original))
    funext occurring
    exact (rawLineEquiv_naming iso sourceLayer targetLayer sameLayer sourceWF targetWF occurring).symm

/-- The complete data map retains the actual occurring-line restriction. -/
theorem dataIso_line_naming (line : source.ExactLayerLine sourceLayer) :
    (dataIso iso sourceLayer targetLayer sameLayer sourceWF targetWF).incidenceIso.lineEquiv
        (source.layerCutLineEquivIdentity sourceLayer line) =
      target.layerCutLineEquivIdentity targetLayer (lineEquiv iso sourceLayer targetLayer sameLayer line) :=
  rawLineEquiv_naming iso sourceLayer targetLayer sameLayer sourceWF targetWF line

end
end Boltzmann.Molecule.MoleculeDataIso.Section5LayerCut
