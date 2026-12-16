module

public import Boltzmann.Molecule.Section5LayerCutNaturality

/-!
# Isomorphic actual layer cuts from a layer-local carrier correspondence

Locked source: arXiv:2408.07818v3, Definition 3.1 (printed pages 25--26) and
the temporal layer cuts used after (5.88) (printed pages 57--58).

`Section5LayerCutNaturality` restricts a whole `MoleculeDataIso` to the
actual cut `layerCutMoleculeData` of one layer. Its construction reads only
the literal carriers of that layer:
* the atoms of `Mk` and their ports;
* the retained incident edges and the synthetic empty edges;
* the occurring lines;
* the initial links at layer one.

It also reads their incidence, edge forms, line owners, the crossing status
of each occurring line, and the initial-link line pairs.

`LayerCutCorrespondence` records exactly these data and laws for two layers
of two molecules, without any global isomorphism. `dataIso` builds the
complete `MoleculeDataIso` between the two actual layer cuts by the same
construction. The consumer is Section 15, Case 1 (printed page 178): a layer
of `M<ℓ` and the same layer of `M` have isomorphic actual cuts, although
`M<ℓ` is not isomorphic to `M`.

Nonclaims: nothing is said about any other layer, about the whole molecules,
or about physical labels.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeLowerPrefix

open Boltzmann.Molecule

noncomputable section

/-- A layer-local carrier correspondence: equivalences of the literal carriers
of one layer of `source` and one layer of `target` with the same number,
commuting with every field read by the actual layer cut. -/
structure LayerCutCorrespondence (source target : MoleculeData)
    (sourceWF : source.WellFormed) (targetWF : target.WellFormed)
    (sourceLayer : AtomLayer source.layers.bounds)
    (targetLayer : AtomLayer target.layers.bounds) where
  sameLayer : sourceLayer.1 = targetLayer.1
  atomEquiv : {atom : source.incidence.Atom // atom ∈ source.layers.atomsAt sourceLayer} ≃
    {atom : target.incidence.Atom // atom ∈ target.layers.atomsAt targetLayer}
  portEquiv : source.LayerPort sourceLayer ≃ target.LayerPort targetLayer
  lineEquiv : source.ExactLayerLine sourceLayer ≃ target.ExactLayerLine targetLayer
  incidentEdgeEquiv : source.LayerIncidentEdge sourceLayer ≃ target.LayerIncidentEdge targetLayer
  emptyEdgeEquiv : source.LayerEmptyEdge sourceLayer ≃ target.LayerEmptyEdge targetLayer
  linkEquiv : source.LayerCutInitialLink sourceLayer ≃ target.LayerCutInitialLink targetLayer
  atomKind_map : ∀ atom,
    target.incidence.atomKind (atomEquiv atom).1 = source.incidence.atomKind atom.1
  incidentEdgeForm_map : ∀ edge,
    target.layerIncidentEdgeForm targetLayer (incidentEdgeEquiv edge) =
      source.layerIncidentEdgeForm sourceLayer edge
  portEdge_map : ∀ port,
    target.incidence.portEdge (portEquiv port).1 =
      (incidentEdgeEquiv ⟨source.incidence.portEdge port.1,
        ⟨port.1, rfl, (source.layers.mem_atomsAt sourceLayer _).mpr port.2⟩⟩).1
  portAtom_map : ∀ port,
    target.incidence.portAtom (portEquiv port).1 = (atomEquiv (source.layerPortAtom sourceLayer port)).1
  portSide_map : ∀ port,
    target.incidence.portSide (portEquiv port).1 = source.incidence.portSide port.1
  incidentLine_map : ∀ edge,
    target.incidence.lineOfEdge (incidentEdgeEquiv edge).1 =
      (lineEquiv (source.layerIncidentEdgeLine sourceWF sourceLayer edge)).1
  emptyLine_map : ∀ edge, (emptyEdgeEquiv edge).1 = (lineEquiv ⟨edge.1, edge.2.1⟩).1
  crosses_iff : ∀ line,
    target.layers.LineCrossesAt (lineEquiv line).1 targetLayer ↔
      source.layers.LineCrossesAt line.1 sourceLayer
  linkLinePair_map : ∀ link,
    target.layerCutInitialLinkLinePair targetWF targetLayer (linkEquiv link) =
      Sym2.map lineEquiv (source.layerCutInitialLinkLinePair sourceWF sourceLayer link)

namespace LayerCutCorrespondence

variable {source target : MoleculeData} {sourceWF : source.WellFormed}
  {targetWF : target.WellFormed} {sourceLayer : AtomLayer source.layers.bounds}
  {targetLayer : AtomLayer target.layers.bounds}
  (corr : LayerCutCorrespondence source target sourceWF targetWF sourceLayer targetLayer)

/-- The complete two-branch edge equivalence. -/
def edgeEquiv : source.LayerCutEdge sourceLayer ≃ target.LayerCutEdge targetLayer :=
  Equiv.sumCongr corr.incidentEdgeEquiv corr.emptyEdgeEquiv

theorem edgeForm_map (edge : source.LayerCutEdge sourceLayer) :
    target.layerCutEdgeForm targetLayer (corr.edgeEquiv edge) =
      source.layerCutEdgeForm sourceLayer edge := by
  cases edge with
  | inl retained => exact corr.incidentEdgeForm_map retained
  | inr empty => rfl

theorem portCutEdge_map (port : source.LayerPort sourceLayer) :
    target.layerPortCutEdge targetLayer (corr.portEquiv port) =
      corr.edgeEquiv (source.layerPortCutEdge sourceLayer port) := by
  change Sum.inl _ = Sum.inl _
  apply congrArg Sum.inl
  exact Subtype.ext (corr.portEdge_map port)

theorem layerPortAtom_map (port : source.LayerPort sourceLayer) :
    target.layerPortAtom targetLayer (corr.portEquiv port) =
      corr.atomEquiv (source.layerPortAtom sourceLayer port) :=
  Subtype.ext (corr.portAtom_map port)

theorem edgeLine_map (edge : source.LayerCutEdge sourceLayer) :
    target.layerCutEdgeLine targetWF targetLayer (corr.edgeEquiv edge) =
      corr.lineEquiv (source.layerCutEdgeLine sourceWF sourceLayer edge) := by
  apply Subtype.ext
  cases edge with
  | inl retained => exact corr.incidentLine_map retained
  | inr empty => exact corr.emptyLine_map empty

/-! ## Raw cut carriers -/

def rawAtomEquiv :
    Identity .atom (Fintype.card {atom : source.incidence.Atom // atom ∈ source.layers.atomsAt sourceLayer}) ≃
      Identity .atom (Fintype.card {atom : target.incidence.Atom // atom ∈ target.layers.atomsAt targetLayer}) :=
  (source.layerCutAtomEquivIdentity sourceLayer).symm.trans
    (corr.atomEquiv.trans (target.layerCutAtomEquivIdentity targetLayer))

def rawPortEquiv :
    Identity .port (Fintype.card (source.LayerPort sourceLayer)) ≃
      Identity .port (Fintype.card (target.LayerPort targetLayer)) :=
  (source.layerCutPortEquivIdentity sourceLayer).symm.trans
    (corr.portEquiv.trans (target.layerCutPortEquivIdentity targetLayer))

def rawEdgeEquiv :
    Identity .edge (Fintype.card (source.LayerCutEdge sourceLayer)) ≃
      Identity .edge (Fintype.card (target.LayerCutEdge targetLayer)) :=
  (source.layerCutEdgeEquivIdentity sourceLayer).symm.trans
    (corr.edgeEquiv.trans (target.layerCutEdgeEquivIdentity targetLayer))

def rawLineEquiv :
    Identity .line (Fintype.card (source.ExactLayerLine sourceLayer)) ≃
      Identity .line (Fintype.card (target.ExactLayerLine targetLayer)) :=
  (source.layerCutLineEquivIdentity sourceLayer).symm.trans
    (corr.lineEquiv.trans (target.layerCutLineEquivIdentity targetLayer))

def rawLinkEquiv :
    Identity .link (source.layerCutInitialLinkCount sourceLayer) ≃
      Identity .link (target.layerCutInitialLinkCount targetLayer) :=
  (source.layerCutInitialLinkEquivIdentity sourceLayer).symm.trans
    (corr.linkEquiv.trans (target.layerCutInitialLinkEquivIdentity targetLayer))

theorem rawAtomEquiv_naming
    (atom : {atom : source.incidence.Atom // atom ∈ source.layers.atomsAt sourceLayer}) :
    corr.rawAtomEquiv (source.layerCutAtomEquivIdentity sourceLayer atom) =
      target.layerCutAtomEquivIdentity targetLayer (corr.atomEquiv atom) := by
  unfold rawAtomEquiv
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem rawPortEquiv_naming (port : source.LayerPort sourceLayer) :
    corr.rawPortEquiv (source.layerCutPortEquivIdentity sourceLayer port) =
      target.layerCutPortEquivIdentity targetLayer (corr.portEquiv port) := by
  unfold rawPortEquiv
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem rawEdgeEquiv_naming (edge : source.LayerCutEdge sourceLayer) :
    corr.rawEdgeEquiv (source.layerCutEdgeEquivIdentity sourceLayer edge) =
      target.layerCutEdgeEquivIdentity targetLayer (corr.edgeEquiv edge) := by
  unfold rawEdgeEquiv
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem rawLineEquiv_naming (line : source.ExactLayerLine sourceLayer) :
    corr.rawLineEquiv (source.layerCutLineEquivIdentity sourceLayer line) =
      target.layerCutLineEquivIdentity targetLayer (corr.lineEquiv line) := by
  unfold rawLineEquiv
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem rawLinkEquiv_naming (link : source.LayerCutInitialLink sourceLayer) :
    corr.rawLinkEquiv (source.layerCutInitialLinkEquivIdentity sourceLayer link) =
      target.layerCutInitialLinkEquivIdentity targetLayer (corr.linkEquiv link) := by
  unfold rawLinkEquiv
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- All six raw incidence fields of the two actual cuts commute. -/
def rawIso : RawIncidenceIso (source.layerCutMoleculeData sourceWF sourceLayer).incidence
    (target.layerCutMoleculeData targetWF targetLayer).incidence where
  atomEquiv := corr.rawAtomEquiv
  portEquiv := corr.rawPortEquiv
  edgeEquiv := corr.rawEdgeEquiv
  lineEquiv := corr.rawLineEquiv
  linkEquiv := corr.rawLinkEquiv
  atomKind_map atom := by
    obtain ⟨original, rfl⟩ := (source.layerCutAtomEquivIdentity sourceLayer).surjective atom
    change target.incidence.atomKind
      ((target.layerCutAtomEquivIdentity targetLayer).symm
        (corr.rawAtomEquiv (source.layerCutAtomEquivIdentity sourceLayer original))).1 =
      source.incidence.atomKind
        ((source.layerCutAtomEquivIdentity sourceLayer).symm
          (source.layerCutAtomEquivIdentity sourceLayer original)).1
    rw [rawAtomEquiv_naming, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact corr.atomKind_map original
  edgeForm_map edge := by
    obtain ⟨original, rfl⟩ := (source.layerCutEdgeEquivIdentity sourceLayer).surjective edge
    change target.layerCutEdgeForm targetLayer
      ((target.layerCutEdgeEquivIdentity targetLayer).symm
        (corr.rawEdgeEquiv (source.layerCutEdgeEquivIdentity sourceLayer original))) =
      source.layerCutEdgeForm sourceLayer
        ((source.layerCutEdgeEquivIdentity sourceLayer).symm
          (source.layerCutEdgeEquivIdentity sourceLayer original))
    rw [rawEdgeEquiv_naming, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact corr.edgeForm_map original
  portEdge_map port := by
    obtain ⟨original, rfl⟩ := (source.layerCutPortEquivIdentity sourceLayer).surjective port
    change target.layerCutEdgeEquivIdentity targetLayer
      (target.layerPortCutEdge targetLayer
        ((target.layerCutPortEquivIdentity targetLayer).symm
          (corr.rawPortEquiv (source.layerCutPortEquivIdentity sourceLayer original)))) =
      corr.rawEdgeEquiv
        (source.layerCutEdgeEquivIdentity sourceLayer
          (source.layerPortCutEdge sourceLayer
            ((source.layerCutPortEquivIdentity sourceLayer).symm
              (source.layerCutPortEquivIdentity sourceLayer original))))
    rw [rawPortEquiv_naming, Equiv.symm_apply_apply, Equiv.symm_apply_apply, rawEdgeEquiv_naming,
      portCutEdge_map]
  portAtom_map port := by
    obtain ⟨original, rfl⟩ := (source.layerCutPortEquivIdentity sourceLayer).surjective port
    change target.layerCutAtomEquivIdentity targetLayer
      (target.layerPortAtom targetLayer
        ((target.layerCutPortEquivIdentity targetLayer).symm
          (corr.rawPortEquiv (source.layerCutPortEquivIdentity sourceLayer original)))) =
      corr.rawAtomEquiv
        (source.layerCutAtomEquivIdentity sourceLayer
          (source.layerPortAtom sourceLayer
            ((source.layerCutPortEquivIdentity sourceLayer).symm
              (source.layerCutPortEquivIdentity sourceLayer original))))
    rw [rawPortEquiv_naming, Equiv.symm_apply_apply, Equiv.symm_apply_apply, rawAtomEquiv_naming,
      layerPortAtom_map]
  portSide_map port := by
    obtain ⟨original, rfl⟩ := (source.layerCutPortEquivIdentity sourceLayer).surjective port
    change target.incidence.portSide
      ((target.layerCutPortEquivIdentity targetLayer).symm
        (corr.rawPortEquiv (source.layerCutPortEquivIdentity sourceLayer original))).1 =
      source.incidence.portSide
        ((source.layerCutPortEquivIdentity sourceLayer).symm
          (source.layerCutPortEquivIdentity sourceLayer original)).1
    rw [rawPortEquiv_naming, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact corr.portSide_map original
  lineOfEdge_map edge := by
    obtain ⟨original, rfl⟩ := (source.layerCutEdgeEquivIdentity sourceLayer).surjective edge
    change target.layerCutLineEquivIdentity targetLayer
      (target.layerCutEdgeLine targetWF targetLayer
        ((target.layerCutEdgeEquivIdentity targetLayer).symm
          (corr.rawEdgeEquiv (source.layerCutEdgeEquivIdentity sourceLayer original)))) =
      corr.rawLineEquiv
        (source.layerCutLineEquivIdentity sourceLayer
          (source.layerCutEdgeLine sourceWF sourceLayer
            ((source.layerCutEdgeEquivIdentity sourceLayer).symm
              (source.layerCutEdgeEquivIdentity sourceLayer original))))
    rw [rawEdgeEquiv_naming, Equiv.symm_apply_apply, Equiv.symm_apply_apply, rawLineEquiv_naming,
      edgeLine_map]

/-- The complete isomorphism of the two actual layer cuts, including the
physical/root finish constructor and every initial-link bottom-end pair. -/
def dataIso : MoleculeDataIso (source.layerCutMoleculeData sourceWF sourceLayer)
    (target.layerCutMoleculeData targetWF targetLayer) where
  incidenceIso := corr.rawIso
  bounds_eq := by
    change source.layerCutBounds sourceLayer = target.layerCutBounds targetLayer
    unfold MoleculeData.layerCutBounds
    congr 1 <;> exact corr.sameLayer
  atomLayer_map _ := corr.sameLayer.symm
  startLayer_map _ := corr.sameLayer.symm
  finishLayer_map line := by
    obtain ⟨original, rfl⟩ := (source.layerCutLineEquivIdentity sourceLayer).surjective line
    change FinishLayer.exactCode
      ((target.layerCutLayerData targetWF targetLayer
          (target.layerCutInitialLinkCount targetLayer)).finishLayer
        (corr.rawLineEquiv (source.layerCutLineEquivIdentity sourceLayer original))) =
      FinishLayer.exactCode
        ((source.layerCutLayerData sourceWF sourceLayer
            (source.layerCutInitialLinkCount sourceLayer)).finishLayer
          (source.layerCutLineEquivIdentity sourceLayer original))
    rw [rawLineEquiv_naming, target.layerCutLayerData_finishLayer_naming,
      source.layerCutLayerData_finishLayer_naming]
    by_cases sourceCrosses : source.layers.LineCrossesAt original.1 sourceLayer
    · rw [ite_eq_left sourceCrosses, ite_eq_left ((corr.crosses_iff original).mpr sourceCrosses)]
      rfl
    · rw [ite_eq_right sourceCrosses, ite_eq_right (fun h => sourceCrosses ((corr.crosses_iff original).mp h))]
      exact congrArg some corr.sameLayer.symm
  linkEnds_map link := by
    apply (corr.rawIso.linkEnds_map_iff_linkLines_map
      (source.layerCutMoleculeData sourceWF sourceLayer).links
      (target.layerCutMoleculeData targetWF targetLayer).links
      (source.layerCutMoleculeData_wellFormed sourceWF sourceLayer).lineEndWellFormed
      (target.layerCutMoleculeData_wellFormed targetWF targetLayer).lineEndWellFormed link).mpr
    obtain ⟨original, rfl⟩ := (source.layerCutInitialLinkEquivIdentity sourceLayer).surjective link
    change (target.layerCutInitialLinkData targetWF targetLayer).linkLines _
      (corr.rawLinkEquiv (source.layerCutInitialLinkEquivIdentity sourceLayer original)) =
      Sym2.map corr.rawLineEquiv
        ((source.layerCutInitialLinkData sourceWF sourceLayer).linkLines _
          (source.layerCutInitialLinkEquivIdentity sourceLayer original))
    rw [rawLinkEquiv_naming, target.layerCutInitialLinkData_linkLines_naming,
      source.layerCutInitialLinkData_linkLines_naming, corr.linkLinePair_map, Sym2.map_map,
      Sym2.map_map]
    apply congrArg (fun f => Sym2.map f
      (source.layerCutInitialLinkLinePair sourceWF sourceLayer original))
    funext occurring
    exact (corr.rawLineEquiv_naming occurring).symm

/-- The cut isomorphism names every occurring line by its corresponding line. -/
theorem dataIso_line_naming (line : source.ExactLayerLine sourceLayer) :
    corr.dataIso.incidenceIso.lineEquiv (source.layerCutLineEquivIdentity sourceLayer line) =
      target.layerCutLineEquivIdentity targetLayer (corr.lineEquiv line) :=
  corr.rawLineEquiv_naming line

/-- The cut isomorphism names every layer atom by its corresponding atom. -/
theorem dataIso_atom_naming
    (atom : {atom : source.incidence.Atom // atom ∈ source.layers.atomsAt sourceLayer}) :
    corr.dataIso.incidenceIso.atomEquiv (source.layerCutAtomEquivIdentity sourceLayer atom) =
      target.layerCutAtomEquivIdentity targetLayer (corr.atomEquiv atom) :=
  corr.rawAtomEquiv_naming atom

end LayerCutCorrespondence

end

end Boltzmann.Estimates.Section15QuantitativeLowerPrefix
