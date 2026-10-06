module

public import Boltzmann.Molecule.ODeletionRawIncidenceConstruction

/-!
# Completion boundary for canonical O-deletion at a site

This candidate production module transports layer and link data privately and
exposes only the endpoint transport and target-well-formedness obligations
needed to assemble the existing certified O-deletion relation.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace ODeletionRawIncidenceAtSiteResult

variable {sourceIncidence : RawIncidence}
  {site : ODeletionSite sourceIncidence}
  (result : ODeletionRawIncidenceAtSiteResult sourceIncidence site)

/-- Layer data transported along the already constructed atom and line
equivalences.  This constructs the data but makes no well-formedness claim. -/
private def transportedLayers (sourceLayers : LayerData sourceIncidence) :
    LayerData result.target where
  bounds := sourceLayers.bounds
  atomLayer atom := sourceLayers.atomLayer (result.atomEquiv.symm atom).1
  startLayer line := sourceLayers.startLayer (result.lineEquiv.symm line)
  finishLayer line := sourceLayers.finishLayer (result.lineEquiv.symm line)

@[simp] private theorem transportedLayers_atomLayer
    (sourceLayers : LayerData sourceIncidence)
    (atom : RetainedODeletionAtom site) :
    (result.transportedLayers sourceLayers).atomLayer (result.atomEquiv atom) =
      sourceLayers.atomLayer atom.1 := by
  simp [transportedLayers]

@[simp] private theorem transportedLayers_startLayer
    (sourceLayers : LayerData sourceIncidence)
    (line : sourceIncidence.Line) :
    (result.transportedLayers sourceLayers).startLayer
        (result.lineEquiv line) = sourceLayers.startLayer line := by
  simp [transportedLayers]

@[simp] private theorem transportedLayers_finishLayer
    (sourceLayers : LayerData sourceIncidence)
    (line : sourceIncidence.Line) :
    (result.transportedLayers sourceLayers).finishLayer
        (result.lineEquiv line) = sourceLayers.finishLayer line := by
  simp [transportedLayers]

/-- The exact endpoint transport still needed before initial-link data can be
transported.  It is intentionally separate from target well-formedness. -/
structure EndTransport where
  bottomEndEquiv : sourceIncidence.BottomEnd ≃ result.target.BottomEnd
  bottomEndEquiv_edge : ∀ endEdge,
    (bottomEndEquiv endEdge).1 = result.edgeMap endEdge.1
  topEndEquiv : sourceIncidence.TopEnd ≃ result.target.TopEnd
  topEndEquiv_edge : ∀ endEdge,
    (topEndEquiv endEdge).1 = result.edgeMap endEdge.1

/-- Initial-link endpoint data transported along a supplied exact bottom-end
equivalence.  Injectivity and start-layer compatibility remain proof
obligations inside target well-formedness. -/
private def transportedLinks (sourceLinks : InitialLinkData sourceIncidence)
    (ends : result.EndTransport) : InitialLinkData result.target where
  linkEnds link := Sym2.map ends.bottomEndEquiv
    (sourceLinks.linkEnds (result.linkEquiv.symm link))

@[simp] private theorem transportedLinks_linkEnds
    (sourceLinks : InitialLinkData sourceIncidence)
    (ends : result.EndTransport) (link : sourceIncidence.Link) :
    (result.transportedLinks sourceLinks ends).linkEnds
        (result.linkEquiv link) =
      Sym2.map ends.bottomEndEquiv (sourceLinks.linkEnds link) := by
  simp [transportedLinks]

end ODeletionRawIncidenceAtSiteResult

/-- The canonical MoleculeData presentation determined by raw surgery and an
exact endpoint transport.  No proof that it is a molecule is hidden here. -/
def oDeletionRawIncidenceTargetData
    (source : MoleculeData) (site : ODeletionSite source.incidence)
    (raw : ODeletionRawIncidenceAtSiteResult source.incidence site)
    (ends : raw.EndTransport) : MoleculeData where
  incidence := raw.target
  layers := raw.transportedLayers source.layers
  links := raw.transportedLinks source.links ends

/-- The precise non-carrier completion boundary for turning the canonical raw
surgery into the existing full `ODeletion` certificate.

`targetWellFormed` contains the still-unproved line-path contraction, retained
atom valence, parent acyclicity, layer compatibility, and initial-link
well-formedness.  Maximal ov-segment preservation is already derived from the
raw surgery's exact incidence maps and edge quotient. -/
structure ODeletionRawIncidenceAtSiteCompletion
    (source : MoleculeData) (site : ODeletionSite source.incidence)
    (raw : ODeletionRawIncidenceAtSiteResult source.incidence site) where
  ends : raw.EndTransport
  targetWellFormed :
    (oDeletionRawIncidenceTargetData source site raw ends).WellFormed

namespace ODeletionRawIncidenceAtSiteCompletion

/-- Once the explicit non-carrier completion fields are proved, all fields of
the existing certified deletion relation assemble without an extra premise. -/
def toODeletion
    {source : MoleculeData} {site : ODeletionSite source.incidence}
    {raw : ODeletionRawIncidenceAtSiteResult source.incidence site}
    (completion : ODeletionRawIncidenceAtSiteCompletion source site raw)
    (sourceWellFormed : source.WellFormed) :
    ODeletion source
      (oDeletionRawIncidenceTargetData source site raw completion.ends) where
  sourceWellFormed := sourceWellFormed
  targetWellFormed := completion.targetWellFormed
  site := site
  firstReplacement := raw.firstReplacement
  secondReplacement := raw.secondReplacement
  replacements_ne := raw.replacements_ne
  edgeMap := raw.edgeMap
  edgeMap_first_lower := raw.edgeMap_first_lower
  edgeMap_first_upper := raw.edgeMap_first_upper
  edgeMap_second_lower := raw.edgeMap_second_lower
  edgeMap_second_upper := raw.edgeMap_second_upper
  edgeMap_surjective := raw.edgeMap_surjective
  edgeMap_eq_iff := raw.edgeMap_eq_iff
  atomEquiv := raw.atomEquiv
  survivingEdgeEquiv := raw.survivingEdgeEquiv
  survivingEdgeEquiv_coe := raw.survivingEdgeEquiv_coe
  portEquiv := raw.portEquiv
  lineEquiv := raw.lineEquiv
  linkEquiv := raw.linkEquiv
  atomKind_map := raw.atomKind_map
  survivingEdgeForm_map := raw.survivingEdgeForm_map
  firstReplacementForm := raw.firstReplacementForm
  secondReplacementForm := raw.secondReplacementForm
  portAtom_map := raw.portAtom_map
  portSide_map := raw.portSide_map
  portEdge_map := raw.portEdge_map
  lineOfEdge_map := raw.lineOfEdge_map
  bounds_eq := rfl
  atomLayer_map := by
    intro atom
    change (raw.transportedLayers source.layers).atomLayer
        (raw.atomEquiv atom) = source.layers.atomLayer atom.1
    exact raw.transportedLayers_atomLayer source.layers atom
  startLayer_map := by
    intro line
    change (raw.transportedLayers source.layers).startLayer
        (raw.lineEquiv line) = source.layers.startLayer line
    exact raw.transportedLayers_startLayer source.layers line
  finishLayer_map := by
    intro line
    change (raw.transportedLayers source.layers).finishLayer
        (raw.lineEquiv line) = source.layers.finishLayer line
    exact raw.transportedLayers_finishLayer source.layers line
  bottomEndEquiv := completion.ends.bottomEndEquiv
  bottomEndEquiv_edge := completion.ends.bottomEndEquiv_edge
  topEndEquiv := completion.ends.topEndEquiv
  topEndEquiv_edge := completion.ends.topEndEquiv_edge
  linkEnds_map := by
    intro link
    change (raw.transportedLinks source.links completion.ends).linkEnds
        (raw.linkEquiv link) =
      Sym2.map completion.ends.bottomEndEquiv (source.links.linkEnds link)
    exact raw.transportedLinks_linkEnds source.links completion.ends link
  sameMaximalOvSegment_iff := raw.sameMaximalOvSegment_map_iff

/-- Package the same completed construction with literal prescribed-site
equality. -/
def toAtSiteResult
    {source : MoleculeData} {site : ODeletionSite source.incidence}
    {raw : ODeletionRawIncidenceAtSiteResult source.incidence site}
    (completion : ODeletionRawIncidenceAtSiteCompletion source site raw)
    (sourceWellFormed : source.WellFormed) :
    ODeletionAtSiteResult source site where
  target := oDeletionRawIncidenceTargetData source site raw completion.ends
  deletion := completion.toODeletion sourceWellFormed
  deletion_site := rfl

end ODeletionRawIncidenceAtSiteCompletion

end

end Boltzmann.Molecule
