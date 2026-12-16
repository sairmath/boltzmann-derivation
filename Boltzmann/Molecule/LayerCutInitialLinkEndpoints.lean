module

public import Boltzmann.Molecule.LayerCutRawLinePath
public import Boltzmann.Molecule.LayerCutInitialLinkCarrier

/-!
# Actual initial-link endpoints of the temporal raw incidence

The original unordered line pairs are transported through the literal
retained link carrier, the exact occurring-line naming equivalence, and
the proved bottom-end/line equivalence of the actual temporal raw
incidence. No forest, matching, endpoint-distinctness, layer-data
certificate or target initial-link well-formedness is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.InitialLinkData

/-- Injective actual endpoint data remains injective after the full
bottom-end/line pair equivalence, including diagonal pairs. -/
theorem linkLines_injective {M : RawIncidence}
    (links : InitialLinkData M) (ends : M.LineEndWellFormed)
    (injective : Function.Injective links.linkEnds) :
    Function.Injective (links.linkLines ends) := by
  intro first second equal
  exact injective (ends.bottomEndPairEquivLinePair.injective equal)

end Boltzmann.Molecule.InitialLinkData

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Actual named initial-link endpoints, at the exact cardinality of the
literal physical-layer-one link carrier. The full pair transports use
the proved line/end equivalence of this same raw incidence. -/
def layerCutInitialLinkData (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    InitialLinkData (data.layerCutRawIncidence h layer
      (data.layerCutInitialLinkCount layer)) where
  linkEnds link :=
    (data.layerCutRawIncidence_lineEndWellFormed h layer
      (data.layerCutInitialLinkCount layer)).bottomEndPairEquivLinePair.symm
        (Sym2.map (data.layerCutLineEquivIdentity layer)
          (data.layerCutInitialLinkLinePair h layer
            ((data.layerCutInitialLinkEquivIdentity layer).symm link)))

/-- The actual endpoint pair of a named literal link is exactly its
restricted line pair transported through both complete equivalences. -/
@[simp] theorem layerCutInitialLinkData_linkEnds_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (link : data.LayerCutInitialLink layer) :
    (data.layerCutInitialLinkData h layer).linkEnds
        (data.layerCutInitialLinkEquivIdentity layer link) =
      (data.layerCutRawIncidence_lineEndWellFormed h layer
        (data.layerCutInitialLinkCount layer)).bottomEndPairEquivLinePair.symm
          (Sym2.map (data.layerCutLineEquivIdentity layer)
            (data.layerCutInitialLinkLinePair h layer link)) := by
  simp only [layerCutInitialLinkData, Equiv.symm_apply_apply]

/-- Forgetting actual bottom ends gives exactly the full named pair of
occurring lines. No endpoint order or distinctness is selected. -/
@[simp] theorem layerCutInitialLinkData_linkLines_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (link : data.LayerCutInitialLink layer) :
    (data.layerCutInitialLinkData h layer).linkLines
        (data.layerCutRawIncidence_lineEndWellFormed h layer
          (data.layerCutInitialLinkCount layer))
        (data.layerCutInitialLinkEquivIdentity layer link) =
      Sym2.map (data.layerCutLineEquivIdentity layer)
        (data.layerCutInitialLinkLinePair h layer link) := by
  unfold InitialLinkData.linkLines
  rw [layerCutInitialLinkData_linkEnds_naming]
  exact Equiv.apply_symm_apply _ _

/-- Actual named endpoint identities are injective, through the entire
pair equivalence, exact line naming, and original link-pair injection. -/
theorem layerCutInitialLinkData_linkEnds_injective (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    Function.Injective (data.layerCutInitialLinkData h layer).linkEnds := by
  intro first second equal
  apply (data.layerCutInitialLinkEquivIdentity layer).symm.injective
  apply data.layerCutInitialLinkLinePair_injective h layer
  apply Sym2.map.injective (data.layerCutLineEquivIdentity layer).injective
  exact (data.layerCutRawIncidence_lineEndWellFormed h layer
    (data.layerCutInitialLinkCount layer)).bottomEndPairEquivLinePair.symm.injective
      equal

/-- Erasing both finite line names and occurring-line subtype proofs
recovers the same original unordered line pair of each retained link. -/
theorem layerCutInitialLinkData_linkLines_forget (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (link : data.LayerCutInitialLink layer) :
    Sym2.map (fun rawLine : (data.layerCutRawIncidence h layer
        (data.layerCutInitialLinkCount layer)).Line =>
      ((data.layerCutLineEquivIdentity layer).symm rawLine).1)
      ((data.layerCutInitialLinkData h layer).linkLines
        (data.layerCutRawIncidence_lineEndWellFormed h layer
          (data.layerCutInitialLinkCount layer))
        (data.layerCutInitialLinkEquivIdentity layer link)) =
      data.links.linkLines h.lineEndWellFormed link.1 := by
  rw [layerCutInitialLinkData_linkLines_naming]
  erw [Sym2.map_map]
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using
    data.layerCutInitialLinkLinePair_forget h layer link

end

end Boltzmann.Molecule.MoleculeData
