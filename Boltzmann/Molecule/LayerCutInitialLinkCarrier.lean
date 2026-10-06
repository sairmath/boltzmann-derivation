module

public import Boltzmann.Molecule.LayerCutRawIncidence

/-!
# Exact initial-link identities and line pairs in a temporal layer

The literal carrier retains every actual original link precisely at
physical layer one, and no link at any other physical layer. Its complete
finite identity naming is an explicit equivalence, with exact cardinality
laws and both inverse naming laws.

An actual retained link witnesses original ellLo = 1. Its linked lines
start at one and occur in the selected layer because each physical finish
is at least the original lowest layer. This argument also covers linked
atom-free lines and assumes no universal ordered-lifespan condition.

The original unordered line pair is restricted by attaching only the
proved occurrence evidence. Forgetting that evidence recovers the entire
original Sym2 value exactly. Diagonal pairs and shared endpoints are not
removed. Injectivity follows from the original actual endpoint map and
the original bottom-end/line equivalence, not a chosen forest or labels.
No target layer data, endpoint data, or target molecule is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- All actual original link identities at physical layer one; empty otherwise. -/
abbrev LayerCutInitialLink (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :=
  {_link : data.incidence.Link // layer.1 = 1}

/-- The exact finite cardinality used to name the retained initial links. -/
def layerCutInitialLinkCount (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) : ℕ :=
  Fintype.card (data.LayerCutInitialLink layer)

/-- At physical layer one the literal carrier is ALL original link identities. -/
def layerCutInitialLinkEquivSourceOfOne (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (one : layer.1 = 1) :
    data.LayerCutInitialLink layer ≃ data.incidence.Link where
  toFun := Subtype.val
  invFun link := ⟨link, one⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- The exact count at physical layer one is the original full link count. -/
theorem layerCutInitialLinkCount_of_one (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (one : layer.1 = 1) :
    data.layerCutInitialLinkCount layer = data.incidence.linkCount := by
  unfold layerCutInitialLinkCount
  rw [Fintype.card_congr (data.layerCutInitialLinkEquivSourceOfOne layer one)]
  exact Identity.card

/-- At every other physical layer the actual literal link carrier is empty. -/
theorem layerCutInitialLinkCount_of_ne_one (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (notOne : layer.1 ≠ 1) :
    data.layerCutInitialLinkCount layer = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun link => notOne link.2⟩

/-- Fixed finite naming of the COMPLETE literal temporal initial-link carrier. -/
def layerCutInitialLinkEquivIdentity (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    data.LayerCutInitialLink layer ≃
      Identity .link (data.layerCutInitialLinkCount layer) :=
  (Fintype.equivFin _).trans Identity.equivFin.symm

@[simp] theorem layerCutInitialLinkEquivIdentity_symm_apply (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (link : data.LayerCutInitialLink layer) :
    (data.layerCutInitialLinkEquivIdentity layer).symm
        (data.layerCutInitialLinkEquivIdentity layer link) = link :=
  (data.layerCutInitialLinkEquivIdentity layer).symm_apply_apply link

@[simp] theorem layerCutInitialLinkEquivIdentity_apply_symm (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (link : Identity .link (data.layerCutInitialLinkCount layer)) :
    data.layerCutInitialLinkEquivIdentity layer
        ((data.layerCutInitialLinkEquivIdentity layer).symm link) = link :=
  (data.layerCutInitialLinkEquivIdentity layer).apply_symm_apply link

/-- Every actual line of a retained initial link really occurs in its selected
physical layer, including an atom-free linked line. -/
theorem layerCutInitialLinkLine_occurs (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (link : data.LayerCutInitialLink layer) (line : data.incidence.Line)
    (member : line ∈ data.links.linkLines h.lineEndWellFormed link.1) :
    line ∈ data.layers.linesOccurringAt layer := by
  have startOne := h.initialLinkWellFormed.startLayer_eq_one_of_lineIncident
    h.lineEndWellFormed member
  have bottomOne := h.initialLinkWellFormed.ellLo_eq_one link.1
  rw [data.layers.mem_linesOccurringAt]
  refine ⟨?_, ?_⟩
  · rw [startOne, link.2]
  · cases data.layers.finishLayer line with
    | physical last =>
        change layer.1 ≤ last.1
        rw [link.2]
        simpa only [bottomOne] using AtomLayer.lower_le last
    | rootSentinel =>
        trivial

/-- The exact original unordered pair, restricted only by its proved actual
line occurrence. Attaching proofs neither orders nor deletes its members. -/
def layerCutInitialLinkLinePair (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (link : data.LayerCutInitialLink layer) : Sym2 (data.ExactLayerLine layer) :=
  (data.links.linkLines h.lineEndWellFormed link.1).attachWith
    (fun line member => data.layerCutInitialLinkLine_occurs h layer link line member)

/-- Forgetting occurrence evidence recovers the complete original Sym2 line pair. -/
theorem layerCutInitialLinkLinePair_forget (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (link : data.LayerCutInitialLink layer) :
    Sym2.map (Subtype.val : data.ExactLayerLine layer → data.incidence.Line)
        (data.layerCutInitialLinkLinePair h layer link) =
      data.links.linkLines h.lineEndWellFormed link.1 := by
  exact Sym2.attachWith_map_subtypeVal _

/-- The complete restricted unordered pair still determines its actual link
identity, through the original endpoint injectivity and line-end equivalence. -/
theorem layerCutInitialLinkLinePair_injective (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    Function.Injective (data.layerCutInitialLinkLinePair h layer) := by
  intro first second equal
  apply Subtype.ext
  apply h.initialLinkWellFormed.linkEnds_injective
  apply h.lineEndWellFormed.bottomEndPairEquivLinePair.injective
  change data.links.linkLines h.lineEndWellFormed first.1 =
    data.links.linkLines h.lineEndWellFormed second.1
  have erased := congrArg
    (Sym2.map (Subtype.val : data.ExactLayerLine layer → data.incidence.Line)) equal
  simpa only [data.layerCutInitialLinkLinePair_forget] using erased

end

end Boltzmann.Molecule.MoleculeData
