module

public import Boltzmann.Molecule.AllODeletionCurrentLayerLines
public import Boltzmann.Molecule.LayerCutMolecule

/-!
# Original lines, roots and links of temporal cuts through all-O deletion

The actual complete deletion gives the full occurring-line equivalence
and the retained layer-one link equivalence. Both are transported through
the existing finite names of the actual temporal cuts. Original crossing
status determines the local root sentinel on either side, and every full
unordered initial-link line pair commutes with these same maps.

These are the decoration readers required beside the physical C-incidence
comparison. They do not assert that a temporal cut commutes with deletion
as a molecule-data isomorphism, since the atom/edge comparison is separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion
open Classical
noncomputable section

/-- The actual complete chain preserves crossing in each original physical
layer, including the root sentinel and atom-free lines. -/
theorem lineCrossesAt_lineEquiv_iff
    {source target : MoleculeData} (deletion : AllODeletion source target)
    (layer : AtomLayer source.layers.bounds) (line : source.incidence.Line) :
    target.layers.LineCrossesAt (deletion.lineEquiv line)
        (AtomLayer.cast deletion.bounds_eq layer) ↔
      source.layers.LineCrossesAt line layer := by
  induction deletion with
  | done => rfl
  | @step source middle target first rest ih =>
      have layers : AtomLayer.cast (AllODeletion.step first rest).bounds_eq layer =
          AtomLayer.cast rest.bounds_eq (AtomLayer.cast first.bounds_eq layer) := by
        apply Subtype.ext
        simp only [AtomLayer.val_cast]
      change target.layers.LineCrossesAt (rest.lineEquiv (first.lineEquiv line)) _ ↔ _
      rw [layers, ih]
      unfold LayerData.LineCrossesAt
      rw [first.startLayer_map, first.finishLayer_map]
      have castCrossing {a b : LayerBounds} (equal : a = b)
          (start selected : AtomLayer a) (finish : FinishLayer a) :
          ((AtomLayer.cast equal start).1 ≤ (AtomLayer.cast equal selected).1 ∧
            (FinishLayer.cast equal finish).StrictlyAfter (AtomLayer.cast equal selected)) ↔
          (start.1 ≤ selected.1 ∧ finish.StrictlyAfter selected) := by
        cases equal
        rfl
      exact castCrossing first.bounds_eq _ _ _

variable {source target : MoleculeData} (deletion : AllODeletion source target)
    (layer : AtomLayer source.layers.bounds)

private def occurringLines : source.ExactLayerLine layer ≃
    target.ExactLayerLine (AtomLayer.cast deletion.bounds_eq layer) :=
  deletion.lineEquiv.subtypeEquiv (fun line => by
    rw [source.layers.mem_linesOccurringAt, target.layers.mem_linesOccurringAt]
    exact (deletion.lineOccursAt_lineEquiv_iff layer line).symm)

private def retainedLinks : source.LayerCutInitialLink layer ≃
    target.LayerCutInitialLink (AtomLayer.cast deletion.bounds_eq layer) :=
  deletion.linkEquiv.subtypeEquiv (fun _ => by simp only [AtomLayer.val_cast])

/-- The full named temporal-cut line map comes from the actual deletion,
including all empty occurring lines. -/
def layerCutOriginalLineEquiv :
    (source.layerCutMoleculeData deletion.source_wellFormed layer).incidence.Line ≃
      (target.layerCutMoleculeData deletion.target_wellFormed
        (AtomLayer.cast deletion.bounds_eq layer)).incidence.Line :=
  (source.layerCutLineEquivIdentity layer).symm.trans
    ((occurringLines deletion layer).trans
      (target.layerCutLineEquivIdentity (AtomLayer.cast deletion.bounds_eq layer)))

/-- All actual original links are retained at physical layer one, and the
literal empty carrier at every other layer is retained as empty. -/
def layerCutOriginalLinkEquiv :
    (source.layerCutMoleculeData deletion.source_wellFormed layer).incidence.Link ≃
      (target.layerCutMoleculeData deletion.target_wellFormed
        (AtomLayer.cast deletion.bounds_eq layer)).incidence.Link :=
  (source.layerCutInitialLinkEquivIdentity layer).symm.trans
    ((retainedLinks deletion layer).trans
      (target.layerCutInitialLinkEquivIdentity (AtomLayer.cast deletion.bounds_eq layer)))

/-- Decoding a transported temporal line gives exactly the original
deletion's line map, rather than a cardinality-chosen particle map. -/
theorem layerCutOriginalLineEquiv_source
    (line : (source.layerCutMoleculeData deletion.source_wellFormed layer).incidence.Line) :
    ((target.layerCutLineEquivIdentity (AtomLayer.cast deletion.bounds_eq layer)).symm
        (deletion.layerCutOriginalLineEquiv layer line)).1 =
      deletion.lineEquiv (((source.layerCutLineEquivIdentity layer).symm line).1) := by
  change ((target.layerCutLineEquivIdentity (AtomLayer.cast deletion.bounds_eq layer)).symm
    (target.layerCutLineEquivIdentity (AtomLayer.cast deletion.bounds_eq layer)
      (occurringLines deletion layer ((source.layerCutLineEquivIdentity layer).symm line)))).1 = _
  exact congrArg Subtype.val
    ((target.layerCutLineEquivIdentity (AtomLayer.cast deletion.bounds_eq layer)).symm_apply_apply _)

/-- The complete local finish constructor is unchanged: an original
crossing remains the root sentinel, and a noncrossing retains the same
physical finish index. -/
theorem layerCutOriginalLineEquiv_finishCode
    (line : (source.layerCutMoleculeData deletion.source_wellFormed layer).incidence.Line) :
    FinishLayer.exactCode
        ((target.layerCutMoleculeData deletion.target_wellFormed
          (AtomLayer.cast deletion.bounds_eq layer)).layers.finishLayer
            (deletion.layerCutOriginalLineEquiv layer line)) =
      FinishLayer.exactCode
        ((source.layerCutMoleculeData deletion.source_wellFormed layer).layers.finishLayer line) := by
  obtain ⟨original, rfl⟩ := (source.layerCutLineEquivIdentity layer).surjective line
  have named : deletion.layerCutOriginalLineEquiv layer
      (source.layerCutLineEquivIdentity layer original) =
        target.layerCutLineEquivIdentity (AtomLayer.cast deletion.bounds_eq layer)
          (occurringLines deletion layer original) := by
    change target.layerCutLineEquivIdentity (AtomLayer.cast deletion.bounds_eq layer)
      (occurringLines deletion layer ((source.layerCutLineEquivIdentity layer).symm
        (source.layerCutLineEquivIdentity layer original))) = _
    exact congrArg (fun value => target.layerCutLineEquivIdentity
      (AtomLayer.cast deletion.bounds_eq layer) (occurringLines deletion layer value))
        ((source.layerCutLineEquivIdentity layer).symm_apply_apply original)
  rw [named]
  change FinishLayer.exactCode
      ((target.layerCutLayerData deletion.target_wellFormed _ _).finishLayer _) =
    FinishLayer.exactCode
      ((source.layerCutLayerData deletion.source_wellFormed layer _).finishLayer _)
  rw [target.layerCutLayerData_finishLayer_naming,
    source.layerCutLayerData_finishLayer_naming]
  change FinishLayer.exactCode
      (if target.layers.LineCrossesAt (deletion.lineEquiv original.1)
        (AtomLayer.cast deletion.bounds_eq layer) then _ else _) = _
  by_cases crossing : source.layers.LineCrossesAt original.1 layer
  · have targetCrossing := (deletion.lineCrossesAt_lineEquiv_iff layer original.1).mpr crossing
    simp only [ite_eq_left targetCrossing, ite_eq_left crossing]
    rfl
  · have targetNot : ¬ target.layers.LineCrossesAt (deletion.lineEquiv original.1)
        (AtomLayer.cast deletion.bounds_eq layer) :=
      fun actual => crossing ((deletion.lineCrossesAt_lineEquiv_iff layer original.1).mp actual)
    simp only [ite_eq_right targetNot, ite_eq_right crossing]
    exact congrArg some (AtomLayer.val_cast deletion.bounds_eq layer)

/-- Complete deletion transports every original unordered link line pair
through its actual line and link equivalences. -/
theorem linkLines_lineEquiv (link : source.incidence.Link) :
    target.links.linkLines deletion.target_wellFormed.lineEndWellFormed
        (deletion.linkEquiv link) =
      Sym2.map deletion.lineEquiv
        (source.links.linkLines deletion.source_wellFormed.lineEndWellFormed link) := by
  unfold InitialLinkData.linkLines
  rw [deletion.linkEnds_map]
  induction source.links.linkEnds link using Sym2.inductionOn with
  | _ first second =>
      simp only [Sym2.map_mk,
        RawIncidence.LineEndWellFormed.bottomEndPairEquivLinePair_apply_mk,
        deletion.bottomEndEquiv_lineOfEdge]

/-- Every entire unordered initial-link line pair commutes with the SAME
actual temporal line and link maps. Diagonal pairs and shared endpoints
are preserved; no matching or forest premise is used. -/
theorem layerCutOriginalLinkEquiv_linkLines
    (link : (source.layerCutMoleculeData deletion.source_wellFormed layer).incidence.Link) :
    (target.layerCutMoleculeData deletion.target_wellFormed
        (AtomLayer.cast deletion.bounds_eq layer)).links.linkLines
      (target.layerCutMoleculeData_wellFormed deletion.target_wellFormed
        (AtomLayer.cast deletion.bounds_eq layer)).lineEndWellFormed
      (deletion.layerCutOriginalLinkEquiv layer link) =
      Sym2.map (deletion.layerCutOriginalLineEquiv layer)
        ((source.layerCutMoleculeData deletion.source_wellFormed layer).links.linkLines
          (source.layerCutMoleculeData_wellFormed deletion.source_wellFormed layer).lineEndWellFormed
          link) := by
  obtain ⟨original, rfl⟩ := (source.layerCutInitialLinkEquivIdentity layer).surjective link
  let targetLayer := AtomLayer.cast deletion.bounds_eq layer
  let decoder := fun line : (target.layerCutMoleculeData deletion.target_wellFormed targetLayer).incidence.Line =>
    ((target.layerCutLineEquivIdentity targetLayer).symm line).1
  have decoderInjective : Function.Injective decoder := by
    intro first second equal
    apply (target.layerCutLineEquivIdentity targetLayer).symm.injective
    exact Subtype.ext equal
  apply Sym2.map.injective decoderInjective
  have linkName : deletion.layerCutOriginalLinkEquiv layer
      (source.layerCutInitialLinkEquivIdentity layer original) =
        target.layerCutInitialLinkEquivIdentity targetLayer
          (retainedLinks deletion layer original) := by
    change target.layerCutInitialLinkEquivIdentity targetLayer
      (retainedLinks deletion layer ((source.layerCutInitialLinkEquivIdentity layer).symm
        (source.layerCutInitialLinkEquivIdentity layer original))) = _
    exact congrArg (fun value => target.layerCutInitialLinkEquivIdentity targetLayer
      (retainedLinks deletion layer value))
        ((source.layerCutInitialLinkEquivIdentity layer).symm_apply_apply original)
  have targetRead := target.layerCutInitialLinkData_linkLines_forget
    deletion.target_wellFormed targetLayer (retainedLinks deletion layer original)
  have sourceRead := source.layerCutInitialLinkData_linkLines_forget
    deletion.source_wellFormed layer original
  let sourcePair := (source.layerCutMoleculeData deletion.source_wellFormed layer).links.linkLines
    (source.layerCutMoleculeData_wellFormed deletion.source_wellFormed layer).lineEndWellFormed
    (source.layerCutInitialLinkEquivIdentity layer original)
  let sourceDecoder := fun line : (source.layerCutMoleculeData deletion.source_wellFormed layer).incidence.Line =>
    ((source.layerCutLineEquivIdentity layer).symm line).1
  have compose : deletion.lineEquiv ∘ sourceDecoder =
      decoder ∘ deletion.layerCutOriginalLineEquiv layer := by
    funext line
    exact (deletion.layerCutOriginalLineEquiv_source layer line).symm
  calc
    _ = target.links.linkLines deletion.target_wellFormed.lineEndWellFormed
        (deletion.linkEquiv original.1) := by
      exact (congrArg (fun value => Sym2.map decoder
        ((target.layerCutMoleculeData deletion.target_wellFormed targetLayer).links.linkLines
          (target.layerCutMoleculeData_wellFormed deletion.target_wellFormed targetLayer).lineEndWellFormed
          value)) linkName).trans targetRead
    _ = Sym2.map deletion.lineEquiv
        (source.links.linkLines deletion.source_wellFormed.lineEndWellFormed original.1) :=
      deletion.linkLines_lineEquiv original.1
    _ = Sym2.map deletion.lineEquiv (Sym2.map sourceDecoder sourcePair) :=
      congrArg (Sym2.map deletion.lineEquiv) sourceRead.symm
    _ = Sym2.map (deletion.lineEquiv ∘ sourceDecoder) sourcePair := by rw [Sym2.map_map]
    _ = Sym2.map (decoder ∘ deletion.layerCutOriginalLineEquiv layer) sourcePair :=
      congrArg (fun reader => Sym2.map reader sourcePair) compose
    _ = _ := by rw [Sym2.map_map]

end
end Boltzmann.Molecule.AllODeletion
