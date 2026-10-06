module

public import Boltzmann.Estimates.ActualCompletedLayerExceptions
public import Boltzmann.Molecule.ActualOffLayerRecollision

/-!
# The SAME actual cut graph of an unselected physical layer

Proposition 12.11, printed pages 140--142 of the locked paper: only
layers above ell1 are refined; the distinguished cyclic bottom remains.
The completed prefix's already proved off-list atom survival makes its
literal retained-atom decoder bijective on that bottom layer. Together
with the existing exact occurring-line equivalence and actual incidence
reader, this gives a graph isomorphism of the two actual temporal cuts.

The vertices retain all occurring lines, including atom-free components;
edges retain the actual layer atoms. The original completed list, prefix,
bounds and names are fixed. No target zero/acyclicity, Nodup, forest,
fullness, target-F, component rank or budget hypothesis is added. This
is the graph prerequisite, not cyclic-seed transport or P12.11 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletionPrefix

open Boltzmann.Combinatorics

noncomputable section

variable {source target : MoleculeData}

private theorem c2668_layer_member_iff (trace : ODeletionPrefix source target)
    (query : AtomLayer source.layers.bounds) (atom : target.incidence.Atom) :
    atom ∈ target.layers.atomsAt (AtomLayer.cast trace.bounds_eq query) ↔
      trace.retainedAtomEmbedding atom ∈ source.layers.atomsAt query := by
  obtain ⟨bounds, layerRead⟩ := trace.atomLayer_retainedAtomEmbedding
  have values : (target.layers.atomLayer atom).val =
      (source.layers.atomLayer (trace.retainedAtomEmbedding atom)).val := by
    simpa only [AtomLayer.val_cast] using congrArg Subtype.val (layerRead atom)
  rw [target.layers.mem_atomsAt, source.layers.mem_atomsAt]
  constructor
  · intro member
    apply Subtype.ext
    have selected : (target.layers.atomLayer atom).val = query.val := by
      simpa only [AtomLayer.val_cast] using congrArg Subtype.val member
    exact values.symm.trans selected
  · intro member
    apply Subtype.ext
    simpa only [member, AtomLayer.val_cast] using values

private def c2668_layerDecode (trace : ODeletionPrefix source target)
    (query : AtomLayer source.layers.bounds) :
    target.incidence.AtomIn
        (target.layers.atomsAt (AtomLayer.cast trace.bounds_eq query)) →
      source.incidence.AtomIn (source.layers.atomsAt query) :=
  fun atom => ⟨trace.retainedAtomEmbedding atom.val,
    (c2668_layer_member_iff trace query atom.val).mp atom.property⟩

private def c2668_layerAtomEquiv (trace : ODeletionPrefix source target)
    (layers : List (AtomLayer source.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl layers)
    (query : AtomLayer source.layers.bounds) (absent : query ∉ layers) :
    source.incidence.AtomIn (source.layers.atomsAt query) ≃
      target.incidence.AtomIn
        (target.layers.atomsAt (AtomLayer.cast trace.bounds_eq query)) := by
  let decode := c2668_layerDecode trace query
  have injective : Function.Injective decode := by
    intro first second same
    apply Subtype.ext
    apply trace.retainedAtomEmbedding.injective
    exact congrArg Subtype.val same
  have surjective : Function.Surjective decode := by
    intro original
    obtain ⟨atom, read⟩ := trace.retainedLayerAtom_survives_of_completed_not_mem
      layers completed query absent original.val
      ((source.layers.mem_atomsAt query original.val).mp original.property)
    have member : atom ∈ target.layers.atomsAt (AtomLayer.cast trace.bounds_eq query) := by
      apply (c2668_layer_member_iff trace query atom).mpr
      rw [read]
      exact original.property
    exact ⟨⟨atom, member⟩, Subtype.ext read⟩
  exact (Equiv.ofBijective decode ⟨injective, surjective⟩).symm

private theorem c2668_layerAtomEquiv_retained (trace : ODeletionPrefix source target)
    (layers : List (AtomLayer source.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl layers)
    (query : AtomLayer source.layers.bounds) (absent : query ∉ layers)
    (atom : source.incidence.AtomIn (source.layers.atomsAt query)) :
    trace.retainedAtomEmbedding
        (c2668_layerAtomEquiv trace layers completed query absent atom).val = atom.val := by
  exact congrArg Subtype.val
    ((c2668_layerAtomEquiv trace layers completed query absent).symm_apply_apply atom)

/-- A completed refinement in OTHER original layers leaves the queried
actual temporal cut's line/collision graph unchanged up to its literal
line naming and the inverse of its actual retained-atom decoder. The
unselected layer may contain cycles and isolated empty lines. -/
def offListLayerCutLineGraphIso (trace : ODeletionPrefix source target)
    (layers : List (AtomLayer source.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl layers)
    (query : AtomLayer source.layers.bounds) (absent : query ∉ layers) :
    FiniteUndirectedMultigraphIso
      ((source.layerCutMoleculeData trace.source_wellFormed query).incidence.lineCollisionGraph
        (source.layerCutMoleculeData_wellFormed
          trace.source_wellFormed query).atomsHaveTwoBottomPorts)
      ((target.layerCutMoleculeData trace.target_wellFormed
        (AtomLayer.cast trace.bounds_eq query)).incidence.lineCollisionGraph
        (target.layerCutMoleculeData_wellFormed trace.target_wellFormed
          (AtomLayer.cast trace.bounds_eq query)).atomsHaveTwoBottomPorts) := by
  let targetLayer := AtomLayer.cast trace.bounds_eq query
  let sourceCut := source.layerCutMoleculeData trace.source_wellFormed query
  let targetCut := target.layerCutMoleculeData trace.target_wellFormed targetLayer
  let sourceWF := source.layerCutMoleculeData_wellFormed trace.source_wellFormed query
  let targetWF := target.layerCutMoleculeData_wellFormed trace.target_wellFormed targetLayer
  let atoms : sourceCut.incidence.Atom ≃ targetCut.incidence.Atom :=
    ((source.layerCutAtomEquivIdentity query).symm.trans
      (c2668_layerAtomEquiv trace layers completed query absent)).trans
        (target.layerCutAtomEquivIdentity targetLayer)
  let lines : sourceCut.incidence.Line ≃ targetCut.incidence.Line :=
    ((source.layerCutLineEquivIdentity query).symm.trans
      (trace.exactLayerLineEquiv query)).trans
        (target.layerCutLineEquivIdentity targetLayer)
  have incidence (atom : sourceCut.incidence.Atom) (line : sourceCut.incidence.Line) :
      targetCut.incidence.AtomOnLine (atoms atom) (lines line) ↔
        sourceCut.incidence.AtomOnLine atom line := by
    let originalAtom := (source.layerCutAtomEquivIdentity query).symm atom
    let originalLine := (source.layerCutLineEquivIdentity query).symm line
    have sourceRead := source.layerCutRawIncidence_atomOnLine_naming_iff
      trace.source_wellFormed query (source.layerCutInitialLinkCount query)
      originalAtom originalLine
    have targetRead := target.layerCutRawIncidence_atomOnLine_naming_iff
      trace.target_wellFormed targetLayer (target.layerCutInitialLinkCount targetLayer)
      (c2668_layerAtomEquiv trace layers completed query absent originalAtom)
      (trace.exactLayerLineEquiv query originalLine)
    calc
      _ ↔ target.incidence.AtomOnLine
          (c2668_layerAtomEquiv trace layers completed query absent originalAtom).val
          (trace.exactLayerLineEquiv query originalLine).val := targetRead
      _ ↔ source.incidence.AtomOnLine originalAtom.val originalLine.val := by
        rw [exactLayerLineEquiv_val, trace.atomOnLine_retainedAtomEmbedding_iff,
          c2668_layerAtomEquiv_retained]
      _ ↔ _ := by
        simpa only [originalAtom, originalLine, Equiv.apply_symm_apply,
          sourceCut, MoleculeData.layerCutMoleculeData_incidence] using sourceRead.symm
  refine { vertexEquiv := lines, edgeEquiv := atoms, endpoints_map := ?_ }
  intro atom
  change targetCut.incidence.lineEndpoints targetWF.atomsHaveTwoBottomPorts (atoms atom) =
    Sym2.map lines (sourceCut.incidence.lineEndpoints sourceWF.atomsHaveTwoBottomPorts atom)
  apply Sym2.ext
  intro line
  rw [targetCut.incidence.mem_lineEndpoints_iff_atomOnLine
    targetWF.linePathWellFormed targetWF.atomsHaveTwoTopPorts targetWF.atomsHaveTwoBottomPorts]
  constructor
  · intro targetOn
    have sourceOn := (incidence atom (lines.symm line)).mp (by
      simpa only [Equiv.apply_symm_apply] using targetOn)
    exact Sym2.mem_map.mpr ⟨lines.symm line,
      (sourceCut.incidence.mem_lineEndpoints_iff_atomOnLine
        sourceWF.linePathWellFormed sourceWF.atomsHaveTwoTopPorts
        sourceWF.atomsHaveTwoBottomPorts atom _).mpr sourceOn,
      lines.apply_symm_apply line⟩
  · rintro targetOn
    obtain ⟨original, originalMember, named⟩ := Sym2.mem_map.mp targetOn
    have originalOn := (sourceCut.incidence.mem_lineEndpoints_iff_atomOnLine
      sourceWF.linePathWellFormed sourceWF.atomsHaveTwoTopPorts
      sourceWF.atomsHaveTwoBottomPorts atom original).mp originalMember
    exact named ▸ (incidence atom original).mpr originalOn

/-- The graph's vertex map is exactly the SAME actual prefix's occurring
line map, conjugated only by the two canonical actual-cut names. -/
theorem offListLayerCutLineGraphIso_vertexEquiv_apply
    (trace : ODeletionPrefix source target)
    (layers : List (AtomLayer source.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl layers)
    (query : AtomLayer source.layers.bounds) (absent : query ∉ layers)
    (line : (source.layerCutMoleculeData trace.source_wellFormed query).incidence.Line) :
    (trace.offListLayerCutLineGraphIso layers completed query absent).vertexEquiv line =
      target.layerCutLineEquivIdentity (AtomLayer.cast trace.bounds_eq query)
        (trace.exactLayerLineEquiv query ((source.layerCutLineEquivIdentity query).symm line)) :=
  rfl

/-- The inverse edge map decodes the SAME final atom through the actual
prefix, not through a cardinality-selected correspondence. This holds for
every actual final cut atom, including mixed C/O layer carriers. -/
theorem offListLayerCutLineGraphIso_edgeEquiv_symm_retained
    (trace : ODeletionPrefix source target)
    (layers : List (AtomLayer source.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl layers)
    (query : AtomLayer source.layers.bounds) (absent : query ∉ layers)
    (atom : (target.layerCutMoleculeData trace.target_wellFormed
      (AtomLayer.cast trace.bounds_eq query)).incidence.Atom) :
    ((source.layerCutAtomEquivIdentity query).symm
        ((trace.offListLayerCutLineGraphIso layers completed query absent).edgeEquiv.symm
          atom)).val =
      trace.retainedAtomEmbedding
        (((target.layerCutAtomEquivIdentity (AtomLayer.cast trace.bounds_eq query)).symm
          atom).val) := by
  change ((source.layerCutAtomEquivIdentity query).symm
      (source.layerCutAtomEquivIdentity query
        ((c2668_layerAtomEquiv trace layers completed query absent).symm
          ((target.layerCutAtomEquivIdentity (AtomLayer.cast trace.bounds_eq query)).symm
            atom)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

end

end Boltzmann.Molecule.ODeletionPrefix
