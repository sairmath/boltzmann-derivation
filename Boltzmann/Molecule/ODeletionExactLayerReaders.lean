module

public import Boltzmann.Molecule.ODeletionAtomLineTransport
public import Boltzmann.Molecule.ExactDefinition320

/-!
# Exact physical-layer line and cluster readers through one actual O-deletion

The actual surgery's particle-line equivalence restricts to every physical
layer, including all occurring empty lines. Its retained atom and layer laws
then preserve and reflect C-adjacency, hence the exact layer-cluster quotient.
No full-source, forest, selected-site, target correspondence or all-C premise
is added. The deleted O need not lie in the selected physical layer.

Complete layer components can split. Their correspondence with the original
auxiliary graph after erasing the deleted O-edge is not asserted here; nor is
cluster recollision preservation, a chosen refinement site or thin layering.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

noncomputable section

variable {source target : MoleculeData}

private theorem c2600_lineOccursAt_map_iff (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds) (line : source.incidence.Line) :
    target.layers.LineOccursAt (deletion.lineEquiv line)
        (AtomLayer.cast deletion.bounds_eq layer) ↔
      source.layers.LineOccursAt line layer := by
  simp only [LayerData.LineOccursAt, deletion.startLayer_map,
    deletion.finishLayer_map, AtomLayer.val_cast, FinishLayer.contains_cast]

/-- Restrict the SAME surgery line equivalence using its exact lifespan
endpoint laws. This includes occurring lines without any surviving atom. -/
def exactLayerLineEquiv (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds) :
    source.ExactLayerLine layer ≃
      target.ExactLayerLine (AtomLayer.cast deletion.bounds_eq layer) :=
  deletion.lineEquiv.subtypeEquiv fun line => by
    rw [source.layers.mem_linesOccurringAt, target.layers.mem_linesOccurringAt]
    exact (c2600_lineOccursAt_map_iff deletion layer line).symm

/-- No new forward line name is chosen by the restriction. -/
@[simp] theorem exactLayerLineEquiv_val (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds) (line : source.ExactLayerLine layer) :
    (deletion.exactLayerLineEquiv layer line).val = deletion.lineEquiv line.val :=
  rfl

/-- The restricted inverse is the SAME actual inverse particle-line map. -/
@[simp] theorem exactLayerLineEquiv_symm_val (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (line : target.ExactLayerLine (AtomLayer.cast deletion.bounds_eq layer)) :
    ((deletion.exactLayerLineEquiv layer).symm line).val =
      deletion.lineEquiv.symm line.val :=
  rfl

/-- Exact physical-layer membership and incidence for the SAME retained
atom and the SAME occurring line, with neither law supplied by the caller. -/
theorem atomOnExactLayerLine_atomEquiv_iff (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (atom : RetainedODeletionAtom deletion.site)
    (line : source.ExactLayerLine layer) :
    (target.layers.atomLayer (deletion.atomEquiv atom) =
        AtomLayer.cast deletion.bounds_eq layer ∧
      target.incidence.AtomOnLine (deletion.atomEquiv atom)
        (deletion.exactLayerLineEquiv layer line).val) ↔
    (source.layers.atomLayer atom.val = layer ∧
      source.incidence.AtomOnLine atom.val line.val) := by
  have layer_iff : target.layers.atomLayer (deletion.atomEquiv atom) =
        AtomLayer.cast deletion.bounds_eq layer ↔
      source.layers.atomLayer atom.val = layer := by
    rw [deletion.atomLayer_map]
    constructor
    · intro equal
      apply Subtype.ext
      have values := congrArg Subtype.val equal
      simpa only [AtomLayer.val_cast] using values
    · exact congrArg (AtomLayer.cast deletion.bounds_eq)
  exact and_congr layer_iff (deletion.atomOnLine_atomEquiv_iff atom line.val)

/-- C-adjacency in the actual target layer is exactly original C-adjacency.
All original C-atoms survive because the unique removed atom is an O. -/
theorem exactLayerCAdjacent_iff (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (first second : source.ExactLayerLine layer) :
    target.ExactLayerCAdjacent (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerLineEquiv layer first)
        (deletion.exactLayerLineEquiv layer second) ↔
      source.ExactLayerCAdjacent layer first second := by
  constructor
  · rintro ⟨targetAtom, inLayer, kind, firstOn, secondOn⟩
    obtain ⟨atom, rfl⟩ := deletion.atomEquiv.surjective targetAtom
    have read := (deletion.atomOnExactLayerLine_atomEquiv_iff layer atom first).mp
      ⟨inLayer, firstOn⟩
    refine ⟨atom.val, read.1, (deletion.atomKind_map atom).symm.trans kind,
      read.2, ?_⟩
    exact (deletion.atomOnLine_atomEquiv_iff atom second.val).mp secondOn
  · rintro ⟨atom, inLayer, kind, firstOn, secondOn⟩
    have different : atom ≠ deletion.site.atom := by
      intro equal
      have contradiction := kind
      rw [equal, deletion.site.isO] at contradiction
      cases contradiction
    let retained : RetainedODeletionAtom deletion.site := ⟨atom, different⟩
    have read := (deletion.atomOnExactLayerLine_atomEquiv_iff layer retained first).mpr
      ⟨inLayer, firstOn⟩
    refine ⟨deletion.atomEquiv retained, read.1,
      (deletion.atomKind_map retained).trans kind, read.2, ?_⟩
    exact (deletion.atomOnLine_atomEquiv_iff retained second.val).mpr secondOn

private theorem c2600_eqvGen_map
    {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (map : α → β) (preserves : ∀ a b, r a b → s (map a) (map b))
    {a b : α} (connected : Relation.EqvGen r a b) :
    Relation.EqvGen s (map a) (map b) := by
  induction connected with
  | rel a b adjacent => exact Relation.EqvGen.rel _ _ (preserves a b adjacent)
  | refl => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ firstIH secondIH =>
      exact Relation.EqvGen.trans _ _ _ firstIH secondIH

/-- Generated C-connectivity is preserved AND reflected through the actual
layer-line equivalence, including reflexive atom-free cluster cases. -/
theorem exactSameLayerCluster_iff (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (first second : source.ExactLayerLine layer) :
    target.ExactSameLayerCluster (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerLineEquiv layer first)
        (deletion.exactLayerLineEquiv layer second) ↔
      source.ExactSameLayerCluster layer first second := by
  let lines := deletion.exactLayerLineEquiv layer
  constructor
  · intro connected
    have reflects : ∀ a b : target.ExactLayerLine (AtomLayer.cast deletion.bounds_eq layer),
        target.ExactLayerCAdjacent (AtomLayer.cast deletion.bounds_eq layer) a b →
          source.ExactLayerCAdjacent layer (lines.symm a) (lines.symm b) := by
      intro a b adjacent
      apply (deletion.exactLayerCAdjacent_iff layer (lines.symm a) (lines.symm b)).mp
      change target.ExactLayerCAdjacent (AtomLayer.cast deletion.bounds_eq layer)
        (lines (lines.symm a)) (lines (lines.symm b))
      simpa only [Equiv.apply_symm_apply] using adjacent
    have result : Relation.EqvGen (source.ExactLayerCAdjacent layer)
        (lines.symm (lines first)) (lines.symm (lines second)) :=
      c2600_eqvGen_map lines.symm reflects connected
    simpa only [MoleculeData.ExactSameLayerCluster, Equiv.symm_apply_apply] using result
  · intro connected
    exact c2600_eqvGen_map lines
      (fun a b adjacent => (deletion.exactLayerCAdjacent_iff layer a b).mpr adjacent)
      connected

/-- The exact physical-layer cluster quotient is carried by the SAME
occurring-line equivalence; this is not a complete-component equivalence. -/
def exactLayerClusterEquiv (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds) :
    source.ExactLayerCluster layer ≃
      target.ExactLayerCluster (AtomLayer.cast deletion.bounds_eq layer) :=
  Quotient.congr (deletion.exactLayerLineEquiv layer) fun first second =>
    (deletion.exactSameLayerCluster_iff layer first second).symm

/-- Cluster ownership of every original occurring line commutes literally
with the actual surgery line map, without selecting another representative. -/
@[simp] theorem exactLayerClusterEquiv_clusterOfLine
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (line : source.ExactLayerLine layer) :
    deletion.exactLayerClusterEquiv layer (source.exactLayerClusterOfLine layer line) =
      target.exactLayerClusterOfLine (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerLineEquiv layer line) :=
  rfl

end

end Boltzmann.Molecule.ODeletion
