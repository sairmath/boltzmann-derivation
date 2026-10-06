module

public import Boltzmann.HardSphere.Section5TopologicalRerooting
public import Boltzmann.HardSphere.Section5OriginalCreationTraceConstruction

/-!
# Exact original creation traces under fixed physical rerooting

The existing reroot operation changes only finish markers. Every creation
site, edge map, original overlap tag and schedule is retained. This is the
structural link from the constructed all-root representative to the paper's
fixed external root set, without summing over root markings.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
noncomputable section

/-- Apply the existing physical reroot operation to one genuine O creation. -/
def LabeledOCreation.reroot {source target : LabeledMolecule}
    (created : LabeledOCreation source target) (roots : Finset ℕ) :
    LabeledOCreation (definition57RerootLabeledMolecule source roots)
      (definition57RerootLabeledMolecule target roots) where
  creation := {
    created.creation with
    sourceWellFormed := definition57RerootMoleculeData_wellFormed target roots
    targetWellFormed := definition57RerootMoleculeData_wellFormed source roots
    finishLayer_map := by
      intro line
      change (if source.labels (created.creation.lineEquiv line) ∈ roots
        then FinishLayer.rootSentinel else .physical source.data.layers.bounds.top) =
          FinishLayer.cast created.creation.bounds_eq
            (if target.labels line ∈ roots then .rootSentinel else .physical target.data.layers.bounds.top)
      apply FinishLayer.exactCode_injective
      rw [FinishLayer.exactCode_cast, ← created.label_map line]
      split_ifs
      · rfl
      · exact congrArg (fun bounds : LayerBounds => some bounds.ellHi) created.creation.bounds_eq.symm }
  labels_eq := created.labels_eq

/-- Reroot a genuine creation chain at one fixed external physical label set. -/
def LabeledOCreationChain.reroot {source target : LabeledMolecule}
    (chain : LabeledOCreationChain source target) (roots : Finset ℕ) :
    LabeledOCreationChain (definition57RerootLabeledMolecule source roots)
      (definition57RerootLabeledMolecule target roots) := by
  induction chain with
  | nil => exact .nil
  | snoc prior created ih => exact ih.snoc (LabeledOCreation.reroot created roots)

/-- Rerooting retains every original final-to-base edge identity. -/
theorem LabeledOCreationChain.reroot_edgeToStart {source target : LabeledMolecule}
    (chain : LabeledOCreationChain source target) (roots : Finset ℕ)
    (edge : target.data.incidence.Edge) :
    (chain.reroot roots).edgeToStart edge = chain.edgeToStart edge := by
  induction chain with
  | nil => rfl
  | snoc prior created ih => exact ih (created.creation.edgeMap edge)

/-- Rerooting retains the exact original lower-branch pair list, including its order. -/
theorem LabeledOCreationChain.reroot_originalEdgePairs {source target : LabeledMolecule}
    (chain : LabeledOCreationChain source target) (roots : Finset ℕ) :
    (chain.reroot roots).originalEdgePairs = chain.originalEdgePairs := by
  induction chain with
  | nil => rfl
  | snoc prior created ih =>
      change (prior.reroot roots).originalEdgePairs ++
        [Sym2.mk ((prior.reroot roots).edgeToStart created.creation.firstReplacement)
          ((prior.reroot roots).edgeToStart created.creation.secondReplacement)] = _
      rw [ih, reroot_edgeToStart, reroot_edgeToStart]
      rfl

/-- Rerooting keeps the exact original schedule list. -/
def Definition510OverlapSchedule.reroot
    {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)}
    (schedule : Definition510OverlapSchedule base G) (roots : Finset ℕ) :
    Definition510OverlapSchedule (Section5ActualAE.Topological.rerootFullC base roots) G where
  orderedOverlaps := schedule.orderedOverlaps
  nodup := schedule.nodup
  toFinset_eq := schedule.toFinset_eq

private def rerootTaggedChain
    {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {target : LabeledMolecule}
    {chain : LabeledOCreationChain (definition510BaseLabeledMolecule base) target}
    {ordered : List (Definition510PossibleOverlap base)}
    (tagged : Definition510TaggedCreationChain base chain ordered) (roots : Finset ℕ) :
    Definition510TaggedCreationChain (Section5ActualAE.Topological.rerootFullC base roots)
      (chain.reroot roots) ordered := by
  induction tagged with
  | nil => exact .nil
  | @snoc current final chain ordered tagged overlap created first second ih =>
      exact ih.snoc overlap (LabeledOCreation.reroot created roots)
        ((chain.reroot_edgeToStart roots created.creation.firstReplacement).trans first)
        ((chain.reroot_edgeToStart roots created.creation.secondReplacement).trans second)

/-- The original tagged trace survives fixed rerooting with exactly the
same selected overlaps and creation schedule. -/
def Definition510CreationTrace.reroot
    {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)} {schedule : Definition510OverlapSchedule base G}
    {target : LabeledMolecule} (trace : Definition510CreationTrace base G schedule target)
    (roots : Finset ℕ) :
    Definition510CreationTrace (Section5ActualAE.Topological.rerootFullC base roots) G
      (schedule.reroot roots) (definition57RerootLabeledMolecule target roots) where
  chain := trace.chain.reroot roots
  tagged := rerootTaggedChain trace.tagged roots

end
end Boltzmann.HardSphere
