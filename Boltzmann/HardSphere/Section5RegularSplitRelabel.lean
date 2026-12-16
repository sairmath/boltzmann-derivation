module

public import Boltzmann.HardSphere.Definition537TaggedCreationChainRelabel
public import Boltzmann.HardSphere.Section5RetainedPenroseOperatorRelabel

/-!
# Original regular creation splits after nonroot relabeling

The existing retagging already transports every genuine surgery, including
orientation changes. Package its same pair list as the original schedule,
retain the exact bounded physical base, and use the independently recomputed
regular selection forest. The existing canonical restriction then constructs
a genuine target split, without a created-range invariance premise.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell s : ℕ} {sigma : Equiv.Perm ℕ}
  (admissible : Definition537AmbientNormalizationPermutation N s sigma)

/-- Relabel the original duplicate-free overlap schedule by the established
physical pair equivalence, retaining its original chronological list. -/
def relabeledOverlapSchedule {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)} (schedule : Definition510OverlapSchedule base G) :
    Definition510OverlapSchedule (definition537RelabelFullOneLayerCMolecule admissible base)
      (G.map (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding) where
  orderedOverlaps := schedule.orderedOverlaps.map (definition510PossibleOverlapRelabelEquiv admissible base)
  nodup := schedule.nodup.map (definition510PossibleOverlapRelabelEquiv admissible base).injective
  toFinset_eq := by
    calc
      _ = schedule.orderedOverlaps.toFinset.map (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding := by
        ext overlap
        simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.toEmbedding_apply]
      _ = _ := congrArg (fun edges => edges.map (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding)
        schedule.toFinset_eq

/-- The existing genuine tagged-chain transport gives an original trace
on the relabeled literal target and the same chronological schedule. -/
def relabeledCreationTrace {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)} {schedule : Definition510OverlapSchedule base G}
    {target : LabeledMolecule} (trace : Definition510CreationTrace base G schedule target) :
    Definition510CreationTrace (definition537RelabelFullOneLayerCMolecule admissible base)
      (G.map (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding)
      (relabeledOverlapSchedule admissible schedule) (target.postcomposeLabels sigma) :=
  let moved := definition510TaggedCreationChainRelabel admissible trace.tagged
  ⟨moved.relabeledChain, moved.tagged⟩

/-- Neither particle nor recollision bounds depend on ambient label names;
the original full physical no-link base is preserved literally. -/
def relabeledPhysicalBase {parameters : Definition57Parameters}
    (base : Definition510Equation525PhysicalBase N ell parameters) :
    Definition510Equation525PhysicalBase N ell parameters :=
  ⟨⟨⟨definition53RelabelOneLayerCMolecule admissible.toParticleLabelPerm base.1.1.1, base.1.1.2⟩,
    definition53RelabelOneLayerCMolecule_particleSet_full admissible.toParticleLabelPerm base.1.1.1 base.1.2⟩,
    base.2⟩

variable {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (preserving : Definition510RootedComponentLabelOrderPreserving
    (sigma := sigma) (retainedBaseOriginal split) s_le_N split.source.2.1.1)

/-- A genuine original regular source split after the physical action,
constructed from existing retagging and canonical component restrictions. -/
def regularRelabeledSplit : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N := by
  let base := relabeledPhysicalBase admissible split.source.1
  let F := definition510RelabelRegularSelectionForest (retainedBaseOriginal split) s_le_N admissible
    split.two_le_Lambda split.source.2.1 small preserving
  let schedule := relabeledOverlapSchedule admissible split.schedule
  let trace := relabeledCreationTrace admissible split.trace
  let source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N :=
    ⟨base, F, split.source.2.2.1.postcomposeLabels sigma, schedule, ⟨trace⟩⟩
  exact definition510Equation526PhysicalCanonicalSplitBoundary source split.two_le_Lambda schedule trace

/-- The constructed target split has the exact original strict regularity. -/
theorem regularRelabeledSplit_small :
    (definition510RootedTruncatedPenroseData
      (retainedBaseOriginal (regularRelabeledSplit admissible split small preserving)) s_le_N).AllRootComponentsSmall
      parameters.Lambda (regularRelabeledSplit admissible split small preserving).source.2.1.1 :=
  definition510RelabelRegularSelectionForest_small (retainedBaseOriginal split) s_le_N admissible
    split.two_le_Lambda split.source.2.1 small preserving

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
