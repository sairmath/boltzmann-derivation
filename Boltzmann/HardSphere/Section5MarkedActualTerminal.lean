module

public import Boltzmann.HardSphere.Section5MarkedActualAllowedProduct
public import Boltzmann.HardSphere.Section5RetainedCanonicalBase
public import Boltzmann.Molecule.CanonicalComponentRestrictionFlatteningPhysical
public import Boltzmann.HardSphere.Section5ActualRealizedPairFactors

/-!
# Marked component terminals on the actual canonical source split

Only the canonical source presentation used by the actual native operator
is considered. The existing restriction flattening and complete-deletion
normal form identify each original marked component's terminal with the
physical C-base used by its actual AL-prime multiplier. No arbitrary stored
reconstruction or legacy dynamics realization is introduced.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)

private abbrev canonical := canonicalSourceSplit split
private abbrev retained := (canonical split).retainedOwnerMolecule small
private abbrev Part := Option (Definition514SingleRoot (retained split small) Hprev)
local notation "original" => sourceOriginalOneLayer split
local notation "sourceBase" => retainedBaseOriginal split
local notation "data" => definition510RootedTruncatedPenroseData sourceBase s_le_N
local notation "outer" => split.trace.targetRetainedComponents s_le_N

/-- Flatten the original marked component selection to the same created source. -/
def markedActualOriginalComponents (part : Part split small Hprev) :
    Finset (original).molecule.data.incidence.MoleculeComponent :=
  canonicalComponentRestrictionFlatteningComponents (original).molecule.wellFormed outer
    (definition514ActualComponentSet (retained split small) Hprev part)

private theorem originalComponents_mem (part : Part split small Hprev)
    (component : (original).molecule.data.incidence.MoleculeComponent) :
    component ∈ markedActualOriginalComponents split small Hprev part ↔
      component ∈ outer ∧
        (canonical split).actualGraphComponentOwner small Hprev
          (split.trace.targetComponentEquivRootedGraphComponent s_le_N component) = part := by
  let restriction := (canonical split).realization.retainedRestriction
  constructor
  · intro member
    obtain ⟨inner, selected, same⟩ := Finset.mem_map.mp member
    change (restriction.moleculeComponentEquivSelectedSource inner).1 = component at same
    subst component
    refine ⟨(restriction.moleculeComponentEquivSelectedSource inner).2, ?_⟩
    exact ((canonical split).actualGraphComponentOwner_retainedComponent_eq_iff small Hprev inner part).mpr selected
  · rintro ⟨member, owned⟩
    let inner := restriction.moleculeComponentEquivSelectedSource.symm ⟨component, member⟩
    have read : (restriction.moleculeComponentEquivSelectedSource inner).1 = component :=
      congrArg Subtype.val (restriction.moleculeComponentEquivSelectedSource.apply_symm_apply ⟨component, member⟩)
    apply Finset.mem_map.mpr
    refine ⟨inner, ?_, read⟩
    apply ((canonical split).actualGraphComponentOwner_retainedComponent_eq_iff small Hprev inner part).mp
    change (canonical split).actualGraphComponentOwner small Hprev
      (split.trace.targetComponentEquivRootedGraphComponent s_le_N
        (restriction.moleculeComponentEquivSelectedSource inner).1) = part
    rw [read]
    exact owned

private theorem graph_edge_read (edge : (original).molecule.data.incidence.Edge) :
    split.trace.targetComponentEquivRootedGraphComponent s_le_N
        ((original).molecule.data.incidence.moleculeComponentOfEdge edge) =
      ((data).graphAt split.source.2.1.1).componentOf
        (sourceBase.1.data.incidence.moleculeComponentOfEdge (split.trace.edgeToBase edge)) := by
  have read := split.trace.targetComponentEquivRootedGraphComponent_componentOfCluster s_le_N
    ((original).molecule.data.incidence.deletedClusterOfEdge edge)
  change _ = ((data).graphAt split.source.2.1.1).componentOf
    (definition510BaseDeletedClusterEquiv sourceBase
      (split.trace.chain.deletedClusterEquiv.symm ((original).molecule.data.incidence.deletedClusterOfEdge edge))) at read
  erw [split.trace.chain.deletedClusterEquiv_symm_deletedClusterOfEdge,
    definition510BaseDeletedClusterEquiv_apply_edge] at read
  exact read

private theorem originalComponents_edge_iff (part : Part split small Hprev)
    (edge : (original).molecule.data.incidence.Edge) :
    (original).molecule.data.EdgeInMoleculeComponents (markedActualOriginalComponents split small Hprev part) edge ↔
      sourceBase.1.data.EdgeInMoleculeComponents
        (markedActualBaseRegion (canonical split) small Hprev part)
        (definition57AllODeletionEdgeMap split.trace.allODeletion edge) := by
  have sameEdge := split.trace.chain.allODeletionEdgeMap_eq_edgeToStart sourceBase.1.isCMolecule
  change definition57AllODeletionEdgeMap split.trace.allODeletion = split.trace.edgeToBase at sameEdge
  change _ ∈ markedActualOriginalComponents split small Hprev part ↔ _
  rw [originalComponents_mem]
  have rooted := sourceOriginal_retained_edge_iff split edge
  change _ ∈ outer ↔ _ ∈ retainedBaseRegion split at rooted
  erw [rooted, graph_edge_read]
  change _ ↔ _ ∈ retainedBaseRegion split ∩ (data).ownedComponentRegion split.source.2.1.1
    ((canonical split).actualGraphComponentOwner small Hprev) part
  rw [Finset.mem_inter, (data).mem_ownedComponentRegion_iff, sameEdge]

/-- Complete deletion of the flattened marked slot selects exactly its
actual original C-base region, with no residual or endpoint exception. -/
theorem markedActualTerminalComponentSet (part : Part split small Hprev) :
    split.trace.allODeletion.selectedComponentSet (markedActualOriginalComponents split small Hprev part) =
      markedActualBaseRegion (canonical split) small Hprev part := by
  ext component
  induction component using Quotient.inductionOn with
  | _ targetEdge =>
      obtain ⟨sourceEdge, read⟩ := split.trace.allODeletion.edgeMap_surjective targetEdge
      change sourceBase.1.data.incidence.moleculeComponentOfEdge targetEdge ∈ _ ↔
        sourceBase.1.data.incidence.moleculeComponentOfEdge targetEdge ∈ _
      rw [← read]
      exact (split.trace.allODeletion.selectedComponentSet_edge_mem_iff
        (markedActualOriginalComponents split small Hprev part) sourceEdge).trans
        (originalComponents_edge_iff split small Hprev part sourceEdge)

variable (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private def stableRetainedIso : PhysicalLabeledMoleculeIso
    (retainedCanonicalOneLayer split).molecule (retained split small).1 :=
  (canonical split).realization.retainedPhysicalIsoRetainedWithExternalRoots
    (definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots _ roots)

/-- The actual marked component is the flattened source restriction, with
its already correct paper root markers and all physical labels preserved. -/
def markedActualFlattenPhysicalIso (part : Part split small Hprev) :
    PhysicalLabeledMoleculeIso
      (definition514ActualComponentOneLayerMolecule (retained split small) Hprev part).molecule
      (canonicalComponentRestrictionLabeledMolecule (original).molecule
        (markedActualOriginalComponents split small Hprev part)) := by
  let iso := (stableRetainedIso split small roots).symm
  let selected := definition514ActualComponentSet (retained split small) Hprev part
  have components : iso.exactComponentEquiv = Equiv.refl _ := by
    ext component
    induction component using Quotient.inductionOn with
    | _ edge => rfl
  have same : selected.map iso.exactComponentEquiv.toEmbedding = selected := by
    rw [components]
    exact Finset.map_refl
  let inside := iso.canonicalComponentRestrictionPhysicalIsoOfMapEq selected selected same
  let flattened := canonicalComponentRestrictionFlatteningPhysicalIso
    (original).molecule outer selected
  cases part with
  | none => exact inside.trans flattened
  | some root => exact inside.trans flattened

private def flatDeletion (part : Part split small Hprev) :
    AllODeletedCMolecule (canonicalComponentRestrictionLabeledMolecule (original).molecule
      (markedActualOriginalComponents split small Hprev part)).data :=
  let chain := split.trace.allODeletion.componentRestrictionChain
    (markedActualOriginalComponents split small Hprev part)
  ⟨chain.localTarget, chain.localDeletion⟩

/-- The complete deletion actually supplied to the marked operator. It is
constructed from the original chain through the proved flattening map. -/
def markedActualDeletion (part : Part split small Hprev) :
    AllODeletedCMolecule
      (definition514ActualComponentOneLayerMolecule (retained split small) Hprev part).molecule.data :=
  let transported := AllODeletion.transportSourceIso
    (markedActualFlattenPhysicalIso split small Hprev roots part).dataIso
    (flatDeletion split small Hprev part).deletion
  ⟨transported.transportedTarget, transported.transported⟩

private def flatTerminalPhysicalIso (part : Part split small Hprev) :
    PhysicalLabeledMoleculeIso
      ((flatDeletion split small Hprev part).deletion.physicalLabeledTarget
        (canonicalComponentRestrictionLabeledMolecule (original).molecule
          (markedActualOriginalComponents split small Hprev part)))
      (markedActualCBase (canonical split) small Hprev part) := by
  let compared := split.trace.allODeletion.restrictedPhysicalNormalFormComparison
    (original).molecule (markedActualOriginalComponents split small Hprev part)
    (flatDeletion split small Hprev part).deletion
  let corrected : PhysicalLabeledMoleculeIso
      ((flatDeletion split small Hprev part).deletion.physicalLabeledTarget
        (canonicalComponentRestrictionLabeledMolecule (original).molecule
          (markedActualOriginalComponents split small Hprev part)))
      (canonicalComponentRestrictionLabeledMolecule
        (split.trace.allODeletion.physicalLabeledTarget (original).molecule)
        (markedActualBaseRegion (canonical split) small Hprev part)) :=
    by
      have renamed := compared
      erw [markedActualTerminalComponentSet split small Hprev part] at renamed
      exact renamed
  refine ⟨corrected.dataIso, ?_⟩
  intro line
  have read := corrected.label_map line
  have terminalRead (originalLine : sourceBase.1.data.incidence.Line) :
      (original).molecule.labels (split.trace.allODeletion.lineEquiv.symm originalLine) =
        definition510BaseLineLabeling sourceBase originalLine := by
    have result := split.trace.label_allODeletion_lineEquiv (split.trace.allODeletion.lineEquiv.symm originalLine)
    rw [Equiv.apply_symm_apply] at result
    exact result
  change (original).molecule.labels (split.trace.allODeletion.lineEquiv.symm
    ((canonicalComponentRestrictionRealization (definition510BaseLabeledMolecule sourceBase).wellFormed
      (markedActualBaseRegion (canonical split) small Hprev part)).lineEquiv.symm
      (corrected.dataIso.incidenceIso.lineEquiv line)).1) = _ at read
  rw [terminalRead] at read
  exact read

/-- The actual marked component's own constructed terminal is precisely the
physical C-base used by its recomputed AL-prime multiplier. -/
def markedActualTerminalPhysicalIso (part : Part split small Hprev) :
    PhysicalLabeledMoleculeIso
      ((markedActualDeletion split small Hprev roots part).deletion.physicalLabeledTarget
        (definition514ActualComponentOneLayerMolecule (retained split small) Hprev part).molecule)
      (markedActualCBase (canonical split) small Hprev part) := by
  let flattened := markedActualFlattenPhysicalIso split small Hprev roots part
  let deletion := (flatDeletion split small Hprev part).deletion
  let moved := AllODeletion.transportSourceIso flattened.dataIso deletion
  let physical : PhysicalLabeledMoleculeIso
      ((markedActualDeletion split small Hprev roots part).deletion.physicalLabeledTarget
        (definition514ActualComponentOneLayerMolecule (retained split small) Hprev part).molecule)
      (deletion.physicalLabeledTarget (canonicalComponentRestrictionLabeledMolecule (original).molecule
        (markedActualOriginalComponents split small Hprev part))) := {
    dataIso := moved.targetIso
    label_map := by
      intro line
      let before := moved.transported.lineEquiv.symm line
      have read := moved.lineEquiv_map before
      rw [Equiv.apply_symm_apply] at read
      change _ = _ at read
      change (canonicalComponentRestrictionLabeledMolecule (original).molecule
          (markedActualOriginalComponents split small Hprev part)).labels
          (deletion.lineEquiv.symm (moved.targetIso.incidenceIso.lineEquiv line)) = _
      rw [read, Equiv.symm_apply_apply]
      exact flattened.label_map before }
  exact physical.trans (flatTerminalPhysicalIso split small Hprev part)

private theorem flatTerminalPhysicalIso_edge (part : Part split small Hprev)
    (edge : (canonicalComponentRestrictionLabeledMolecule (original).molecule
      (markedActualOriginalComponents split small Hprev part)).data.incidence.Edge) :
    ((canonicalComponentRestrictionRealization (definition510BaseLabeledMolecule sourceBase).wellFormed
        (markedActualBaseRegion (canonical split) small Hprev part)).edgeEquiv.symm
      ((flatTerminalPhysicalIso split small Hprev part).dataIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap (flatDeletion split small Hprev part).deletion edge))).1 =
      definition57AllODeletionEdgeMap split.trace.allODeletion
        ((canonicalComponentRestrictionRealization (original).molecule.wellFormed
          (markedActualOriginalComponents split small Hprev part)).edgeEquiv.symm edge).1 := by
  let compared := split.trace.allODeletion.restrictedPhysicalNormalFormComparison
    (original).molecule (markedActualOriginalComponents split small Hprev part)
    (flatDeletion split small Hprev part).deletion
  have retarget := canonicalRestrictionPhysicalIso_retarget_edge_decode
    (ambient := split.trace.allODeletion.physicalLabeledTarget (original).molecule)
    (markedActualTerminalComponentSet split small Hprev part) compared
    (definition57AllODeletionEdgeMap (flatDeletion split small Hprev part).deletion edge)
  have ancestry := split.trace.allODeletion.restrictedNormalFormComparison_source_edge
    (markedActualOriginalComponents split small Hprev part)
    (flatDeletion split small Hprev part).deletion edge
  apply Eq.trans _ ancestry
  unfold flatTerminalPhysicalIso
  exact retarget

/-- The same physical terminal isomorphism preserves the literal original
raw-edge ancestor, through the actual deletion and flattened source decoder. -/
theorem markedActualTerminalPhysicalIso_edge (part : Part split small Hprev)
    (edge : (definition514ActualComponentOneLayerMolecule (retained split small) Hprev part).molecule.data.incidence.Edge) :
    ((canonicalComponentRestrictionRealization (definition510BaseLabeledMolecule sourceBase).wellFormed
        (markedActualBaseRegion (canonical split) small Hprev part)).edgeEquiv.symm
      ((markedActualTerminalPhysicalIso split small Hprev roots part).dataIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap (markedActualDeletion split small Hprev roots part).deletion edge))).1 =
      definition57AllODeletionEdgeMap split.trace.allODeletion
        ((canonicalComponentRestrictionRealization (original).molecule.wellFormed
          (markedActualOriginalComponents split small Hprev part)).edgeEquiv.symm
          ((markedActualFlattenPhysicalIso split small Hprev roots part).dataIso.incidenceIso.edgeEquiv edge)).1 := by
  let flattened := markedActualFlattenPhysicalIso split small Hprev roots part
  let deletion := (flatDeletion split small Hprev part).deletion
  let moved := AllODeletion.transportSourceIso flattened.dataIso deletion
  change ((canonicalComponentRestrictionRealization (definition510BaseLabeledMolecule sourceBase).wellFormed
    (markedActualBaseRegion (canonical split) small Hprev part)).edgeEquiv.symm
    ((flatTerminalPhysicalIso split small Hprev part).dataIso.incidenceIso.edgeEquiv
      (moved.targetIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap moved.transported edge)))).1 = _
  rw [AllODeletion.transportSourceIso_edgeMap]
  exact flatTerminalPhysicalIso_edge split small Hprev part (flattened.dataIso.incidenceIso.edgeEquiv edge)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
