module

public import Boltzmann.HardSphere.Section5DiscardedActualBody
public import Boltzmann.HardSphere.Section5RestrictedCOriginalRestriction

/-!
# The original discarded geometric flow is the actual subset flow on BODY

Original component indices and labels remain unchanged. The existing
actual restriction theorem and original geometric history theorem compare
each coordinate, while every complementary coordinate stays fixed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open scoped NNReal
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

local notation "base" => retainedBaseOriginal split
local notation "region" => discardedBaseRegion split
local notation "M" => restrictedCBaseMolecule base region
local notation "family" => definition55CanonicalIndexedComponentFamily base

/-- The original finite index of a genuine component of the discarded base. -/
def discardedOriginalComponentIndex (component : (M).data.incidence.MoleculeComponent) :
    Fin (definition55AmbientComponentCount base) :=
  definition46ParticleLabelEquivFin _ ((definition55AmbientComponentEnumeration base).symm
    (restrictedCComponentEquiv base region component).1)

theorem discardedOriginalComponentIndex_read (component : (M).data.incidence.MoleculeComponent) :
    (family).componentAtFin (discardedOriginalComponentIndex split component) =
      definition55CanonicalComponentMolecule base (restrictedCComponentEquiv base region component).1 := by
  change definition55CanonicalComponentMolecule base
    ((definition55AmbientComponentEnumeration base) ((definition46ParticleLabelEquivFin _).symm
      ((definition46ParticleLabelEquivFin _) ((definition55AmbientComponentEnumeration base).symm _)))) = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem discardedOriginalComponentIndex_mem (component : (M).data.incidence.MoleculeComponent) :
    discardedOriginalComponentIndex split component ∈ Finset.univ \ sourceRetainedComponentIndices split.source := by
  rw [discardedOriginalComponentIndex, sourceDiscardedIndex_mem_iff split, Equiv.apply_symm_apply]
  exact (restrictedCComponentEquiv base region component).2

theorem discardedOriginalComponentIndex_covers
    (index : Fin (definition55AmbientComponentCount base))
    (member : index ∈ Finset.univ \ sourceRetainedComponentIndices split.source) :
    ∃ component : (M).data.incidence.MoleculeComponent, discardedOriginalComponentIndex split component = index := by
  let original := definition55AmbientComponentEnumeration base ((definition46ParticleLabelEquivFin _).symm index)
  have selected : original ∈ region := by
    apply (sourceDiscardedIndex_mem_iff split ((definition46ParticleLabelEquivFin _).symm index)).mp
    simpa only [Equiv.apply_symm_apply] using member
  refine ⟨(restrictedCComponentEquiv base region).symm ⟨original, selected⟩, ?_⟩
  simp only [discardedOriginalComponentIndex, Equiv.apply_symm_apply, original, Equiv.symm_apply_apply]

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private theorem subsetFlow_line (molecule : Definition53OneLayerCMolecule N ell)
    (query : ℝ≥0) (initial : Definition51FullConfiguration d N) (line : molecule.data.incidence.Line) :
    actualSubsetExtendedFlow molecule.particleSet hd positive parameters.Lambda parameters.Gamma query initial
        (molecule.particleLabel line) =
      moleculePartialTrajectory hd positive parameters.Lambda parameters.Gamma molecule initial query (Identity.equivFin line) := by
  rw [actualSubsetExtendedFlow, definition512ExtendedConfigurationMap_apply_mem
    _ _ _ _ (molecule.particleLabel_mem line)]
  change subsetRawTrajectory hd positive parameters.Lambda parameters.Gamma molecule.particleSet
    (definition51RestrictConfiguration molecule.particleSet initial) query
    ((Fintype.equivFin (Definition51SubsetLabel molecule.particleSet)) (molecule.lineLabelEquiv line)) = _
  simp only [moleculePartialTrajectory, finiteLabelConfigurationEquiv, Equiv.symm_mk,
    Equiv.coe_fn_mk, Definition53OneLayerCMolecule.lineToSubsetIndexEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply]

/-- On the actual discarded BODY, the SAME original geometric subproduct
equals the actual extended subset dynamics throughout the closed interval.
The input conull set precedes all query times, and all outside labels agree. -/
theorem ae_sourceDiscardedGeometricFlow_eq_actualSubset (capPositive : 1 ≤ parameters.Lambda) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1 M initial →
      ∀ query : ℝ≥0, query ≤ tau.1 →
        sourceDiscardedGeometricFlow hd positive tau split.source query initial =
          actualSubsetExtendedFlow (M).particleSet hd positive parameters.Lambda parameters.Gamma query initial := by
  have geometries : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ component : base.1.data.incidence.MoleculeComponent,
        actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
          (definition55CanonicalComponentMolecule base component) initial →
        ∀ query ≤ tau.1,
          componentGeometricTrajectory hd positive tau (definition55CanonicalComponentMolecule base component) initial query =
            moleculePartialTrajectory hd positive parameters.Lambda parameters.Gamma
              (definition55CanonicalComponentMolecule base component) initial query :=
    ae_all_iff.mpr (fun component => ae_componentPartialTrajectory_eq_geometricTrajectory hd positive tau
      (definition55CanonicalComponentMolecule base component) parameters.Lambda parameters.Gamma capPositive)
  filter_upwards [geometries,
    ae_restrictedC_originalComponent_trajectory base region hd positive parameters.Lambda parameters.Gamma,
    (actualSubsetPhysicalOutput_quasiMeasurePreserving (d := d) (M).particleSet).ae
      (ae_restrictedC_event_iff_selectedOriginalConditions base region hd positive parameters.Lambda parameters.Gamma tau),
    ae_subsetNormalizedMolecule_event hd positive parameters.Lambda parameters.Gamma M]
    with initial geometric restriction conditions normalized
  intro body query bounded
  have originalConditions := (conditions initial rfl).mp ((normalized tau.1).mpr body)
  funext label
  by_cases selected : label ∈ (M).particleSet
  · let sourceLine := (M).lineLabelEquiv.symm ⟨label, selected⟩
    let component := (M).data.incidence.moleculeComponentOfLine (M).wellFormed.lineEndWellFormed sourceLine
    let restrictedLine : ComponentRestrictionLine (M).data (M).wellFormed.lineEndWellFormed {component} :=
      ⟨sourceLine, ((M).data.mem_linesInMoleculeComponents_iff _ _ _).mpr (Finset.mem_singleton_self component)⟩
    let realization := restrictedCOriginalComponentRestriction base region component
    let line := realization.lineEquiv restrictedLine
    let original := (restrictedCComponentEquiv base region component).1
    let index := discardedOriginalComponentIndex split component
    have lineRead : (realization.lineEquiv.symm line).1 = sourceLine :=
      congrArg Subtype.val (realization.lineEquiv.symm_apply_apply restrictedLine)
    have sourceLabel : (M).particleLabel sourceLine = label :=
      congrArg Subtype.val ((M).lineLabelEquiv.apply_symm_apply ⟨label, selected⟩)
    have originalLabel : (definition55CanonicalComponentMolecule base original).particleLabel line = label := by
      rw [restrictedCOriginalComponentRestriction_label, lineRead, sourceLabel]
    have originalBody : actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
        (definition55CanonicalComponentMolecule base original) initial := by
      have event := originalConditions.1 ((definition55AmbientComponentEnumeration base).symm original)
        (by simpa only [Equiv.apply_symm_apply] using (restrictedCComponentEquiv base region component).2)
      simpa only [Definition55IndexedComponentFamily.component, definition55CanonicalIndexedComponentFamily,
        Equiv.apply_symm_apply] using event
    have member : label ∈ ((family).componentAtFin index).particleSet := by
      rw [discardedOriginalComponentIndex_read split component, ← originalLabel]
      exact (definition55CanonicalComponentMolecule base original).particleLabel_mem line
    change foldProduct hd positive tau family query
      (Finset.univ \ sourceRetainedComponentIndices split.source).toList initial label = _
    rw [fold_on hd positive tau family query _ (Finset.nodup_toList _) initial index
      (Finset.mem_toList.mpr (discardedOriginalComponentIndex_mem split component)) label member,
      discardedOriginalComponentIndex_read split component, ← originalLabel, componentGeometricUpdate_line]
    rw [geometric original originalBody query bounded]
    have paths := restriction tau.1 body component query bounded line
    rw [lineRead] at paths
    rw [paths, originalLabel, ← sourceLabel, subsetFlow_line hd positive M query initial sourceLine]
  · have covered : label ∈ Finset.univ.biUnion (family).particleSubsets.subset := by
      rw [(family).particleSubsets_cover]
      exact Finset.mem_univ label
    obtain ⟨index, _, member⟩ := Finset.mem_biUnion.mp covered
    have absent : index ∉ (Finset.univ \ sourceRetainedComponentIndices split.source).toList := by
      intro present
      obtain ⟨component, same⟩ := discardedOriginalComponentIndex_covers split index (Finset.mem_toList.mp present)
      have localMember : label ∈ (definition55CanonicalComponentMolecule base
          (restrictedCComponentEquiv base region component).1).particleSet := by
        rw [← discardedOriginalComponentIndex_read split component, same]
        exact member
      exact selected (restrictedCOriginalComponent_particleSet_subset base region component localMember)
    change foldProduct hd positive tau family query
      (Finset.univ \ sourceRetainedComponentIndices split.source).toList initial label = _
    rw [fold_outside hd positive tau family query _ initial index absent label member,
      actualSubsetExtendedFlow, definition512ExtendedConfigurationMap_apply_not_mem _ _ _ _ selected]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
