module

public import Boltzmann.HardSphere.Section5ActualComponentOrderedConditions
public import Boltzmann.HardSphere.Section5ActualAETopologicalGeometricHistory
public import Boltzmann.HardSphere.Section5GeometricFlowInjection

/-!
# The actual prescribed component product in Lemma 5.6

Each factor is the constructed geometric Definition 3.17 flow, read in the
original physical particle labels. The already proved body-event history
comparison identifies every factor with its actual partial dynamics on one
input conull set. The full product then supplies the last equality in (5.8).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Original molecule-line coordinates embedded in the physical particles. -/
def componentPhysicalEmbedding {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell) :
    Fin M.data.incidence.lineCount ↪ Fin N where
  toFun particle := definition46ParticleLabelEquivFin N
    (M.particleLabel (Identity.equivFin.symm particle))
  inj' := by
    intro first second same
    apply Identity.equivFin.symm.injective
    apply M.lineLabelEquiv.injective
    exact Subtype.ext (definition46ParticleLabelEquivFin N |>.injective same)

/-- The genuine all-O completion of an already C-only component. -/
def componentCDeletion {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell) :
    AllODeletedCMolecule M.data :=
  ⟨M.data, AllODeletion.done M.data M.wellFormed M.isCMolecule⟩

variable {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth)

/-- The SAME geometric prescribed trajectory in the original line chart. -/
def componentGeometricTrajectory (M : Definition53OneLayerCMolecule N ell)
    (initial : Definition51FullConfiguration d N) : RawTrajectory d M.data.incidence.lineCount :=
  Definition322323GeometricDynamicsIntegral.geometricAllOTrajectory
    (componentCDeletion M) Identity.equivFin hd positive tau
    (fun particle => initial (M.particleLabel (Identity.equivFin.symm particle)))

/-- Applying this factor only changes the original component particles. -/
def componentGeometricUpdate (M : Definition53OneLayerCMolecule N ell)
    (query : ℝ≥0) (initial : Definition51FullConfiguration d N) : Definition51FullConfiguration d N :=
  (definition51FullConfigurationEquiv d N).symm
    (Section5GeometricFlowInjection.injectedFlow (componentCDeletion M) Identity.equivFin
      hd positive tau query (componentPhysicalEmbedding M)
      (definition51FullConfigurationEquiv d N initial))

/-- A factor reads exactly its geometric trajectory at every retained line. -/
theorem componentGeometricUpdate_line (M : Definition53OneLayerCMolecule N ell)
    (query : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (line : M.data.incidence.Line) :
    componentGeometricUpdate hd positive tau M query initial (M.particleLabel line) =
      componentGeometricTrajectory hd positive tau M initial query (Identity.equivFin line) := by
  change Section5GeometricFlowInjection.injectedFlow (componentCDeletion M) Identity.equivFin
    hd positive tau query (componentPhysicalEmbedding M)
    (definition51FullConfigurationEquiv d N initial)
    (definition46ParticleLabelEquivFin N (M.particleLabel line)) = _
  have read := Section5GeometricFlowInjection.injectedFlow_on
    (componentCDeletion M) Identity.equivFin hd positive tau query (componentPhysicalEmbedding M)
    (definition51FullConfigurationEquiv d N initial) (Identity.equivFin line)
  simpa only [componentGeometricUpdate, componentGeometricTrajectory, componentPhysicalEmbedding,
    Function.Embedding.coeFn_mk, Equiv.symm_apply_apply,
    definition51FullConfigurationEquiv, finiteLabelConfigurationEquiv, Equiv.coe_fn_mk,
    Equiv.apply_symm_apply] using read

/-- Every physical particle outside this component remains untouched. -/
theorem componentGeometricUpdate_outside (M : Definition53OneLayerCMolecule N ell)
    (query : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N) (absent : label ∉ M.particleSet) :
    componentGeometricUpdate hd positive tau M query initial label = initial label := by
  have outside : definition46ParticleLabelEquivFin N label ∉ Set.range (componentPhysicalEmbedding M) := by
    rintro ⟨particle, same⟩
    have labels := (definition46ParticleLabelEquivFin N).injective same
    exact absent (labels ▸ M.particleLabel_mem (Identity.equivFin.symm particle))
  change Section5GeometricFlowInjection.injectedFlow (componentCDeletion M) Identity.equivFin
    hd positive tau query (componentPhysicalEmbedding M)
    (definition51FullConfigurationEquiv d N initial) (definition46ParticleLabelEquivFin N label) = _
  rw [Section5GeometricFlowInjection.injectedFlow, dite_eq_right outside]
  exact congrArg initial ((definition46ParticleLabelEquivFin N).symm_apply_apply label)

/-- The existing actual BODY history comparison for one component,
exposed for products over a proper subset of the original components. -/
theorem ae_componentPartialTrajectory_eq_geometricTrajectory
    (M : Definition53OneLayerCMolecule N ell)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 M initial →
      ∀ query ≤ tau.1,
        componentGeometricTrajectory hd positive tau M initial query =
          moleculePartialTrajectory hd positive Lambda Gamma M initial query := by
  filter_upwards [ae_topologicalMolecule_geometric_history hd positive Lambda Gamma capPositive tau
    M] with initial same
  intro event query bounded
  have result := same event query bounded
  have input : (fun particle => initial (M.particleLabel
      (Identity.equivFin.symm particle))) =
      moleculePartialTrajectory hd positive Lambda Gamma M initial 0 := by
    funext particle
    have read := moleculePartialTrajectory_zero_line hd positive Lambda Gamma
      M initial (Identity.equivFin.symm particle)
    simpa only [Equiv.apply_symm_apply] using read.symm
  change (alexanderModifiedDynamicsRegularRealization hd positive
    (definition317GeometricGoverning tau.1 Identity.equivFin)).trajectory
    (fun particle => initial (M.particleLabel
      (Identity.equivFin.symm particle))) query = _
  rw [input]
  exact result

variable {k : ℕ} {IsComponent : Definition55ComponentRealizationPredicate N ell}
  {ambient : Definition55FullOneLayerCMolecule N ell}
  (family : Definition55IndexedComponentFamily (k := k) IsComponent ambient)

/-- The original physical product of the actual prescribed component flows,
including the same selected exceptional extensions in every factor. -/
def componentGeometricProductFlow (query : ℝ≥0)
    (initial : Definition51FullConfiguration d N) : Definition51FullConfiguration d N := fun label =>
  if active : ∃ index : Fin k, label ∈ family.particleSubsets.subset index then
    componentGeometricUpdate hd positive tau (family.componentAtFin (Classical.choose active)) query initial label
  else initial label

/-- The product reads its own factor on each original component. -/
theorem componentGeometricProductFlow_on (query : ℝ≥0)
    (initial : Definition51FullConfiguration d N) (index : Fin k)
    (label : Definition46ParticleLabel N) (member : label ∈ (family.componentAtFin index).particleSet) :
    componentGeometricProductFlow hd positive tau family query initial label =
      componentGeometricUpdate hd positive tau (family.componentAtFin index) query initial label := by
  have active : ∃ owner : Fin k, label ∈ family.particleSubsets.subset owner := ⟨index, member⟩
  rw [componentGeometricProductFlow, dite_eq_left active]
  have chosen : Classical.choose active = index :=
    family.particleSubsets.index_unique (Classical.choose_spec active) member
  rw [chosen]

/-- The old geometric/body history theorem gives the component bridge on
ONE original input AE set. It supplies the entire original CLOSED interval. -/
theorem ae_componentPartialProduct_eq_geometricProduct
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      (∀ index : Definition55ComponentLabel k,
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 (family.component index) initial) →
      ∀ query ≤ tau.1,
        ambientComposedPartialFlowMap hd positive Lambda Gamma family.particleSubsets query initial =
          componentGeometricProductFlow hd positive tau family query initial := by
  have all : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ index : Fin k,
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 (family.componentAtFin index) initial →
        ∀ query ≤ tau.1,
          componentGeometricTrajectory hd positive tau (family.componentAtFin index) initial query =
            moleculePartialTrajectory hd positive Lambda Gamma (family.componentAtFin index) initial query := by
    rw [ae_all_iff]
    intro index
    exact ae_componentPartialTrajectory_eq_geometricTrajectory hd positive tau
      (family.componentAtFin index) Lambda Gamma capPositive
  filter_upwards [all] with initial factors
  intro supported query bounded
  funext label
  have covered : label ∈ Finset.univ.biUnion family.particleSubsets.subset := by
    rw [family.particleSubsets_cover]
    exact Finset.mem_univ _
  obtain ⟨index, _, member⟩ := Finset.mem_biUnion.mp covered
  obtain ⟨line, lineEq⟩ := (family.componentAtFin index).lineLabelEquiv.surjective ⟨label, member⟩
  have labelEq := congrArg Subtype.val lineEq
  change (family.componentAtFin index).particleLabel line = label at labelEq
  rw [componentGeometricProductFlow_on hd positive tau family query initial index label member, ← labelEq,
    componentGeometricUpdate_line]
  rw [factors index (supported ((definition46ParticleLabelEquivFin k).symm index)) query bounded]
  rw [ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma family.particleSubsets
    query initial index _ ((family.componentAtFin index).particleLabel_mem line)]
  change subsetRawTrajectory hd positive Lambda Gamma (family.componentAtFin index).particleSet
    (definition51RestrictConfiguration _ initial) query
      ((Fintype.equivFin _) ⟨(family.componentAtFin index).particleLabel line, _⟩) =
    subsetRawTrajectory hd positive Lambda Gamma (family.componentAtFin index).particleSet
      (definition51RestrictConfiguration _ initial) query
        ((family.componentAtFin index).lineToSubsetIndexEquiv (Identity.equivFin line))
  simp only [Definition53OneLayerCMolecule.lineToSubsetIndexEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, Definition53OneLayerCMolecule.particleLabel]

end
end Boltzmann.HardSphere.Section5ActualAE
