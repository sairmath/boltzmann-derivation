module

public import Boltzmann.HardSphere.Section5ActualSubsetCClass

/-!
# The literal ambient C-class sum for actual subset dynamics

Local actual null images make the subset BODY comparison valid on every
raw predecessor at one ambient output. The frozen complement and density
are quantified afterwards. Thus the subset expansion is a sum of genuine
ambient molecule-event operators, not merely unnamed chart terms.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell Lambda Gamma : ℕ} (lambda : Definition51ParticleSubset N)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)

/-- A local initial conull property holds on EVERY ambient predecessor of
the actual extended subset map, on one ambient output conull set. -/
theorem ae_actualSubset_fiberwise_of_local_ae (query : ℝ≥0)
    (good : Definition51PartialConfiguration d lambda → Prop)
    (almost : ∀ᵐ selected ∂volume, good selected) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ initial : {initial // actualSubsetExtendedFlow lambda hd positive Lambda Gamma query initial = output},
        good (definition51RestrictConfiguration lambda initial.1) := by
  let chart := definition51SubsetConfigurationMeasurableEquiv d lambda
  let flow : Configuration d (actualSubsetParticleCount lambda) → Configuration d (actualSubsetParticleCount lambda) :=
    (alexanderModifiedDynamicsRegularRealization hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query
  have rawAlmost : ∀ᵐ selected ∂volume, good (chart.symm selected) :=
    ((measurePreserving_definition51SubsetConfigurationEquiv d lambda).symm chart).quasiMeasurePreserving.ae almost
  have null : volume {selected | ¬ good (chart.symm selected)} = 0 := ae_iff.mp rawAlmost
  have imageNull : volume (flow '' {selected | ¬ good (chart.symm selected)}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) query null
  have raw : ∀ᵐ output : Configuration d (actualSubsetParticleCount lambda) ∂volume,
      ∀ initial : {initial // flow initial = output}, good (chart.symm initial.1) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
    intro initial
    by_contra absent
    exact outside ⟨initial.1, absent, initial.2⟩
  have projection := (measurePreserving_definition51FullConfigurationEquiv d
    (actualSubsetParticleCount lambda)).quasiMeasurePreserving.comp
      (actualSubsetPhysicalOutput_quasiMeasurePreserving (d := d) lambda)
  filter_upwards [projection.ae raw] with output allGood
  intro initial
  have selected := allGood (actualSubsetRawFiberEquiv lambda hd positive Lambda Gamma query output initial)
  change good ((definition51SubsetConfigurationEquiv d lambda).symm
    ((definition51SubsetConfigurationEquiv d lambda) (definition51RestrictConfiguration lambda initial.1))) at selected
  simpa only [Equiv.symm_apply_apply] using selected

variable (tau : PositiveLayerWidth)

/-- The actual extended subset operator restricted by the original BODY
event of the complete ambient molecule for the given existing class. -/
def actualSubsetClassOperator
    (cls : NormalizedPhysicalCClass (actualSubsetParticleCount lambda) ell Lambda Gamma)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  phaseFiberSumReal (actualSubsetExtendedFlow lambda hd positive Lambda Gamma tau.1)
    (fun initial => if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
      (actualSubsetClassMolecule lambda cls) initial then density initial else 0) output

private theorem chartIndicatorOperator
    (cls : NormalizedPhysicalCClass (actualSubsetParticleCount lambda) ell Lambda Gamma)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) :
    phaseFiberSumReal (actualSubsetExtendedFlow lambda hd positive Lambda Gamma tau.1)
      (fun initial => if normalizedPhysicalCClassEvent hd positive tau.1
        (actualSubsetPhysicalChart lambda (definition51RestrictConfiguration lambda initial)) cls
        then density initial else 0) output =
      actualTruncatedClassOperator hd positive tau cls
        (fun selected => density (definition51MergeConfiguration lambda
          ((actualSubsetPhysicalChart lambda).symm selected)
          (definition51RestrictComplementConfiguration lambda output)))
        (actualSubsetPhysicalChart lambda (definition51RestrictConfiguration lambda output)) := by
  rw [actualSubsetOperator_eq_rawChart]
  unfold actualTruncatedClassOperator
  simp only [actualSubsetPhysicalChart, Equiv.trans_apply, Equiv.apply_symm_apply]
  apply tsum_congr
  intro selected
  have restrictMerge : definition51RestrictConfiguration lambda
      (definition51MergeConfiguration lambda
        ((definition51SubsetConfigurationEquiv d lambda).symm selected.1)
        (definition51RestrictComplementConfiguration lambda output)) =
      (definition51SubsetConfigurationEquiv d lambda).symm selected.1 :=
    congrArg Prod.fst ((definition51SplitConfiguration lambda).apply_symm_apply _)
  simp only [restrictMerge, Equiv.apply_symm_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm]

/-- ONE ambient output set precedes ALL classes and ALL densities. Each
literal ambient BODY operator is the already proved complete geometric
edge term of (5.6) in the exact subset chart. -/
theorem ae_actualSubsetClassOperator_eq_geometric (capPositive : 1 ≤ Lambda) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (cls : NormalizedPhysicalCClass (actualSubsetParticleCount lambda) ell Lambda Gamma)
        (density : Definition51FullConfiguration d N → ℝ),
        actualSubsetClassOperator lambda hd positive tau cls density output =
          actualSubsetGeometricCClassOperator lambda hd positive Lambda Gamma tau cls density output := by
  have fibers := ae_actualSubset_fiberwise_of_local_ae (Lambda := Lambda) (Gamma := Gamma)
    lambda hd positive tau.1 _ (ae_actualSubsetClassMolecule_event (ell := ell)
      (Lambda := Lambda) (Gamma := Gamma) lambda hd positive)
  filter_upwards [fibers, (actualSubsetPhysicalOutput_quasiMeasurePreserving (d := d) lambda).ae
    (ae_actualClassOperator_eq_geometricEdge (ell := ell) (Gamma := Gamma) hd positive tau capPositive)]
    with output allEvents operators
  intro cls density
  have equal : actualSubsetClassOperator lambda hd positive tau cls density output =
      phaseFiberSumReal (actualSubsetExtendedFlow lambda hd positive Lambda Gamma tau.1)
        (fun initial => if normalizedPhysicalCClassEvent hd positive tau.1
          (actualSubsetPhysicalChart lambda (definition51RestrictConfiguration lambda initial)) cls
          then density initial else 0) output := by
    apply tsum_congr
    intro initial
    dsimp only
    rw [propext (allEvents initial cls initial.1 rfl tau.1)]
  rw [equal, chartIndicatorOperator lambda hd positive tau cls density output]
  exact (operators cls _).2

/-- The complete actual C-class expansion on the literal original subset,
with every frozen complement fixed and both signed and absolute-density
series summable before any density is selected. -/
theorem ae_actualSubsetOperator_eq_ambientCClassSum
    (capPositive : 1 ≤ Lambda) (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun cls : NormalizedPhysicalCClass (actualSubsetParticleCount lambda) ell Lambda Gamma =>
          actualSubsetClassOperator lambda hd positive tau cls (fun initial => |density initial|) output) ∧
        Summable (fun cls : NormalizedPhysicalCClass (actualSubsetParticleCount lambda) ell Lambda Gamma =>
          actualSubsetClassOperator lambda hd positive tau cls density output) ∧
        phaseFiberSumReal (actualSubsetExtendedFlow lambda hd positive Lambda Gamma tau.1) density output =
          ∑' cls : NormalizedPhysicalCClass (actualSubsetParticleCount lambda) ell Lambda Gamma,
            actualSubsetClassOperator lambda hd positive tau cls density output := by
  filter_upwards [ae_actualSubsetEquation56 lambda hd positive Lambda Gamma tau capPositive ellPositive,
    ae_actualSubsetClassOperator_eq_geometric (ell := ell) (Gamma := Gamma) lambda hd positive tau capPositive]
    with output expansion same
  intro density
  obtain ⟨absolute, signed, equal⟩ := expansion density
  have absEq := funext (fun cls => same cls (fun initial => |density initial|))
  have signedEq := funext (fun cls => same cls density)
  rw [← absEq] at absolute
  rw [← signedEq] at signed equal
  exact ⟨absolute, signed, equal⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
