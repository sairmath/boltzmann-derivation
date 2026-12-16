module

public import Boltzmann.HardSphere.Section5FullRegularTailNormalization
public import Boltzmann.HardSphere.Proposition512SubsetConfigurationMeasure
public import Boltzmann.Statistical.ConfigurationAppendMeasure

/-!
# Actual tail integrals from physical normalization covariance

The original root-fixed normalization acts only on the integrated tail.
Pull the ambient conull set through the existing volume-preserving append
coordinates and apply product AE slicing before choosing any summand or
density. Tail volume invariance then removes the output coordinate action.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal
noncomputable section

variable {d s n q : ℕ}

/-- The original head/tail append in the literal one-based phase carrier. -/
def actualTailAppend (head : Configuration d s) (tail : Configuration d n) :
    Definition51FullConfiguration d (s + n) :=
  (definition51FullConfigurationEquiv d (s + n)).symm (appendConfiguration head tail)

/-- The original tail normalization fixes the head and permutes exactly
the integrated tail coordinates of the original appended configuration. -/
theorem actualTailAppend_normalize (first second : Definition537FixedCardTailSubset n q)
    (head : Configuration d s) (tail : Configuration d n) :
    (fun label => actualTailAppend head tail
      ((definition537TailSubsetNormalizationNatPermutation_admissible s first second).toParticleLabelPerm label)) =
      actualTailAppend head (relabelConfiguration (definition537TailSubsetPermutation first second) tail) := by
  have perm : (definition537TailSubsetNormalizationNatPermutation_admissible s first second).toParticleLabelPerm =
      definition537OneBasedRootFixedTailSubsetPermutation s first second := by
    ext label
    exact definition537TailSubsetNormalizationNatPermutation_apply_ambient s first second label
  apply (definition51FullConfigurationEquiv d (s + n)).injective
  rw [perm]
  have configurationEq : (fun label => actualTailAppend head tail
      (definition537OneBasedRootFixedTailSubsetPermutation s first second label)) =
      definition537OneBasedTailConfigurationMeasurableEquiv d s first second (actualTailAppend head tail) := by
    funext label
    exact (definition537OneBasedTailConfigurationMeasurableEquiv_apply first second _ label).symm
  rw [configurationEq]
  rw [definition537OneBasedTailConfiguration_zeroBased]
  simp only [actualTailAppend, Equiv.apply_symm_apply]
  funext index
  refine Fin.addCases (fun root => ?_) (fun other => ?_) index
  · simp only [relabelConfiguration_apply, definition537RootFixedTailSubsetPermutation_castAdd,
      appendConfiguration_castAdd]
  · simp only [relabelConfiguration_apply, definition537RootFixedTailSubsetPermutation_natAdd,
      appendConfiguration_natAdd]

/-- Ambient physical covariance gives equality of the original tail
integrals on ONE root conull set before ALL indices, even an uncountable
family of signed input densities. This uses an actual tail coordinate
change, not pointwise equality at an unchanged ambient output. -/
theorem ae_tailIntegral_eq_of_tailNormalization {Index : Type*}
    (first second : Definition537FixedCardTailSubset n q)
    (source target : Index → Definition51FullConfiguration d (s + n) → ℝ)
    (covariance : ∀ᵐ output : Definition51FullConfiguration d (s + n) ∂volume,
      ∀ index, source index (fun label => output
        ((definition537TailSubsetNormalizationNatPermutation_admissible s first second).toParticleLabelPerm label)) =
          target index output) :
    ∀ᵐ head : Configuration d s ∂volume, ∀ index,
      (∫ tail : Configuration d n, source index (actualTailAppend head tail)) =
        ∫ tail : Configuration d n, target index (actualTailAppend head tail) := by
  haveI : SigmaFinite (volume : Measure (Configuration d s)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d n)) := Measure.pi.sigmaFinite _
  have physical := ((measurePreserving_definition51FullConfigurationEquiv d (s + n)).symm
    (definition51FullConfigurationMeasurableEquiv d (s + n))).quasiMeasurePreserving.ae covariance
  have appended := (measurePreserving_configurationAppendMeasurableEquiv d s n).quasiMeasurePreserving.ae physical
  have sliced := Measure.ae_ae_of_ae_prod appended
  have inverse (z : Configuration d (s + n)) :
      (definition51FullConfigurationMeasurableEquiv d (s + n)).symm z =
        (definition51FullConfigurationEquiv d (s + n)).symm z := by
    apply (definition51FullConfigurationEquiv d (s + n)).injective
    exact (definition51FullConfigurationMeasurableEquiv d (s + n)).apply_symm_apply z
  filter_upwards [sliced] with head slice
  intro index
  have integralEq :
      (∫ tail : Configuration d n, source index (fun label => actualTailAppend head tail
        ((definition537TailSubsetNormalizationNatPermutation_admissible s first second).toParticleLabelPerm label))) =
        ∫ tail : Configuration d n, target index (actualTailAppend head tail) := by
    apply integral_congr_ae
    filter_upwards [slice] with tail equal
    simpa only [configurationAppendMeasurableEquiv_apply, inverse, actualTailAppend] using equal index
  have changeTail :
      (∫ tail : Configuration d n, source index (fun label => actualTailAppend head tail
        ((definition537TailSubsetNormalizationNatPermutation_admissible s first second).toParticleLabelPerm label))) =
        ∫ tail : Configuration d n, source index (actualTailAppend head tail) := by
    simp only [actualTailAppend_normalize]
    have preserved : MeasurePreserving
        (configurationRelabelMeasurableEquiv (d := d) (definition537TailSubsetPermutation first second)) :=
      MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin n => PhasePoint d)
        (definition537TailSubsetPermutation first second).symm
    simpa only [configurationRelabelMeasurableEquiv_apply] using
      preserved.integral_comp' (fun tail => source index (actualTailAppend head tail))
  exact changeTail.symm.trans integralEq

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
