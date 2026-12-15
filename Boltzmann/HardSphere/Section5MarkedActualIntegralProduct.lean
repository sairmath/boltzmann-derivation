module

public import Boltzmann.HardSphere.Section5MarkedActualNativeProduct
public import Boltzmann.Molecule.AssociatedIntegralRootNonrootFubini

/-!
# The actual marked nonroot integral product

The original retained signed operator has already been factored on native
output measure. Fubini gives its product identity at almost every original
root, and the existing component nonroot equivalence then separates the
integral. The original retained contraction supplies integrability of that
same ambient section. The actual associated-integral epsilon factor is
split by the already proved nonroot cardinality identity.

This is the actual regular summand needed before the equation-(5.61) class
reassembly. It requires neither a pointwise operator certificate at every
root nor integrability on a prescribed exceptional root slice.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators

noncomputable section

local instance (priority := 2000) markedIntegralMeasurableSpacePi
    {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] :
    MeasurableSpace (∀ i, X i) := MeasurableSpace.pi

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev retained := (canonicalSourceSplit split).retainedOwnerMolecule small

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (previous : Hprev ⊆ (retained split small).1.labels.labelSet)

private abbrev marked := markedActualInputMolecule split small Hprev previous

private abbrev ambientIntegrand
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (root : MoleculeRootConfiguration d (retained split small).1.data) :
    MoleculeNonrootConfiguration d (retained split small).1.data → ℝ :=
  fun nonroot =>
    markedActualNativeRetainedOperator split small roots hd positive tau
      (definition514MarkedEquation542Input d (marked split small Hprev previous) fA
        (cumulant.coherent.value Hprev))
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling (retained split small).1.data)
        (root, nonroot))

private abbrev residualIntegrand
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (root : MoleculeRootConfiguration d
      (definition514CanonicalRetainedMarkedExactFAtRoot (marked split small Hprev previous)).molecule.1.data) :
    MoleculeNonrootConfiguration d
      (definition514CanonicalRetainedMarkedExactFAtRoot (marked split small Hprev previous)).molecule.1.data → ℝ :=
  fun nonroot =>
    markedActualNativeLocalOperator split small Hprev roots hd positive tau none
      (definition514CanonicalMarkedComponentEquation542Input d (marked split small Hprev previous) fA cumulant none)
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          (definition514CanonicalRetainedMarkedExactFAtRoot (marked split small Hprev previous)).molecule.1.data)
        (root, nonroot))

private abbrev singleIntegrand
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (single : Definition514SingleRoot (retained split small) Hprev)
    (root : MoleculeRootConfiguration d
      (definition514CanonicalSingleEmptyMarkedComponent (marked split small Hprev previous) single).molecule.1.data) :
    MoleculeNonrootConfiguration d
      (definition514CanonicalSingleEmptyMarkedComponent (marked split small Hprev previous) single).molecule.1.data → ℝ :=
  fun nonroot =>
    markedActualNativeLocalOperator split small Hprev roots hd positive tau (some single)
      (definition514CanonicalMarkedComponentEquation542Input d (marked split small Hprev previous)
        fA cumulant (some single))
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          (definition514CanonicalSingleEmptyMarkedComponent
            (marked split small Hprev previous) single).molecule.1.data)
        (root, nonroot))

/-- The actual equation-(5.60) summand on the original retained root carrier.
The same signed retained operator supplies the ambient section's `L¹` proof;
the residual retains the full joint cumulant and every single keeps its
literal empty cumulant. The conclusion includes the exact epsilon factors. -/
theorem ae_markedActualEquation560_epsilonIntegral_factorization
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (inputL1 : Integrable
      (definition514MarkedEquation542Input d (marked split small Hprev previous) fA
        (cumulant.coherent.value Hprev))) :
    ∀ᵐ root : MoleculeRootConfiguration d (retained split small).1.data ∂volume,
      let componentRoots :=
        (definition514RootConfigurationMeasurableEquiv (retained split small) Hprev d).symm root
      Integrable (ambientIntegrand split small Hprev roots hd positive tau previous fA cumulant root) ∧
        associatedIntegralEpsilonFactor d (retained split small).1.data epsilon *
          (∫ nonroot, ambientIntegrand split small Hprev roots hd positive tau previous fA cumulant root nonroot) =
        (associatedIntegralEpsilonFactor d
            (definition514CanonicalRetainedMarkedExactFAtRoot
              (marked split small Hprev previous)).molecule.1.data epsilon *
          ∫ nonroot, residualIntegrand split small Hprev roots hd positive tau previous
            fA cumulant componentRoots.1 nonroot) *
        ∏ single : Definition514SingleRoot (retained split small) Hprev,
          associatedIntegralEpsilonFactor d
              (definition514CanonicalSingleEmptyMarkedComponent
                (marked split small Hprev previous) single).molecule.1.data epsilon *
            ∫ nonroot, singleIntegrand split small Hprev roots hd positive tau previous
              fA cumulant single (componentRoots.2 single) nonroot := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d (retained split small).1.data)) :=
    Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d (retained split small).1.data)) :=
    Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d
      (definition514CanonicalRetainedMarkedExactFAtRoot
        (marked split small Hprev previous)).molecule.1.data)) := Measure.pi.sigmaFinite _
  haveI : ∀ single : Definition514SingleRoot (retained split small) Hprev,
      SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d
        (definition514CanonicalSingleEmptyMarkedComponent
          (marked split small Hprev previous) single).molecule.1.data)) :=
    fun _ => Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure
      (∀ single : Definition514SingleRoot (retained split small) Hprev,
        MoleculeNonrootConfiguration d
          (definition514CanonicalSingleEmptyMarkedComponent
            (marked split small Hprev previous) single).molecule.1.data)) := Measure.pi.sigmaFinite _
  haveI : SFinite (volume : Measure (MoleculeNonrootConfiguration d
      (definition514CanonicalRetainedMarkedExactFAtRoot
        (marked split small Hprev previous)).molecule.1.data)) :=
    @instSFiniteOfSigmaFinite _ _ _ ‹_›
  haveI : SFinite (volume : Measure
      (∀ single : Definition514SingleRoot (retained split small) Hprev,
        MoleculeNonrootConfiguration d
          (definition514CanonicalSingleEmptyMarkedComponent
            (marked split small Hprev previous) single).molecule.1.data)) :=
    @instSFiniteOfSigmaFinite _ _ _ ‹_›
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling (retained split small).1.data
  let splitChart := moleculeConfigurationSplitMeasurableEquiv d (retained split small).1.data labels
  have nativeL1 := integrable_markedActualNativeRetainedOperator split small roots hd positive tau f0 finite
    (definition514MarkedEquation542Input d (marked split small Hprev previous) fA
      (cumulant.coherent.value Hprev)) inputL1
  have sections := Integrable.ae_integrable_nonroot_of_assemble d (retained split small).1.data labels nativeL1
  have splitProduct :=
    ((measurePreserving_moleculeConfigurationSplitMeasurableEquiv
      d (retained split small).1.data labels).symm).quasiMeasurePreserving.ae
        (ae_markedActualNativeRetainedInput_eq_componentProduct split small roots hd positive tau Hprev previous)
  filter_upwards [sections, Measure.ae_ae_of_ae_prod splitProduct] with root sectionL1 product
  dsimp only
  refine ⟨sectionL1, ?_⟩
  let componentRoots :=
    (definition514RootConfigurationMeasurableEquiv (retained split small) Hprev d).symm root
  let componentEquiv :=
    definition514NormalizedComponentNonrootConfigurationMeasurableEquiv (retained split small) Hprev d
  let separated : Definition514CanonicalMarkedComponentNonrootConfiguration d
      (marked split small Hprev previous) → ℝ :=
    fun nonroots =>
      residualIntegrand split small Hprev roots hd positive tau previous fA cumulant componentRoots.1 nonroots.1 *
      ∏ single : Definition514SingleRoot (retained split small) Hprev,
        singleIntegrand split small Hprev roots hd positive tau previous
          fA cumulant single (componentRoots.2 single) (nonroots.2 single)
  have componentPreserving :=
    measurePreserving_definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
      (retained split small) Hprev d
  have sectionsEqual :
      (fun nonroots => ambientIntegrand split small Hprev roots hd positive tau previous fA cumulant root
        (componentEquiv nonroots)) =ᵐ[volume.prod volume] separated := by
    filter_upwards [componentPreserving.quasiMeasurePreserving.ae product] with nonroots equal
    have nativeEqual := equal fA cumulant
    have assembly :
        splitChart.symm (root, componentEquiv nonroots) =
          definition514CanonicalMarkedAssembleAmbient d (marked split small Hprev previous)
            componentRoots nonroots := by
      rw [moleculeConfigurationSplitMeasurableEquiv_symm_apply]
      unfold definition514CanonicalMarkedAssembleAmbient
      change assembleMoleculeConfiguration labels (root, componentEquiv nonroots) =
        assembleMoleculeConfiguration labels
          ((definition514RootConfigurationMeasurableEquiv (retained split small) Hprev d)
            ((definition514RootConfigurationMeasurableEquiv (retained split small) Hprev d).symm root),
            componentEquiv nonroots)
      rw [MeasurableEquiv.apply_symm_apply]
    change markedActualNativeRetainedOperator split small roots hd positive tau
        (definition514MarkedEquation542Input d (marked split small Hprev previous) fA
          (cumulant.coherent.value Hprev))
        (splitChart.symm (root, componentEquiv nonroots)) = _ at nativeEqual
    rw [assembly] at nativeEqual
    change markedActualNativeRetainedOperator split small roots hd positive tau
        (definition514MarkedEquation542Input d (marked split small Hprev previous) fA
          (cumulant.coherent.value Hprev))
        (assembleMoleculeConfiguration labels (root, componentEquiv nonroots)) = separated nonroots
    erw [← moleculeConfigurationSplitMeasurableEquiv_symm_apply, assembly]
    refine nativeEqual.trans ?_
    calc
      _ = ∏ part : Option (Definition514SingleRoot (retained split small) Hprev),
          markedActualNativeLocalOperator split small Hprev roots hd positive tau part
            (definition514CanonicalMarkedComponentEquation542Input d
              (marked split small Hprev previous) fA cumulant part)
            (definition514CanonicalMarkedAssembleComponent d
              (marked split small Hprev previous) componentRoots nonroots part) := by
        apply Finset.prod_congr rfl
        intro part _
        apply congrArg
          (markedActualNativeLocalOperator split small Hprev roots hd positive tau part
            (definition514CanonicalMarkedComponentEquation542Input d
              (marked split small Hprev previous) fA cumulant part))
        exact definition514CanonicalMarkedAssembleAmbient_readComponent d
          (marked split small Hprev previous) componentRoots nonroots part
      _ = separated nonroots := by
        rw [Fintype.prod_option]
        rfl
  have separatedIntegral := integral_prod_mul (μ := volume) (ν := volume)
    (residualIntegrand split small Hprev roots hd positive tau previous fA cumulant componentRoots.1)
    (fun singles : ∀ single : Definition514SingleRoot (retained split small) Hprev,
      MoleculeNonrootConfiguration d
        (definition514CanonicalSingleEmptyMarkedComponent
          (marked split small Hprev previous) single).molecule.1.data =>
      ∏ single, singleIntegrand split small Hprev roots hd positive tau previous
        fA cumulant single (componentRoots.2 single) (singles single))
  rw [integral_fintype_prod_volume_eq_prod] at separatedIntegral
  have integralEqual :=
    (componentPreserving.integral_comp'
      (ambientIntegrand split small Hprev roots hd positive tau previous fA cumulant root)).symm.trans
        ((integral_congr_ae sectionsEqual).trans separatedIntegral)
  rw [integralEqual]
  rw [← definition514Residual_mul_prod_single_associatedIntegralEpsilonFactor_eq
    (retained split small) Hprev d positive, Finset.prod_mul_distrib]
  ac_rfl

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
