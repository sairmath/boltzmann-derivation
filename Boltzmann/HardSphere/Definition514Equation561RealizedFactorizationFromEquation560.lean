module

public import Boltzmann.HardSphere.Definition514MarkedUncheckedWeightFactorization
public import Boltzmann.HardSphere.Definition514Equation561OrbitConstantCompatibility
public import Boltzmann.HardSphere.Definition514CanonicalComponentRegularity
public import Boltzmann.HardSphere.Definition514RootNonrootCoordinateEvaluation

/-!
# Equations (5.59)-(5.61) from component factorization and data covariance

Locked source: arXiv:2408.07818v3, Part 2 of the proof of Proposition 5.16,
equations (5.58)-(5.61), printed pages 52-53; Definition 5.7(2b)-(2c) and
equations (5.14)-(5.15), printed page 41.

The reduction of the pointwise (5.61) premise leaves one identity: the ambient
(5.42) weight at `z_Q` is the product of the realized component weights at the
restrictions of `z_Q`.  Equation (5.60) factors that weight over the canonical
components of the ambient representative, and the reconstruction of the
independent right-hand side carries a Definition-3.3 isomorphism from each
canonical component onto the realized representative occupying its slot.

This file transports (5.60) along those isomorphisms.  The evaluation points
correspond: the retained component is read on its own root labels and each
single component at `z_r`, where `r` is the ambient label of its root.  Each
transport consumes one instance of (5.15) for the underlying molecule-data
isomorphism, which is where the root renaming of (5.62)-(5.63) enters.

The result removes the extra pointwise compatibility premise in the
constructed endpoint. It still assumes the displayed data-isomorphism
instances of (5.15), which are stronger than the printed order-preserving
statement. This file does not prove them for the actual Penrose operator;
its product and orbit conclusions must retain that qualification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open MeasureTheory Classical
open scoped BigOperators ENNReal

noncomputable section

variable {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
  {rhs : Definition514Equation561IndependentRHS parameters ell Q}
  {realization : Definition514Equation561IndependentRHSRealization rhs}

/-- The retained transport of the reconstruction as a marked data
isomorphism. -/
def Definition514Equation561PermutationRobustExactFComponentReconstruction.retainedDataIso
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    Definition514MarkedDataIso
      (definition514CanonicalRetainedMarkedExactFAtRoot reconstruction.ambient)
      (definition514Equation561RealizedMarkedComponent realization none) where
  dataIso := reconstruction.retainedIso.moleculeIso.dataIso
  previous_mem_map := reconstruction.retainedIso.previous_mem_map

/-- The retained evaluation points correspond. -/
theorem Definition514Equation561PermutationRobustExactFComponentReconstruction.retained_root_agreement
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (d : ℕ) (z : Definition514RootLabelConfiguration d Q) :
    reconstruction.retainedDataIso.dataIso.rootConfigurationMeasurableEquiv d
        (definition514RootConfigurationOfLabels d
          (definition514Equation561RealizedMarkedComponent realization none)
          (definition514Equation561RootRestriction realization z none)) =
      definition514RootConfigurationOfLabels d
        (definition514CanonicalRetainedMarkedExactFAtRoot reconstruction.ambient)
        (definition514CanonicalRetainedRootLabelConfiguration d
          reconstruction.ambient z) := by
  funext resRoot
  rw [MoleculeDataIso.rootConfigurationMeasurableEquiv_apply]
  rw [definition514CanonicalRetainedRootLabelConfiguration,
    definition514RootConfigurationOfLabels_markedRootConfigurationLabelEquiv]
  have hrhs : (definition514CanonicalMarkedComponentRoots d reconstruction.ambient z).1
        resRoot =
      definition514RootConfigurationOfLabels d reconstruction.ambient z
        ((definition514RootLineEquivResidualAndNormalizedSingleComponents
          reconstruction.ambient.molecule reconstruction.ambient.previousLabels).symm
          (Sum.inl resRoot)) := by
    have h := definition514RootConfigurationMeasurableEquiv_apply_inverseRootLine
      reconstruction.ambient.molecule reconstruction.ambient.previousLabels d
      (definition514CanonicalMarkedComponentRoots d reconstruction.ambient z)
      (Sum.inl resRoot)
    rw [definition514RootConfigurationMeasurableEquiv_componentRoots] at h
    exact h.symm
  rw [hrhs]
  unfold definition514RootConfigurationOfLabels
  apply congrArg z
  apply Subtype.ext
  show (definition514Equation561RealizedMarkedComponent realization none).molecule.1.labels
      (reconstruction.retainedDataIso.dataIso.rootLineEquiv resRoot).1 =
    reconstruction.ambient.molecule.1.labels
      ((definition514RootLineEquivResidualAndNormalizedSingleComponents
        reconstruction.ambient.molecule reconstruction.ambient.previousLabels).symm
        (Sum.inl resRoot)).1
  rw [definition514RootLineEquivResidualAndNormalizedSingleComponents_symm_val,
    definition514LineEquivResidualAndSingleComponents_symm_label]
  exact reconstruction.retainedIso.moleculeIso.rootLabel_map resRoot.1 resRoot.2

/-- The discarded transport of the reconstruction as a marked data
isomorphism. -/
def Definition514Equation561PermutationRobustExactFComponentReconstruction.singleDataIso
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (root : Definition514SingleRoot reconstruction.ambient.molecule
      reconstruction.ambient.previousLabels) :
    Definition514MarkedDataIso
      (definition514CanonicalSingleEmptyMarkedComponent reconstruction.ambient root)
      (definition514Equation561RealizedMarkedComponent realization
        (some (reconstruction.discardedRootEquiv root))) where
  dataIso := (reconstruction.singleIso root).dataIso
  previous_mem_map := fun _ => by
    simp only [definition514Equation561RealizedMarkedComponent, Subtype.coe_eta,
      definition514CanonicalSingleEmptyMarkedComponent, Finset.notMem_empty]

/-- The discarded evaluation points correspond: the single component is read
at `z_r`, where `r` is the ambient label of its root. -/
theorem Definition514Equation561PermutationRobustExactFComponentReconstruction.single_root_agreement
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (d : ℕ) (z : Definition514RootLabelConfiguration d Q)
    (root : Definition514SingleRoot reconstruction.ambient.molecule
      reconstruction.ambient.previousLabels) :
    (reconstruction.singleDataIso root).dataIso.rootConfigurationMeasurableEquiv d
        (definition514RootConfigurationOfLabels d
          (definition514Equation561RealizedMarkedComponent realization
            (some (reconstruction.discardedRootEquiv root)))
          (definition514Equation561RootRestriction realization z
            (some (reconstruction.discardedRootEquiv root)))) =
      definition514RootConfigurationOfLabels d
        (definition514CanonicalSingleEmptyMarkedComponent reconstruction.ambient root)
        (definition514CanonicalSingleRootLabelConfiguration d
          reconstruction.ambient z root) := by
  funext singRoot
  rw [MoleculeDataIso.rootConfigurationMeasurableEquiv_apply]
  rw [definition514CanonicalSingleRootLabelConfiguration,
    definition514RootConfigurationOfLabels_markedRootConfigurationLabelEquiv]
  have hrhs : (definition514CanonicalMarkedComponentRoots d reconstruction.ambient z).2
        root singRoot =
      definition514RootConfigurationOfLabels d reconstruction.ambient z
        ((definition514RootLineEquivResidualAndNormalizedSingleComponents
          reconstruction.ambient.molecule reconstruction.ambient.previousLabels).symm
          (Sum.inr ⟨root, singRoot⟩)) := by
    have h := definition514RootConfigurationMeasurableEquiv_apply_inverseRootLine
      reconstruction.ambient.molecule reconstruction.ambient.previousLabels d
      (definition514CanonicalMarkedComponentRoots d reconstruction.ambient z)
      (Sum.inr ⟨root, singRoot⟩)
    rw [definition514RootConfigurationMeasurableEquiv_componentRoots] at h
    exact h.symm
  rw [hrhs]
  unfold definition514RootConfigurationOfLabels
  apply congrArg z
  apply Subtype.ext
  show (reconstruction.discardedRootEquiv root).1 =
    reconstruction.ambient.molecule.1.labels
      ((definition514RootLineEquivResidualAndNormalizedSingleComponents
        reconstruction.ambient.molecule reconstruction.ambient.previousLabels).symm
        (Sum.inr ⟨root, singRoot⟩)).1
  rw [definition514RootLineEquivResidualAndNormalizedSingleComponents_symm_val,
    definition514LineEquivResidualAndSingleComponents_symm_label,
    reconstruction.discardedRootEquiv_label root]
  have hmem : (definition514SingleComponent reconstruction.ambient.molecule
      reconstruction.ambient.previousLabels root).labels singRoot.1 ∈
      (definition514SingleComponent reconstruction.ambient.molecule
        reconstruction.ambient.previousLabels root).labels.rootLabelSet
        (definition514SingleComponent reconstruction.ambient.molecule
          reconstruction.ambient.previousLabels root).data.layers :=
    ((definition514SingleComponent reconstruction.ambient.molecule
      reconstruction.ambient.previousLabels root).labels.mem_rootLabelSet _ _).mpr
      ⟨singRoot.1, singRoot.2, rfl⟩
  rw [definition514SingleComponent_rootLabelSet] at hmem
  exact (Finset.mem_singleton.mp hmem).symm

set_option maxHeartbeats 1000000 in
/-- **The single identity of the (5.61) reduction, from equation (5.60).**
The ambient (5.42) weight at `z_Q` is the product of the realized component
weights at the restrictions of `z_Q`.  The Penrose inputs are the (5.59)
certificate and one instance of (5.15) per component transport. -/
theorem definition514Equation561RealizedWeightFactorization_ofEquation560
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (certificate : Definition514CanonicalMarkedEquation559Certificate d penrose
      reconstruction.ambient fA cumulant)
    (retainedIntegrable : Definition514MarkedEquation542Integrable penrose
      (definition514CanonicalRetainedMarkedExactFAtRoot reconstruction.ambient) fA
      (cumulant.coherent.value reconstruction.ambient.previousLabels))
    (singleIntegrable : ∀ root : Definition514SingleRoot
      reconstruction.ambient.molecule reconstruction.ambient.previousLabels,
      Definition514MarkedEquation542Integrable penrose
        (definition514CanonicalSingleEmptyMarkedComponent reconstruction.ambient root)
        fA (cumulant.coherent.value ∅))
    (h515retained : Definition57Equation515DataAtPair penrose
      (source := definition514MarkedOneLayerMolecule
        (definition514CanonicalRetainedMarkedExactFAtRoot reconstruction.ambient))
      (target := definition514MarkedOneLayerMolecule
        (definition514Equation561RealizedMarkedComponent realization none))
      reconstruction.retainedDataIso.dataIso)
    (h515single : ∀ root : Definition514SingleRoot
      reconstruction.ambient.molecule reconstruction.ambient.previousLabels,
      Definition57Equation515DataAtPair penrose
        (source := definition514MarkedOneLayerMolecule
          (definition514CanonicalSingleEmptyMarkedComponent reconstruction.ambient root))
        (target := definition514MarkedOneLayerMolecule
          (definition514Equation561RealizedMarkedComponent realization
            (some (reconstruction.discardedRootEquiv root))))
        (reconstruction.singleDataIso root).dataIso)
    (z : Definition514RootLabelConfiguration d Q) :
    Definition514Equation561RealizedWeightFactorization penrose reconstruction
      epsilon fA cumulant.coherent z
      (definition514Equation561RootRestriction realization z) := by
  unfold Definition514Equation561RealizedWeightFactorization
  rw [definition514MarkedEquation542UncheckedPenroseWeight_factorization penrose
    reconstruction.ambient epsilon hepsilon fA cumulant certificate
    retainedIntegrable singleIntegrable z,
    ← Equiv.prod_comp reconstruction.componentEquiv, Fintype.prod_option]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun root _ => ?_)
  · rw [Definition514Equation561PermutationRobustExactFComponentReconstruction.componentEquiv_none,
      cumulant.coherent.value_eq_pullback_dataIso reconstruction.retainedDataIso]
    exact (reconstruction.retainedDataIso.uncheckedPenroseWeight_eq_of_rootAgreement
      h515retained epsilon fA _ _ _
      (reconstruction.retained_root_agreement d z)).symm
  · rw [Definition514Equation561PermutationRobustExactFComponentReconstruction.componentEquiv_some,
      cumulant.coherent.value_eq_pullback_dataIso (reconstruction.singleDataIso root)]
    exact ((reconstruction.singleDataIso root).uncheckedPenroseWeight_eq_of_rootAgreement
      (h515single root) epsilon fA _ _ _
      (reconstruction.single_root_agreement d z root)).symm

/-- **The pointwise equation-(5.61) premise, proved.**  Orbit constancy plus
equation (5.60) transported onto the realized components. -/
theorem definition514Equation561ConstructedAmbientPenroseCompatibilityAtRoot_ofEquation560
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    {reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization}
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {fA : Boltzmann.PhasePoint d → ℝ}
    {cumulant : Definition514NormalizedRelabelingCoherentCumulant d}
    (certificate : Definition514CanonicalMarkedEquation559Certificate d penrose
      reconstruction.ambient fA cumulant)
    (retainedIntegrable : Definition514MarkedEquation542Integrable penrose
      (definition514CanonicalRetainedMarkedExactFAtRoot reconstruction.ambient) fA
      (cumulant.coherent.value reconstruction.ambient.previousLabels))
    (singleIntegrable : ∀ root : Definition514SingleRoot
      reconstruction.ambient.molecule reconstruction.ambient.previousLabels,
      Definition514MarkedEquation542Integrable penrose
        (definition514CanonicalSingleEmptyMarkedComponent reconstruction.ambient root)
        fA (cumulant.coherent.value ∅))
    (h515retained : Definition57Equation515DataAtPair penrose
      (source := definition514MarkedOneLayerMolecule
        (definition514CanonicalRetainedMarkedExactFAtRoot reconstruction.ambient))
      (target := definition514MarkedOneLayerMolecule
        (definition514Equation561RealizedMarkedComponent realization none))
      reconstruction.retainedDataIso.dataIso)
    (h515single : ∀ root : Definition514SingleRoot
      reconstruction.ambient.molecule reconstruction.ambient.previousLabels,
      Definition57Equation515DataAtPair penrose
        (source := definition514MarkedOneLayerMolecule
          (definition514CanonicalSingleEmptyMarkedComponent reconstruction.ambient root))
        (target := definition514MarkedOneLayerMolecule
          (definition514Equation561RealizedMarkedComponent realization
            (some (reconstruction.discardedRootEquiv root))))
        (reconstruction.singleDataIso root).dataIso)
    (h515ambientOrbit : Definition514MarkedOrbitEquation515Data penrose
      reconstruction.ambient)
    (h515componentOrbit : ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514MarkedOrbitEquation515Data penrose
        (definition514Equation561RealizedMarkedComponent realization part))
    (z : Definition514RootLabelConfiguration d Q) :
    Definition514Equation561ConstructedAmbientPenroseCompatibilityAtRoot penrose
      reconstruction epsilon fA cumulant.coherent z :=
  definition514Equation561ConstructedAmbientPenroseCompatibilityAtRoot_ofOrbitConstant
    h515ambientOrbit h515componentOrbit epsilon fA cumulant.coherent z
    (definition514Equation561RealizedWeightFactorization_ofEquation560 penrose
      reconstruction epsilon hepsilon fA cumulant certificate retainedIntegrable
      singleIntegrable h515retained h515single z)

set_option maxHeartbeats 1000000 in
/-- **Equations (5.59)-(5.60) in the constructed endpoint.**  The ambient
Remark-5.13 average at `z_Q` is the product of the component averages at the
restrictions of `z_Q`.  The remaining inputs are the paper's own: the
Definition-5.7(2b) certificate behind (5.59)-(5.60), the integrability of the
component integrands, and equation (5.15). -/
theorem definition514Equation561ConstructedAmbientMarkedOrbitAverage_eq_ofEquation560
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    {reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization}
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {fA : Boltzmann.PhasePoint d → ℝ}
    {cumulant : Definition514NormalizedRelabelingCoherentCumulant d}
    (certificate : Definition514CanonicalMarkedEquation559Certificate d penrose
      reconstruction.ambient fA cumulant)
    (retainedIntegrable : Definition514MarkedEquation542Integrable penrose
      (definition514CanonicalRetainedMarkedExactFAtRoot reconstruction.ambient) fA
      (cumulant.coherent.value reconstruction.ambient.previousLabels))
    (singleIntegrable : ∀ root : Definition514SingleRoot
      reconstruction.ambient.molecule reconstruction.ambient.previousLabels,
      Definition514MarkedEquation542Integrable penrose
        (definition514CanonicalSingleEmptyMarkedComponent reconstruction.ambient root)
        fA (cumulant.coherent.value ∅))
    (h515retained : Definition57Equation515DataAtPair penrose
      (source := definition514MarkedOneLayerMolecule
        (definition514CanonicalRetainedMarkedExactFAtRoot reconstruction.ambient))
      (target := definition514MarkedOneLayerMolecule
        (definition514Equation561RealizedMarkedComponent realization none))
      reconstruction.retainedDataIso.dataIso)
    (h515single : ∀ root : Definition514SingleRoot
      reconstruction.ambient.molecule reconstruction.ambient.previousLabels,
      Definition57Equation515DataAtPair penrose
        (source := definition514MarkedOneLayerMolecule
          (definition514CanonicalSingleEmptyMarkedComponent reconstruction.ambient root))
        (target := definition514MarkedOneLayerMolecule
          (definition514Equation561RealizedMarkedComponent realization
            (some (reconstruction.discardedRootEquiv root))))
        (reconstruction.singleDataIso root).dataIso)
    (h515ambientOrbit : Definition514MarkedOrbitEquation515Data penrose
      reconstruction.ambient)
    (h515componentOrbit : ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514MarkedOrbitEquation515Data penrose
        (definition514Equation561RealizedMarkedComponent realization part))
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542OrbitAverage penrose reconstruction.ambient
        epsilon fA cumulant.coherent z =
      ∏ part, definition514MarkedEquation542OrbitAverage penrose
        (definition514Equation561RealizedMarkedComponent realization part)
        epsilon fA cumulant.coherent
        (definition514Equation561RootRestriction realization z part) :=
  definition514Equation561ConstructedAmbientMarkedOrbitAverage_eq_ofOrbitConstant
    h515ambientOrbit h515componentOrbit epsilon fA cumulant.coherent z
    (definition514Equation561RealizedWeightFactorization_ofEquation560 penrose
      reconstruction epsilon hepsilon fA cumulant certificate retainedIntegrable
      singleIntegrable h515retained h515single z)

end

end Boltzmann.HardSphere
