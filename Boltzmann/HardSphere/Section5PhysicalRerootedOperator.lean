module

public import Boltzmann.HardSphere.Section5PhysicalSourceRerootWeight
public import Boltzmann.HardSphere.Section5TopologicalCreatedClassSum

/-!
# Actual physical class operators are independent of fixed root markers

Use the proved pointwise physical product identity and AE complete source
weight identity. Both existing supported null-image laws remove the weight
disagreement from all raw preimages. The original source/created operator
readback then gives the same identity on the existing created quotient.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)

/-- ONE output conull set precedes all densities in fixed-root invariance
of the complete original source operator, on its full physical raw fibers. -/
theorem ae_physicalSourceClassOperator_reroot
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (roots : Finset ℕ) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        physicalSourceClassOperator hd positive two tau
            (definition510Equation525PhysicalExtensionalSourceClass (physicalSourceReroot source roots)) density output =
          physicalSourceClassOperator hd positive two tau
            (definition510Equation525PhysicalExtensionalSourceClass source) density output := by
  let moved := physicalSourceReroot source roots
  let firstTarget := definition510Equation525PhysicalForget moved
  let secondTarget := definition510Equation525PhysicalForget source
  let firstProduct := ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
    (definition57PhysicalClusterSubsets (definition510Equation525PhysicalCreatedTargetOneLayerMolecule firstTarget)
      (definition510PhysicalCreatedCanonicalCarrierBoundary firstTarget).toExactBoundary) tau.1
  let secondProduct := ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
    (definition57PhysicalClusterSubsets (definition510Equation525PhysicalCreatedTargetOneLayerMolecule secondTarget)
      (definition510PhysicalCreatedCanonicalCarrierBoundary secondTarget).toExactBoundary) tau.1
  let firstWeight := physicalSourceWeight hd positive two tau.1 moved
  let secondWeight := physicalSourceWeight hd positive two tau.1 source
  let bad := {initial | firstWeight initial ≠ secondWeight initial}
  have badNull : volume bad = 0 := ae_iff.mp (ae_physicalSourceWeight_reroot hd positive two tau source roots)
  have products : firstProduct = secondProduct :=
    funext fun initial => physicalSource_clusterProduct_reroot hd positive source roots tau.1 initial
  have firstNull : volume (firstProduct '' (bad ∩ {initial | firstWeight initial ≠ 0})) = 0 :=
    volume_physicalSourceWeight_supported_image_eq_zero hd positive two moved tau.1 tau.1 ⟨zero_le, le_rfl⟩ bad badNull
  have secondNull : volume (secondProduct '' (bad ∩ {initial | secondWeight initial ≠ 0})) = 0 :=
    volume_physicalSourceWeight_supported_image_eq_zero hd positive two source tau.1 tau.1 ⟨zero_le, le_rfl⟩ bad badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp firstNull, measure_eq_zero_iff_ae_notMem.mp secondNull,
    ae_physicalSourceClassOperator_eq_raw hd positive two tau moved,
    ae_physicalSourceClassOperator_eq_raw hd positive two tau source] with output avoidsFirst avoidsSecond firstRead secondRead
  intro density
  rw [(firstRead density).2, (secondRead density).2]
  exact raw_fibers_eq_of_avoids_weight_disagreement firstProduct secondProduct firstWeight secondWeight
    products output avoidsFirst avoidsSecond density

/-- Fixed rerooting preserves the complete actual operator on the EXISTING
created quotient, on one output conull set before every real density. -/
theorem ae_physicalCreatedClassOperator_reroot
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) (roots : Finset ℕ) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        physicalCreatedClassOperator hd positive two tau (physicalCreatedClassReroot cls roots) density output =
          physicalCreatedClassOperator hd positive two tau cls density output := by
  let source := definition510Equation525PhysicalChosenSourceOfCreated cls.out
  have originalClass : definition510Equation525PhysicalCreatedClass (definition510Equation525PhysicalForget source) = cls := by
    rw [definition510Equation525PhysicalForget_chosenSourceOfCreated]
    exact Quotient.out_eq cls
  have movedClass : definition510Equation525PhysicalCreatedClass
      (definition510Equation525PhysicalForget (physicalSourceReroot source roots)) = physicalCreatedClassReroot cls roots := by
    rw [← physicalCreatedClassReroot_source, originalClass]
  filter_upwards [ae_physicalSourceClassOperator_reroot hd positive two tau source roots,
    ae_physicalClassOperators_source_created (N := N) (ell := ell) (s_le_N := s_le_N) hd positive two tau]
    with output sourceRead classRead
  intro density
  have same := sourceRead density
  rw [classRead, classRead] at same
  change physicalCreatedClassOperator hd positive two tau
      (definition510Equation525PhysicalCreatedClass (definition510Equation525PhysicalForget (physicalSourceReroot source roots))) density output =
    physicalCreatedClassOperator hd positive two tau
      (definition510Equation525PhysicalCreatedClass (definition510Equation525PhysicalForget source)) density output at same
  rwa [originalClass, movedClass] at same

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
