module

public import Boltzmann.HardSphere.Section5CanonicalOperatorRelabel
public import Boltzmann.HardSphere.Section5ArbitrarySubsetNullImages
public import Boltzmann.HardSphere.ExtendedAESelectionIndependence

/-!
# Actual complementary subset operators under ambient relabeling

Reuse the actual subset-trajectory covariance and both genuine forward
null-image laws. The frozen complement is retained in the original physical
coordinates. The output AE set controls every raw predecessor before all
densities, including the empty subset.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
  (sigma : Equiv.Perm (Definition46ParticleLabel N))

/-- One input conull set transports every actual subset and every time,
with exactly frozen complementary coordinates. -/
theorem ae_actualSubsetExtendedFlow_relabel :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (lambda : Definition51ParticleSubset N) (query : ℝ≥0),
        actualSubsetExtendedFlow lambda hd positive Lambda Gamma query (fun label => initial (sigma label)) =
          fun label => actualSubsetExtendedFlow (lambda.image sigma) hd positive Lambda Gamma query initial (sigma label) := by
  filter_upwards [(particleRelabel_measurePreserving (d := d) sigma).quasiMeasurePreserving.ae
    (ae_allSubset_partialTrajectory_relabel hd positive Lambda Gamma)] with initial same
  intro lambda query
  funext label
  by_cases member : label ∈ lambda
  · have targetMember : sigma label ∈ lambda.image sigma := Finset.mem_image_of_mem sigma member
    unfold actualSubsetExtendedFlow
    rw [definition512ExtendedConfigurationMap_apply_mem _ _ _ _ member,
      definition512ExtendedConfigurationMap_apply_mem _ _ _ _ targetMember,
      definition51RestrictConfiguration_image, same lambda sigma query]
    change _ = partialTrajectory hd positive Lambda Gamma lambda
      (definition51RestrictConfiguration lambda (fun current => initial (sigma current))) query
      ((definition51SubsetLabelRelabelEquiv sigma lambda).symm ⟨sigma label, targetMember⟩)
    rw [show (definition51SubsetLabelRelabelEquiv sigma lambda).symm ⟨sigma label, targetMember⟩ =
      ⟨label, member⟩ from Subtype.ext (sigma.symm_apply_apply label)]
  · have absent : sigma label ∉ lambda.image sigma := by
      intro targetMember
      obtain ⟨original, present, equal⟩ := Finset.mem_image.mp targetMember
      exact member (sigma.injective equal ▸ present)
    unfold actualSubsetExtendedFlow
    rw [definition512ExtendedConfigurationMap_apply_not_mem _ _ _ _ member,
      definition512ExtendedConfigurationMap_apply_not_mem _ _ _ _ absent]

/-- Actual complete raw subset operators commute with the original ambient
coordinate action on one output conull set before every signed density. -/
theorem ae_actualSubsetOperator_relabel (lambda : Definition51ParticleSubset N) (query : ℝ≥0) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal (actualSubsetExtendedFlow lambda hd positive Lambda Gamma query) density
            (fun label => output (sigma label)) =
          phaseFiberSumReal (actualSubsetExtendedFlow (lambda.image sigma) hd positive Lambda Gamma query)
            (fun initial => density (fun label => initial (sigma label))) output := by
  let P : Definition51FullConfiguration d N ≃ᵐ Definition51FullConfiguration d N := {
    toEquiv := particleRelabelEquiv sigma
    measurable_toFun := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
    measurable_invFun := measurable_pi_lambda _ (fun _ => measurable_pi_apply _) }
  have preserving : MeasurePreserving P volume volume := particleRelabel_measurePreserving sigma
  let first := actualSubsetExtendedFlow lambda hd positive Lambda Gamma query
  let second := actualSubsetExtendedFlow (lambda.image sigma) hd positive Lambda Gamma query
  let conjugate := fun initial => P.symm (first (P initial))
  have equal : conjugate =ᵐ[volume] second := by
    filter_upwards [ae_actualSubsetExtendedFlow_relabel hd positive Lambda Gamma sigma] with initial same
    exact (congrArg P.symm (same lambda query)).trans (P.symm_apply_apply (second initial))
  have conjugateNull (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
      volume (conjugate '' bad) = 0 := by
    have movedNull : volume (P '' bad) = 0 := by
      rw [P.image_eq_preimage_symm]
      exact (preserving.symm P).quasiMeasurePreserving.preimage_null null
    have reachedNull := actualSubsetExtendedFlow_null_image_of_subset lambda hd positive Lambda Gamma query (P '' bad) movedNull
    have inverseNull : volume (P.symm '' (first '' (P '' bad))) = 0 := by
      rw [P.symm.image_eq_preimage_symm]
      exact preserving.quasiMeasurePreserving.preimage_null reachedNull
    simpa only [Set.image_image, Function.comp_def, conjugate] using inverseNull
  filter_upwards [ae_rawFiber_sum_congr_of_nullImages volume volume conjugate second equal conjugateNull
    (actualSubsetExtendedFlow_null_image_of_subset (lambda.image sigma) hd positive Lambda Gamma query)]
    with output compared
  intro density
  let equivalence : {initial // conjugate initial = output} ≃
      {initial // first initial = P output} := Equiv.subtypeEquiv P.toEquiv (fun _ => P.symm_apply_eq)
  have reindex := equivalence.tsum_eq (fun initial => density initial.1)
  exact reindex.symm.trans (compared (fun initial => density (P initial)))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
