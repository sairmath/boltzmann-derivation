module

public import Boltzmann.HardSphere.Section5ActualSubsetConditionalIntegral

/-!
# Actual complementary T mass in the original retained subset coordinates

The literal selected and complementary carriers swap by exact label
identities. Transport the proved actual conditional T mass law through
these measure-preserving finite-label charts, retaining the original merge.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section
local instance dualComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

variable {d N : ℕ} (lambda : Definition51ParticleSubset N)

private def complementLabelSwap : Definition51ComplementLabel lambda ≃
    Definition51SubsetLabel (Finset.univ \ lambda) :=
  Equiv.subtypeEquivRight (fun label => by simp)

private def retainedLabelSwap : Definition51SubsetLabel lambda ≃
    Definition51ComplementLabel (Finset.univ \ lambda) :=
  Equiv.subtypeEquivRight (fun label => by simp)

private def complementaryNative : Definition51ComplementConfiguration d lambda ≃ᵐ
    Configuration d (actualSubsetParticleCount (Finset.univ \ lambda)) :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Definition51SubsetLabel (Finset.univ \ lambda) => PhasePoint d)
    (complementLabelSwap lambda)).trans
      (definition51SubsetConfigurationMeasurableEquiv d (Finset.univ \ lambda))

private def retainedFrozen : Definition51PartialConfiguration d lambda ≃ᵐ
    Definition51ComplementConfiguration d (Finset.univ \ lambda) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : Definition51ComplementLabel (Finset.univ \ lambda) => PhasePoint d)
    (retainedLabelSwap lambda)

private theorem complementaryNative_preserving :
    MeasurePreserving (complementaryNative (d := d) lambda) volume volume :=
  (measurePreserving_definition51SubsetConfigurationEquiv d (Finset.univ \ lambda)).comp
    (volume_measurePreserving_piCongrLeft
      (fun _ : Definition51SubsetLabel (Finset.univ \ lambda) => PhasePoint d) (complementLabelSwap lambda))

private theorem retainedFrozen_preserving :
    MeasurePreserving (retainedFrozen (d := d) lambda) volume volume :=
  volume_measurePreserving_piCongrLeft
    (fun _ : Definition51ComplementLabel (Finset.univ \ lambda) => PhasePoint d) (retainedLabelSwap lambda)

private theorem swapped_merge (retained : Definition51PartialConfiguration d lambda)
    (complement : Definition51ComplementConfiguration d lambda) :
    (actualSubsetProductCoordinates (Finset.univ \ lambda)).symm
      (complementaryNative lambda complement, retainedFrozen lambda retained) =
        definition51MergeConfiguration lambda retained complement := by
  let rename := MeasurableEquiv.piCongrLeft
    (fun _ : Definition51SubsetLabel (Finset.univ \ lambda) => PhasePoint d) (complementLabelSwap lambda)
  change definition51MergeConfiguration (Finset.univ \ lambda)
    ((definition51SubsetConfigurationMeasurableEquiv d (Finset.univ \ lambda)).symm
      (definition51SubsetConfigurationMeasurableEquiv d (Finset.univ \ lambda) (rename complement)))
    (retainedFrozen lambda retained) = _
  rw [MeasurableEquiv.symm_apply_apply]
  funext label
  by_cases member : label ∈ lambda
  · have absent : label ∉ Finset.univ \ lambda := by simp [member]
    rw [definition51MergeConfiguration_apply_not_mem _ _ _ label absent,
      definition51MergeConfiguration_apply_mem _ _ _ label member]
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Definition51ComplementLabel (Finset.univ \ lambda) => PhasePoint d)
      (retainedLabelSwap lambda) retained ⟨label, member⟩
  · have present : label ∈ Finset.univ \ lambda := by simp [member]
    rw [definition51MergeConfiguration_apply_mem _ _ _ label present,
      definition51MergeConfiguration_apply_not_mem _ _ _ label member]
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Definition51SubsetLabel (Finset.univ \ lambda) => PhasePoint d)
      (complementLabelSwap lambda) complement ⟨label, member⟩

/-- Integrating the actual complementary operator at AE fixed original
retained coordinates removes T, from the original full input L1 alone. -/
theorem ae_actualComplementOperator_integral
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (query : ℝ≥0)
    (capPositive : 1 ≤ Lambda) (density : Definition51FullConfiguration d N → ℝ)
    (inputL1 : Integrable density volume) :
    ∀ᵐ retained : Definition51PartialConfiguration d lambda ∂volume,
      (∫ complement : Definition51ComplementConfiguration d lambda,
        phaseFiberSumReal (actualSubsetExtendedFlow (Finset.univ \ lambda) hd positive Lambda Gamma query) density
          (definition51MergeConfiguration lambda retained complement)) =
        ∫ complement : Definition51ComplementConfiguration d lambda,
          density (definition51MergeConfiguration lambda retained complement) := by
  have conditional := ae_actualSubsetOperator_fixedComplement_integrable_integral
    (Finset.univ \ lambda) hd positive Lambda Gamma query capPositive density inputL1
  filter_upwards [(retainedFrozen_preserving (d := d) lambda).quasiMeasurePreserving.ae conditional]
    with retained law
  have changeIntegral (f : Configuration d (actualSubsetParticleCount (Finset.univ \ lambda)) → ℝ) :=
    (complementaryNative_preserving (d := d) lambda).integral_comp' f
  simp_rw [← swapped_merge lambda retained]
  exact (changeIntegral _).trans (law.2.2.trans (changeIntegral _).symm)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
