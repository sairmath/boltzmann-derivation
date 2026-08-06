import Boltzmann.Statistical.SymmetricDensity

/-!
# Grand-canonical initial ensemble

This file encodes paper equations (1.6)-(1.8).  Sector densities are defined
on ambient labeled configuration spaces and vanish off the non-overlap domain.
The factor `1/N!` belongs to the sector law and partition sum; it is not part
of `W₀,N` itself.
-/

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- A measurable nonnegative one-particle density of total mass one, as fixed
at the start of paper Definition 1.3. -/
structure OneParticleProbabilityDensity (d : ℕ) where
  toFun : Boltzmann.PhasePoint d → ℝ≥0∞
  measurable_toFun : Measurable toFun
  lintegral_eq_one : ∫⁻ z, toFun z ∂volume = 1

instance {d : ℕ} : CoeFun (OneParticleProbabilityDensity d)
    (fun _ => Boltzmann.PhasePoint d → ℝ≥0∞) :=
  ⟨OneParticleProbabilityDensity.toFun⟩

/-- The Boltzmann-Grad activity `ε^(-(d-1))`. The paper always uses this
quantity under the hypotheses `d ≥ 2` and `ε > 0`. -/
def boltzmannGradActivity (d : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal ε)⁻¹ ^ (d - 1)

/-- The unlabeled-sector coefficient `1/N!` appearing in equations (1.6) and
(1.8). -/
def inverseFactorial (N : ℕ) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹

@[simp]
theorem inverseFactorial_zero : inverseFactorial 0 = 1 := by
  simp [inverseFactorial]

/-- The numerator of equation (1.7), before multiplication by `Z⁻¹`. -/
def unnormalizedInitialSectorDensity {d N : ℕ} (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) : ConfigurationDensity d N :=
  fun z =>
    boltzmannGradActivity d ε ^ N * productDensity f₀ z *
      nonoverlapIndicator d N ε z

/-- The `N`th positive-sector summand in the partition function (1.8). -/
def partitionSectorTerm (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) (N : ℕ) : ℝ≥0∞ :=
  inverseFactorial N *
    ∫⁻ z : Boltzmann.Configuration d N,
      unnormalizedInitialSectorDensity ε f₀ z ∂volume

/-- The `N = 0` sector is exactly the vacuum mass one. -/
@[simp]
theorem partitionSectorTerm_zero (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    partitionSectorTerm d ε f₀ 0 = 1 := by
  simp [partitionSectorTerm, unnormalizedInitialSectorDensity, productDensity,
    nonoverlapIndicator, Boltzmann.Nonoverlap]
  rw [Boltzmann.configuration_volume_eq_pi]
  exact Measure.pi_empty_univ _

/-- The partition function in equation (1.8), written literally as the vacuum
mass one plus the sum over `N ≥ 1`. -/
def grandCanonicalPartitionFunction (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) : ℝ≥0∞ :=
  1 + ∑' n : ℕ, partitionSectorTerm d ε f₀ (n + 1)

/-- Summing the vacuum sector together with every positive sector recovers
the literal partition function. -/
theorem tsum_partitionSectorTerm (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    (∑' N : ℕ, partitionSectorTerm d ε f₀ N) =
      grandCanonicalPartitionFunction d ε f₀ := by
  rw [tsum_eq_zero_add' ENNReal.summable, partitionSectorTerm_zero]
  rfl

/-- The partition function contains the vacuum mass and is therefore at
least one. -/
theorem one_le_grandCanonicalPartitionFunction (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    1 ≤ grandCanonicalPartitionFunction d ε f₀ := by
  simp [grandCanonicalPartitionFunction]

/-- The partition function cannot vanish, independently of whether its
positive-sector sum is finite. -/
theorem grandCanonicalPartitionFunction_ne_zero (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    grandCanonicalPartitionFunction d ε f₀ ≠ 0 := by
  exact ne_of_gt (zero_lt_one.trans_le
    (one_le_grandCanonicalPartitionFunction d ε f₀))

/-- Finiteness of the partition function. This is a genuine analytic
obligation and is not hidden in the raw definition. -/
def PartitionFunctionFinite (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) : Prop :=
  grandCanonicalPartitionFunction d ε f₀ ≠ ⊤

/-- Equation (1.7). There is deliberately no factorial in this density. -/
def initialSectorDensity {d N : ℕ} (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) : ConfigurationDensity d N :=
  fun z =>
    (grandCanonicalPartitionFunction d ε f₀)⁻¹ *
      unnormalizedInitialSectorDensity ε f₀ z

/-- Pointwise expansion of equation (1.7), making the absence of an internal
factorial explicit. -/
theorem initialSectorDensity_eq {d N : ℕ} (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞)
    (z : Boltzmann.Configuration d N) :
    initialSectorDensity ε f₀ z =
      (grandCanonicalPartitionFunction d ε f₀)⁻¹ *
        boltzmannGradActivity d ε ^ N * productDensity f₀ z *
          nonoverlapIndicator d N ε z := by
  simp [initialSectorDensity, unnormalizedInitialSectorDensity, mul_assoc]

/-- Equation (1.6)'s sector measure. The `1/N!` is applied here, outside the
sector density. -/
def sectorMeasure {d N : ℕ} (W : ConfigurationDensity d N) :
    Measure (Boltzmann.Configuration d N) :=
  inverseFactorial N • (volume.withDensity W)

/-- Measurable sets have exactly the sector probability formula (1.6). -/
theorem sectorMeasure_apply {d N : ℕ} (W : ConfigurationDensity d N)
    {A : Set (Boltzmann.Configuration d N)} (hA : MeasurableSet A) :
    sectorMeasure W A = inverseFactorial N * ∫⁻ z in A, W z ∂volume := by
  rw [sectorMeasure, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ hA]

/-- The initial sector measure obtained from equation (1.7). -/
def initialSectorMeasure {d N : ℕ} (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    Measure (Boltzmann.Configuration d N) :=
  sectorMeasure (initialSectorDensity (N := N) ε f₀)

/-- The mass of one normalized initial sector is `Z⁻¹` times its
unnormalized partition summand. -/
theorem initialSectorMeasure_univ {d N : ℕ} (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    initialSectorMeasure (N := N) ε f₀ Set.univ =
      (grandCanonicalPartitionFunction d ε f₀)⁻¹ *
        partitionSectorTerm d ε f₀ N := by
  rw [initialSectorMeasure, sectorMeasure_apply _ MeasurableSet.univ,
    setLIntegral_univ]
  unfold initialSectorDensity
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
    (grandCanonicalPartitionFunction_ne_zero d ε f₀))]
  unfold partitionSectorTerm
  ac_rfl

/-- Total mass of the initial grand-canonical law, summed over particle-number
sectors. -/
def totalInitialGrandCanonicalMass (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' N : ℕ, initialSectorMeasure (N := N) ε f₀ Set.univ

/-- A finite partition function normalizes the full grand-canonical law to
mass one. -/
theorem totalInitialGrandCanonicalMass_eq_one {d : ℕ} {ε : ℝ}
    {f₀ : Boltzmann.PhasePoint d → ℝ≥0∞}
    (hFinite : PartitionFunctionFinite d ε f₀) :
    totalInitialGrandCanonicalMass d ε f₀ = 1 := by
  unfold totalInitialGrandCanonicalMass
  simp_rw [initialSectorMeasure_univ]
  rw [ENNReal.tsum_mul_left, tsum_partitionSectorTerm]
  exact ENNReal.inv_mul_cancel
    (grandCanonicalPartitionFunction_ne_zero d ε f₀) hFinite

/-- The unnormalized initial sector density is symmetric. -/
theorem permutationInvariant_unnormalizedInitialSectorDensity {d N : ℕ}
    (ε : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    PermutationInvariant (unnormalizedInitialSectorDensity (N := N) ε f₀) := by
  intro σ z
  unfold unnormalizedInitialSectorDensity
  rw [(permutationInvariant_productDensity f₀) σ z,
    (permutationInvariant_nonoverlapIndicator d N ε) σ z]

/-- The normalized initial sector density is symmetric. -/
theorem permutationInvariant_initialSectorDensity {d N : ℕ}
    (ε : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    PermutationInvariant (initialSectorDensity (N := N) ε f₀) := by
  intro σ z
  unfold initialSectorDensity
  rw [(permutationInvariant_unnormalizedInitialSectorDensity ε f₀) σ z]

/-- The unnormalized initial sector density vanishes off `D_N^ε`. -/
theorem supportedOnNonoverlap_unnormalizedInitialSectorDensity {d N : ℕ}
    (ε : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    SupportedOnNonoverlap ε
      (unnormalizedInitialSectorDensity (N := N) ε f₀) := by
  intro z hz
  simp [unnormalizedInitialSectorDensity, nonoverlapIndicator, hz]

/-- The normalized initial sector density vanishes off `D_N^ε`. -/
theorem supportedOnNonoverlap_initialSectorDensity {d N : ℕ}
    (ε : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    SupportedOnNonoverlap ε (initialSectorDensity (N := N) ε f₀) := by
  intro z hz
  rw [initialSectorDensity,
    supportedOnNonoverlap_unnormalizedInitialSectorDensity ε f₀ z hz, mul_zero]

/-- Measurability of the unnormalized sector density follows from
measurability of the one-particle factor. -/
theorem measurable_unnormalizedInitialSectorDensity {d N : ℕ} {ε : ℝ}
    {f₀ : Boltzmann.PhasePoint d → ℝ≥0∞} (hf₀ : Measurable f₀) :
    Measurable (unnormalizedInitialSectorDensity (N := N) ε f₀) := by
  unfold unnormalizedInitialSectorDensity
  exact (measurable_const.mul (measurable_productDensity hf₀)).mul
    (measurable_nonoverlapIndicator d N ε)

/-- The normalized initial sector density is measurable. -/
theorem measurable_initialSectorDensity {d N : ℕ} {ε : ℝ}
    {f₀ : Boltzmann.PhasePoint d → ℝ≥0∞} (hf₀ : Measurable f₀) :
    Measurable (initialSectorDensity (N := N) ε f₀) := by
  unfold initialSectorDensity
  exact measurable_const.mul (measurable_unnormalizedInitialSectorDensity hf₀)

end

end Boltzmann.Statistical
