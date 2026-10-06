module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalMarginalNormalizationCoordinates
public import Boltzmann.Statistical.ConfigurationAppend

/-!
# Standard finite coordinates for the normalized physical marginal

After the root-fixed normalization used below equation (5.37), a retained
class with particle count `m` occupies the literal one-based interval
`[1,m]`.  Its discarded complement in an ambient `N`-particle sector is the
consecutive interval `[m+1,N]`.  This file gives explicit equivalences from
those two label carriers to `Fin m` and `Fin (N-m)` and lifts them to
measure-preserving configuration equivalences.

The coordinate formulas are canonical: retained label `j` is sent to
zero-based index `j-1`, while discarded label `j` is sent to `j-(m+1)`.
They are the exact carrier adapters needed to compare the normalized
physical marginal with `Statistical.appendConfiguration` and the standard
grand-canonical tail integral.  No density, flow, Penrose, covariance, or
marginal-to-tail integrand identity is asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory

noncomputable section

private theorem equivCastFin_symm_value
    {first second : ℕ} (equal : first = second) (index : Fin second) :
    ((Equiv.cast (congrArg Fin equal)).symm index).1 = index.1 := by
  subst second
  rfl

/-! ## Explicit normalized label coordinates -/

/-- The retained labels complementary to the normalized discarded subset
are exactly `Fin m`, in increasing physical-label order. -/
def definition538PhysicalMarginalNormalizedRetainedLabelEquiv
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    Definition51ComplementLabel
        (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained) ≃
      Fin (definition537PhysicalRetainedParticleCount retained) where
  toFun label := by
    let m := definition537PhysicalRetainedParticleCount retained
    have interval_mem : label.1.1 ∈ Finset.Icc 1 m := by
      by_contra not_mem
      exact label.2
        ((definition538_mem_physicalRetainedNormalizedDiscardedParticleSubset_iff
          retained label.1).mpr not_mem)
    exact ⟨label.1.1 - 1, by
      have bounds := Finset.mem_Icc.mp interval_mem
      omega⟩
  invFun index := by
    let m := definition537PhysicalRetainedParticleCount retained
    have m_le : m ≤ s + n :=
      definition538PhysicalRetainedParticleCount_le_ambient retained
    let label : Definition46ParticleLabel (s + n) :=
      ⟨index.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    refine ⟨label, ?_⟩
    intro discarded_mem
    have not_interval :=
      (definition538_mem_physicalRetainedNormalizedDiscardedParticleSubset_iff
        retained label).mp discarded_mem
    apply not_interval
    change index.1 + 1 ∈ Finset.Icc 1 m
    exact Finset.mem_Icc.mpr ⟨by omega, by
      have index_lt := index.2
      omega⟩
  left_inv label := by
    apply Subtype.ext
    apply Subtype.ext
    have interval_mem : label.1.1 ∈ Finset.Icc 1
        (definition537PhysicalRetainedParticleCount retained) := by
      by_contra not_mem
      exact label.2
        ((definition538_mem_physicalRetainedNormalizedDiscardedParticleSubset_iff
          retained label.1).mpr not_mem)
    have bounds := Finset.mem_Icc.mp interval_mem
    simp only
    omega
  right_inv index := by
    apply Fin.ext
    simp only
    omega

/-- A retained normalized label has physical value `1+i` at zero-based
index `i`. -/
@[simp]
theorem definition538PhysicalMarginalNormalizedRetainedLabelEquiv_symm_value
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (index : Fin (definition537PhysicalRetainedParticleCount retained)) :
    ((definition538PhysicalMarginalNormalizedRetainedLabelEquiv retained).symm
      index).1.1 = index.1 + 1 :=
  rfl

/-- The normalized discarded interval is exactly `Fin (N-m)`, in increasing
physical-label order. -/
def definition538PhysicalMarginalNormalizedDiscardedLabelEquiv
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    Definition51SubsetLabel
        (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained) ≃
      Fin ((s + n) - definition537PhysicalRetainedParticleCount retained) where
  toFun label := by
    let m := definition537PhysicalRetainedParticleCount retained
    have not_interval : label.1.1 ∉ Finset.Icc 1 m :=
      (definition538_mem_physicalRetainedNormalizedDiscardedParticleSubset_iff
        retained label.1).mp label.2
    have ambient_bounds := Finset.mem_Icc.mp label.1.2
    have m_le : m ≤ s + n :=
      definition538PhysicalRetainedParticleCount_le_ambient retained
    have m_lt_label : m < label.1.1 := by
      by_contra not_lt
      exact not_interval
        (Finset.mem_Icc.mpr ⟨ambient_bounds.1, by omega⟩)
    exact ⟨label.1.1 - (m + 1), by omega⟩
  invFun index := by
    let m := definition537PhysicalRetainedParticleCount retained
    have m_le : m ≤ s + n :=
      definition538PhysicalRetainedParticleCount_le_ambient retained
    let label : Definition46ParticleLabel (s + n) :=
      ⟨m + 1 + index.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    refine ⟨label, ?_⟩
    apply
      (definition538_mem_physicalRetainedNormalizedDiscardedParticleSubset_iff
        retained label).mpr
    intro interval_mem
    have bounds := Finset.mem_Icc.mp interval_mem
    have upper := bounds.2
    change m + 1 + index.1 ≤ m at upper
    omega
  left_inv label := by
    apply Subtype.ext
    apply Subtype.ext
    let m := definition537PhysicalRetainedParticleCount retained
    have not_interval : label.1.1 ∉ Finset.Icc 1 m :=
      (definition538_mem_physicalRetainedNormalizedDiscardedParticleSubset_iff
        retained label.1).mp label.2
    have ambient_bounds := Finset.mem_Icc.mp label.1.2
    have m_lt_label : m < label.1.1 := by
      by_contra not_lt
      exact not_interval
        (Finset.mem_Icc.mpr ⟨ambient_bounds.1, by omega⟩)
    simp only
    omega
  right_inv index := by
    apply Fin.ext
    simp only
    omega

/-- A discarded normalized label has physical value `m+1+i` at zero-based
tail index `i`. -/
@[simp]
theorem definition538PhysicalMarginalNormalizedDiscardedLabelEquiv_symm_value
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (index : Fin
      ((s + n) - definition537PhysicalRetainedParticleCount retained)) :
    ((definition538PhysicalMarginalNormalizedDiscardedLabelEquiv retained).symm
      index).1.1 =
      definition537PhysicalRetainedParticleCount retained + 1 + index.1 :=
  by
    let equivalence :=
      definition538PhysicalMarginalNormalizedDiscardedLabelEquiv retained
    let source := equivalence.symm index
    let m := definition537PhysicalRetainedParticleCount retained
    have not_interval : source.1.1 ∉ Finset.Icc 1 m :=
      (definition538_mem_physicalRetainedNormalizedDiscardedParticleSubset_iff
        retained source.1).mp source.2
    have ambient_bounds := Finset.mem_Icc.mp source.1.2
    have m_lt_source : m < source.1.1 := by
      by_contra not_lt
      exact not_interval
        (Finset.mem_Icc.mpr ⟨ambient_bounds.1, by omega⟩)
    have apply_eq := congrArg Fin.val (equivalence.apply_symm_apply index)
    change source.1.1 - (m + 1) = index.1 at apply_eq
    change source.1.1 = m + 1 + index.1
    omega

/-! ## Configuration equivalences and phase volume -/

/-- Reindex normalized retained coordinates by `Fin m` in increasing
physical-label order. -/
def definition538PhysicalMarginalNormalizedRetainedConfigurationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    Definition51ComplementConfiguration d
        (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained) ≃ᵐ
      Boltzmann.Configuration d
        (definition537PhysicalRetainedParticleCount retained) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : Fin (definition537PhysicalRetainedParticleCount retained) ↦
      Boltzmann.PhasePoint d)
    (definition538PhysicalMarginalNormalizedRetainedLabelEquiv retained)

/-- Reindex normalized discarded coordinates by the standard tail carrier
`Fin (N-m)`. -/
def definition538PhysicalMarginalNormalizedDiscardedConfigurationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    Definition51PartialConfiguration d
        (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained) ≃ᵐ
      Boltzmann.Configuration d
        ((s + n) - definition537PhysicalRetainedParticleCount retained) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : Fin
      ((s + n) - definition537PhysicalRetainedParticleCount retained) ↦
        Boltzmann.PhasePoint d)
    (definition538PhysicalMarginalNormalizedDiscardedLabelEquiv retained)

@[simp]
theorem
    definition538PhysicalMarginalNormalizedRetainedConfigurationMeasurableEquiv_apply
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (configuration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained))
    (index : Fin (definition537PhysicalRetainedParticleCount retained)) :
    definition538PhysicalMarginalNormalizedRetainedConfigurationMeasurableEquiv
        d retained configuration index =
      configuration
        ((definition538PhysicalMarginalNormalizedRetainedLabelEquiv
          retained).symm index) := by
  simp [definition538PhysicalMarginalNormalizedRetainedConfigurationMeasurableEquiv,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

@[simp]
theorem
    definition538PhysicalMarginalNormalizedDiscardedConfigurationMeasurableEquiv_apply
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (configuration : Definition51PartialConfiguration d
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained))
    (index : Fin
      ((s + n) - definition537PhysicalRetainedParticleCount retained)) :
    definition538PhysicalMarginalNormalizedDiscardedConfigurationMeasurableEquiv
        d retained configuration index =
      configuration
        ((definition538PhysicalMarginalNormalizedDiscardedLabelEquiv
          retained).symm index) := by
  simp [definition538PhysicalMarginalNormalizedDiscardedConfigurationMeasurableEquiv,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- The explicit normalized retained-coordinate adapter preserves phase
volume. -/
theorem
    measurePreserving_definition538PhysicalMarginalNormalizedRetainedConfigurationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    MeasurePreserving
      (definition538PhysicalMarginalNormalizedRetainedConfigurationMeasurableEquiv
        d retained) := by
  exact MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Fin (definition537PhysicalRetainedParticleCount retained) ↦
      Boltzmann.PhasePoint d)
    (definition538PhysicalMarginalNormalizedRetainedLabelEquiv retained)

/-- The explicit normalized discarded-coordinate adapter preserves phase
volume. -/
theorem
    measurePreserving_definition538PhysicalMarginalNormalizedDiscardedConfigurationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    MeasurePreserving
      (definition538PhysicalMarginalNormalizedDiscardedConfigurationMeasurableEquiv
        d retained) := by
  exact MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Fin
      ((s + n) - definition537PhysicalRetainedParticleCount retained) ↦
        Boltzmann.PhasePoint d)
    (definition538PhysicalMarginalNormalizedDiscardedLabelEquiv retained)

/-! ## The exact shifted tail carrier -/

/-- In the shifted ambient sector `n = m-s+k`, the normalized discarded
block has exactly `k` coordinates. -/
theorem definition538PhysicalMarginalNormalizedDiscardedCount_eq_shifted
    {ell s n k : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (n_eq : n =
      definition537PhysicalRetainedParticleCount retained - s + k) :
    (s + n) - definition537PhysicalRetainedParticleCount retained = k := by
  have count_le :=
    definition538PhysicalRetainedParticleCount_le_ambient retained
  omega

/-- The normalized discarded labels specialized to the shifted tail index
`k`, rather than the definitionally equivalent ambient difference `N-m`. -/
def definition538PhysicalMarginalNormalizedShiftedDiscardedLabelEquiv
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (k : ℕ)
    (n_eq : n =
      definition537PhysicalRetainedParticleCount retained - s + k) :
    Definition51SubsetLabel
        (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained) ≃ Fin k :=
  (definition538PhysicalMarginalNormalizedDiscardedLabelEquiv retained).trans
    (Equiv.cast (congrArg Fin
      (definition538PhysicalMarginalNormalizedDiscardedCount_eq_shifted
        retained s_le_particleCount n_eq)))

/-- The shifted discarded label at tail index `i` has literal physical value
`m+1+i`. -/
@[simp]
theorem
    definition538PhysicalMarginalNormalizedShiftedDiscardedLabelEquiv_symm_value
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (k : ℕ)
    (n_eq : n =
      definition537PhysicalRetainedParticleCount retained - s + k)
    (index : Fin k) :
    ((definition538PhysicalMarginalNormalizedShiftedDiscardedLabelEquiv
      retained s_le_particleCount k n_eq).symm index).1.1 =
      definition537PhysicalRetainedParticleCount retained + 1 + index.1 := by
  let countEq :=
    definition538PhysicalMarginalNormalizedDiscardedCount_eq_shifted
      retained s_le_particleCount n_eq
  let castEquiv := Equiv.cast (congrArg Fin countEq)
  have castValue : (castEquiv.symm index).1 = index.1 := by
    exact equivCastFin_symm_value countEq index
  change
    ((definition538PhysicalMarginalNormalizedDiscardedLabelEquiv retained).symm
      (castEquiv.symm index)).1.1 = _
  rw [definition538PhysicalMarginalNormalizedDiscardedLabelEquiv_symm_value,
    castValue]

/-- The exact normalized discarded configuration adapter with target
`Configuration d k` in the shifted ambient sector. -/
def
    definition538PhysicalMarginalNormalizedShiftedDiscardedConfigurationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (k : ℕ)
    (n_eq : n =
      definition537PhysicalRetainedParticleCount retained - s + k) :
    Definition51PartialConfiguration d
        (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained) ≃ᵐ
      Boltzmann.Configuration d k :=
  MeasurableEquiv.piCongrLeft
    (fun _ : Fin k ↦ Boltzmann.PhasePoint d)
    (definition538PhysicalMarginalNormalizedShiftedDiscardedLabelEquiv
      retained s_le_particleCount k n_eq)

@[simp]
theorem
    definition538PhysicalMarginalNormalizedShiftedDiscardedConfigurationMeasurableEquiv_apply
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (k : ℕ)
    (n_eq : n =
      definition537PhysicalRetainedParticleCount retained - s + k)
    (configuration : Definition51PartialConfiguration d
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained))
    (index : Fin k) :
    definition538PhysicalMarginalNormalizedShiftedDiscardedConfigurationMeasurableEquiv
        d retained s_le_particleCount k n_eq configuration index =
      configuration
        ((definition538PhysicalMarginalNormalizedShiftedDiscardedLabelEquiv
          retained s_le_particleCount k n_eq).symm index) := by
  simp [definition538PhysicalMarginalNormalizedShiftedDiscardedConfigurationMeasurableEquiv,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- Shifted discarded-coordinate normalization preserves the exact product
phase volume. -/
theorem
    measurePreserving_definition538PhysicalMarginalNormalizedShiftedDiscardedConfigurationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (k : ℕ)
    (n_eq : n =
      definition537PhysicalRetainedParticleCount retained - s + k) :
    MeasurePreserving
      (definition538PhysicalMarginalNormalizedShiftedDiscardedConfigurationMeasurableEquiv
        d retained s_le_particleCount k n_eq) := by
  exact MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Fin k ↦ Boltzmann.PhasePoint d)
    (definition538PhysicalMarginalNormalizedShiftedDiscardedLabelEquiv
      retained s_le_particleCount k n_eq)

/-- Integrability is invariant under the exact shifted discarded-coordinate
adapter. -/
theorem
    definition538_integrable_comp_physicalMarginalNormalizedShiftedDiscardedConfiguration_iff
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (k : ℕ)
    (n_eq : n =
      definition537PhysicalRetainedParticleCount retained - s + k)
    (integrand : Boltzmann.Configuration d k → ℝ) :
    Integrable
        (fun configuration : Definition51PartialConfiguration d
            (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
              retained) ↦
          integrand
            (definition538PhysicalMarginalNormalizedShiftedDiscardedConfigurationMeasurableEquiv
              d retained s_le_particleCount k n_eq configuration)) ↔
      Integrable integrand := by
  simpa only [Function.comp_def] using
    (measurePreserving_definition538PhysicalMarginalNormalizedShiftedDiscardedConfigurationMeasurableEquiv
      d retained s_le_particleCount k n_eq).integrable_comp_emb
      (definition538PhysicalMarginalNormalizedShiftedDiscardedConfigurationMeasurableEquiv
        d retained s_le_particleCount k n_eq).measurableEmbedding
      (g := integrand)

/-- Integration over the normalized discarded block is exactly integration
over the standard `Fin k` tail carrier. -/
theorem
    definition538_integral_comp_physicalMarginalNormalizedShiftedDiscardedConfiguration
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (k : ℕ)
    (n_eq : n =
      definition537PhysicalRetainedParticleCount retained - s + k)
    (integrand : Boltzmann.Configuration d k → ℝ) :
    (∫ configuration : Definition51PartialConfiguration d
        (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained),
      integrand
        (definition538PhysicalMarginalNormalizedShiftedDiscardedConfigurationMeasurableEquiv
          d retained s_le_particleCount k n_eq configuration) ∂volume) =
      ∫ configuration : Boltzmann.Configuration d k,
        integrand configuration ∂volume := by
  exact
    (measurePreserving_definition538PhysicalMarginalNormalizedShiftedDiscardedConfigurationMeasurableEquiv
      d retained s_le_particleCount k n_eq).integral_comp' integrand

/-- The shifted ambient sector has the exact retained-plus-tail size
`m+k`. -/
theorem definition538PhysicalMarginalNormalizedAmbient_eq_retained_add_shift
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (k : ℕ)
    (n_eq : n =
      definition537PhysicalRetainedParticleCount retained - s + k) :
    s + n = definition537PhysicalRetainedParticleCount retained + k := by
  omega

/-- The complete normalized one-based carrier specialized directly to the
shifted block `Fin (m+k)`. -/
def definition538PhysicalMarginalNormalizedShiftedFullLabelEquiv
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (k : ℕ)
    (n_eq : n =
      definition537PhysicalRetainedParticleCount retained - s + k) :
    Definition46ParticleLabel (s + n) ≃
      Fin (definition537PhysicalRetainedParticleCount retained + k) where
  toFun label := by
    have bounds := Finset.mem_Icc.mp label.2
    have ambient_eq :=
      definition538PhysicalMarginalNormalizedAmbient_eq_retained_add_shift
        retained s_le_particleCount k n_eq
    exact ⟨label.1 - 1, by omega⟩
  invFun index := by
    have ambient_eq :=
      definition538PhysicalMarginalNormalizedAmbient_eq_retained_add_shift
        retained s_le_particleCount k n_eq
    exact ⟨index.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  left_inv label := by
    apply Subtype.ext
    have bounds := Finset.mem_Icc.mp label.2
    simp only
    omega
  right_inv index := by
    apply Fin.ext
    simp only
    omega

@[simp]
theorem
    definition538PhysicalMarginalNormalizedShiftedFullLabelEquiv_symm_value
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (k : ℕ)
    (n_eq : n =
      definition537PhysicalRetainedParticleCount retained - s + k)
    (index : Fin
      (definition537PhysicalRetainedParticleCount retained + k)) :
    ((definition538PhysicalMarginalNormalizedShiftedFullLabelEquiv retained
      s_le_particleCount k n_eq).symm index).1 = index.1 + 1 :=
  rfl

/-- Reindex a complete normalized one-based configuration directly by the
shifted retained/tail block `Fin (m+k)`. -/
def
    definition538PhysicalMarginalNormalizedShiftedFullConfigurationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (k : ℕ)
    (n_eq : n =
      definition537PhysicalRetainedParticleCount retained - s + k) :
    Definition51FullConfiguration d (s + n) ≃ᵐ
      Boltzmann.Configuration d
        (definition537PhysicalRetainedParticleCount retained + k) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : Fin
      (definition537PhysicalRetainedParticleCount retained + k) ↦
        Boltzmann.PhasePoint d)
    (definition538PhysicalMarginalNormalizedShiftedFullLabelEquiv retained
      s_le_particleCount k n_eq)

@[simp]
theorem
    definition538PhysicalMarginalNormalizedShiftedFullConfigurationMeasurableEquiv_apply
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (k : ℕ)
    (n_eq : n =
      definition537PhysicalRetainedParticleCount retained - s + k)
    (configuration : Definition51FullConfiguration d (s + n))
    (index : Fin
      (definition537PhysicalRetainedParticleCount retained + k)) :
    definition538PhysicalMarginalNormalizedShiftedFullConfigurationMeasurableEquiv
        d retained s_le_particleCount k n_eq configuration index =
      configuration
        ((definition538PhysicalMarginalNormalizedShiftedFullLabelEquiv
          retained s_le_particleCount k n_eq).symm index) := by
  simp [definition538PhysicalMarginalNormalizedShiftedFullConfigurationMeasurableEquiv,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- In the exact shifted sector, normalized marginal merging is literally
the standard retained configuration followed by the `Fin k` tail. -/
theorem
    definition538PhysicalMarginalNormalizedShiftedMerge_eq_appendConfiguration
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (k : ℕ)
    (n_eq : n =
      definition537PhysicalRetainedParticleCount retained - s + k)
    (discardedConfiguration : Definition51PartialConfiguration d
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained))
    (retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained)) :
    definition538PhysicalMarginalNormalizedShiftedFullConfigurationMeasurableEquiv
        d retained s_le_particleCount k n_eq
        (definition51MergeConfiguration
          (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
            retained)
          discardedConfiguration retainedConfiguration) =
      Boltzmann.Statistical.appendConfiguration
        (definition538PhysicalMarginalNormalizedRetainedConfigurationMeasurableEquiv
          d retained retainedConfiguration)
        (definition538PhysicalMarginalNormalizedShiftedDiscardedConfigurationMeasurableEquiv
          d retained s_le_particleCount k n_eq discardedConfiguration) := by
  let m := definition537PhysicalRetainedParticleCount retained
  funext index
  refine Fin.addCases (m := m) (n := k) (fun retainedIndex ↦ ?_)
      (fun discardedIndex ↦ ?_) index
  · let fullLabel :=
      (definition538PhysicalMarginalNormalizedShiftedFullLabelEquiv retained
        s_le_particleCount k n_eq).symm (Fin.castAdd k retainedIndex)
    let retainedLabel :=
      (definition538PhysicalMarginalNormalizedRetainedLabelEquiv retained).symm
        retainedIndex
    have labels_eq : fullLabel = retainedLabel.1 := by
      apply Subtype.ext
      change retainedIndex.1 + 1 = retainedIndex.1 + 1
      rfl
    have retained_not_discarded : fullLabel ∉
        definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained := by
      rw [labels_eq]
      exact retainedLabel.2
    rw [definition538PhysicalMarginalNormalizedShiftedFullConfigurationMeasurableEquiv_apply,
      Boltzmann.Statistical.appendConfiguration_castAdd,
      definition51MergeConfiguration_apply_not_mem _ _ _ _
        retained_not_discarded,
      definition538PhysicalMarginalNormalizedRetainedConfigurationMeasurableEquiv_apply]
    apply congrArg retainedConfiguration
    apply Subtype.ext
    exact labels_eq
  · let fullLabel :=
      (definition538PhysicalMarginalNormalizedShiftedFullLabelEquiv retained
        s_le_particleCount k n_eq).symm (Fin.natAdd m discardedIndex)
    let discardedLabel :=
      (definition538PhysicalMarginalNormalizedShiftedDiscardedLabelEquiv
        retained s_le_particleCount k n_eq).symm discardedIndex
    have labels_eq : fullLabel = discardedLabel.1 := by
      apply Subtype.ext
      change fullLabel.1 = discardedLabel.1.1
      calc
        fullLabel.1 = m + discardedIndex.1 + 1 := rfl
        _ = m + 1 + discardedIndex.1 := by omega
        _ = discardedLabel.1.1 := by
          symm
          simpa only [m] using
            definition538PhysicalMarginalNormalizedShiftedDiscardedLabelEquiv_symm_value
              retained s_le_particleCount k n_eq discardedIndex
    have discarded_mem : fullLabel ∈
        definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained := by
      rw [labels_eq]
      exact discardedLabel.2
    rw [definition538PhysicalMarginalNormalizedShiftedFullConfigurationMeasurableEquiv_apply,
      Boltzmann.Statistical.appendConfiguration_natAdd,
      definition51MergeConfiguration_apply_mem _ _ _ _ discarded_mem,
      definition538PhysicalMarginalNormalizedShiftedDiscardedConfigurationMeasurableEquiv_apply]
    apply congrArg discardedConfiguration
    apply Subtype.ext
    exact labels_eq

/-! ## Exact block assembly -/

/-- The retained and discarded normalized block sizes add back to the exact
ambient particle count. -/
theorem definition538PhysicalMarginalNormalizedBlockCount_eq_ambient
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    definition537PhysicalRetainedParticleCount retained +
        ((s + n) - definition537PhysicalRetainedParticleCount retained) =
      s + n := by
  have count_le :=
    definition538PhysicalRetainedParticleCount_le_ambient retained
  omega

/-- The complete normalized one-based carrier, ordered as the retained block
followed by the discarded block. -/
def definition538PhysicalMarginalNormalizedFullBlockLabelEquiv
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    Definition46ParticleLabel (s + n) ≃
      Fin (definition537PhysicalRetainedParticleCount retained +
        ((s + n) - definition537PhysicalRetainedParticleCount retained)) where
  toFun label := by
    have bounds := Finset.mem_Icc.mp label.2
    have count_le :=
      definition538PhysicalRetainedParticleCount_le_ambient retained
    exact ⟨label.1 - 1, by omega⟩
  invFun index := by
    have count_le :=
      definition538PhysicalRetainedParticleCount_le_ambient retained
    exact ⟨index.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  left_inv label := by
    apply Subtype.ext
    have bounds := Finset.mem_Icc.mp label.2
    simp only
    omega
  right_inv index := by
    apply Fin.ext
    simp only
    omega

@[simp]
theorem
    definition538PhysicalMarginalNormalizedFullBlockLabelEquiv_symm_value
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (index : Fin
      (definition537PhysicalRetainedParticleCount retained +
        ((s + n) - definition537PhysicalRetainedParticleCount retained))) :
    ((definition538PhysicalMarginalNormalizedFullBlockLabelEquiv retained).symm
      index).1 = index.1 + 1 :=
  rfl

/-- Reindex a complete normalized one-based configuration by the exact
retained-then-discarded block carrier. -/
def definition538PhysicalMarginalNormalizedFullBlockConfigurationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    Definition51FullConfiguration d (s + n) ≃ᵐ
      Boltzmann.Configuration d
        (definition537PhysicalRetainedParticleCount retained +
          ((s + n) - definition537PhysicalRetainedParticleCount retained)) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : Fin
      (definition537PhysicalRetainedParticleCount retained +
        ((s + n) - definition537PhysicalRetainedParticleCount retained)) ↦
          Boltzmann.PhasePoint d)
    (definition538PhysicalMarginalNormalizedFullBlockLabelEquiv retained)

@[simp]
theorem
    definition538PhysicalMarginalNormalizedFullBlockConfigurationMeasurableEquiv_apply
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (configuration : Definition51FullConfiguration d (s + n))
    (index : Fin
      (definition537PhysicalRetainedParticleCount retained +
        ((s + n) - definition537PhysicalRetainedParticleCount retained))) :
    definition538PhysicalMarginalNormalizedFullBlockConfigurationMeasurableEquiv
        d retained configuration index =
      configuration
        ((definition538PhysicalMarginalNormalizedFullBlockLabelEquiv
          retained).symm index) := by
  simp [definition538PhysicalMarginalNormalizedFullBlockConfigurationMeasurableEquiv,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- Merging normalized physical marginal coordinates and then reindexing the
full configuration is exactly the standard retained/tail concatenation.
The retained block comes first and the discarded integration block second. -/
theorem definition538PhysicalMarginalNormalizedMerge_eq_appendConfiguration
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (discardedConfiguration : Definition51PartialConfiguration d
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained))
    (retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained)) :
    definition538PhysicalMarginalNormalizedFullBlockConfigurationMeasurableEquiv
        d retained
        (definition51MergeConfiguration
          (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
            retained)
          discardedConfiguration retainedConfiguration) =
      Boltzmann.Statistical.appendConfiguration
        (definition538PhysicalMarginalNormalizedRetainedConfigurationMeasurableEquiv
          d retained retainedConfiguration)
        (definition538PhysicalMarginalNormalizedDiscardedConfigurationMeasurableEquiv
          d retained discardedConfiguration) := by
  let m := definition537PhysicalRetainedParticleCount retained
  let k := (s + n) - m
  funext index
  refine Fin.addCases (m := m) (n := k) (fun retainedIndex ↦ ?_)
      (fun discardedIndex ↦ ?_) index
  · let fullLabel :=
      (definition538PhysicalMarginalNormalizedFullBlockLabelEquiv retained).symm
        (Fin.castAdd k retainedIndex)
    let retainedLabel :=
      (definition538PhysicalMarginalNormalizedRetainedLabelEquiv retained).symm
        retainedIndex
    have labels_eq : fullLabel = retainedLabel.1 := by
      apply Subtype.ext
      change retainedIndex.1 + 1 = retainedIndex.1 + 1
      rfl
    have retained_not_discarded : fullLabel ∉
        definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained := by
      rw [labels_eq]
      exact retainedLabel.2
    rw [definition538PhysicalMarginalNormalizedFullBlockConfigurationMeasurableEquiv_apply,
      Boltzmann.Statistical.appendConfiguration_castAdd,
      definition51MergeConfiguration_apply_not_mem _ _ _ _
        retained_not_discarded,
      definition538PhysicalMarginalNormalizedRetainedConfigurationMeasurableEquiv_apply]
    apply congrArg retainedConfiguration
    apply Subtype.ext
    exact labels_eq
  · let fullLabel :=
      (definition538PhysicalMarginalNormalizedFullBlockLabelEquiv retained).symm
        (Fin.natAdd m discardedIndex)
    let discardedLabel :=
      (definition538PhysicalMarginalNormalizedDiscardedLabelEquiv retained).symm
        discardedIndex
    have labels_eq : fullLabel = discardedLabel.1 := by
      apply Subtype.ext
      change m + discardedIndex.1 + 1 = m + 1 + discardedIndex.1
      omega
    have discarded_mem : fullLabel ∈
        definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained := by
      rw [labels_eq]
      exact discardedLabel.2
    rw [definition538PhysicalMarginalNormalizedFullBlockConfigurationMeasurableEquiv_apply,
      Boltzmann.Statistical.appendConfiguration_natAdd,
      definition51MergeConfiguration_apply_mem _ _ _ _ discarded_mem,
      definition538PhysicalMarginalNormalizedDiscardedConfigurationMeasurableEquiv_apply]
    apply congrArg discardedConfiguration
    apply Subtype.ext
    exact labels_eq

end

end Boltzmann.HardSphere
