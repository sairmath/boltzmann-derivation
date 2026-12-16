module

public import Boltzmann.HardSphere.TruncatedCorrelation

/-!
# Definition 4.8 positive/signed compatibility provenance

The positive and signed modified-flow operators in Definition 4.8 use the
same exact preimage fibers.  Pointwise finiteness of the nonnegative initial
density and summability of every signed fiber therefore propagate together:
signed summability makes the corresponding `ENNReal` fiber sum finite, and
`ENNReal.tsum_toReal_eq` identifies the two transported values exactly.

Induction over the ordered truncated layers and over the extended-flow
iterates constructs the full grand-canonical positive/signed compatibility
boundary from `Definition48GrandCanonicalDynamics` itself.  No decomposition,
correlation analytic, real-correlation, or Section-5 conclusion is used.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

private theorem modifiedFlow_positiveSigned
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (t : ℝ≥0)
    (positive : Boltzmann.Configuration d N → ℝ≥0∞)
    (signed : Boltzmann.Configuration d N → ℝ)
    (pointwise : ∀ z, positive z ≠ ⊤ ∧ signed z = (positive z).toReal)
    (summable : ModifiedFlowFiberSummable realization t signed) :
    ∀ z,
      modifiedFlowOperatorENNReal realization t positive z ≠ ⊤ ∧
        modifiedFlowOperator realization t signed summable z =
          (modifiedFlowOperatorENNReal realization t positive z).toReal := by
  intro z
  have hfinite : ∀ input : ModifiedFlowPreimage realization t z,
      positive input.1 ≠ ⊤ :=
    fun input => (pointwise input.1).1
  let nn : ModifiedFlowPreimage realization t z → ℝ≥0 :=
    fun input => (positive input.1).toNNReal
  have hnnSummable : Summable fun input : ModifiedFlowPreimage realization t z =>
      (nn input : ℝ) := by
    apply (summable z).congr
    intro input
    rw [(pointwise input.1).2]
    rfl
  have hsumFinite :
      (∑' input : ModifiedFlowPreimage realization t z, positive input.1) ≠ ⊤ := by
    have hcoe :
        (∑' input : ModifiedFlowPreimage realization t z, (nn input : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr hnnSummable
    simpa only [nn, ENNReal.coe_toNNReal (hfinite _)] using hcoe
  constructor
  · simpa only [modifiedFlowOperatorENNReal_eq_tsum] using hsumFinite
  · rw [modifiedFlowOperator_eq_tsum, modifiedFlowOperatorENNReal_eq_tsum,
      ENNReal.tsum_toReal_eq hfinite]
    apply tsum_congr
    intro input
    exact (pointwise input.1).2

private theorem definition48ModifiedTransport_positiveSigned
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (preservesIntegral : ModifiedFlowPreservesL1Integral realization)
    (t : ℝ≥0)
    (positive : Boltzmann.Configuration d N → ℝ≥0∞)
    (signed : Definition48IntegrableSectorDensity d N)
    (pointwise : ∀ z, positive z ≠ ⊤ ∧ signed z = (positive z).toReal) :
    ∀ z,
      modifiedFlowOperatorENNReal realization t positive z ≠ ⊤ ∧
        definition48ModifiedTransport realization preservesIntegral t signed z =
          (modifiedFlowOperatorENNReal realization t positive z).toReal := by
  intro z
  simpa only [definition48ModifiedTransport_apply] using
    modifiedFlow_positiveSigned realization t positive signed pointwise
      (preservesIntegral t signed signed.integrable).fiberSummable z

private theorem definition48TruncatedPositiveSignedAux
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N) :
    ∀ (n : ℕ) (hn : n ≤ parameters.L) (z : Boltzmann.Configuration d N),
      definition48ApplyOrderedLayersAux dynamics.truncatedPositiveTransport
          n hn initial.positive z ≠ ⊤ ∧
        definition48ApplyOrderedLayersAux dynamics.truncatedTransport
            n hn initial.signed z =
          (definition48ApplyOrderedLayersAux dynamics.truncatedPositiveTransport
            n hn initial.positive z).toReal := by
  intro n
  induction n with
  | zero =>
      intro _hn z
      exact ⟨initial.pointwise_finite z, rfl⟩
  | succ n ih =>
      intro hn z
      let layer : Definition48PositiveLayerIndex parameters.L :=
        ⟨n + 1, Finset.mem_Icc.mpr
          ⟨Nat.succ_le_succ (Nat.zero_le n), hn⟩⟩
      let previousBound : n ≤ parameters.L := (Nat.le_succ n).trans hn
      let positivePrevious :=
        definition48ApplyOrderedLayersAux dynamics.truncatedPositiveTransport
          n previousBound initial.positive
      let signedPrevious :=
        definition48ApplyOrderedLayersAux dynamics.truncatedTransport
          n previousBound initial.signed
      have hprevious : ∀ input,
          positivePrevious input ≠ ⊤ ∧
            signedPrevious input = (positivePrevious input).toReal := by
        intro input
        exact ih previousBound input
      simpa only [definition48ApplyOrderedLayersAux_succ,
        Definition48SectorDynamics.truncatedPositiveTransport,
        Definition48SectorDynamics.truncatedTransport] using
        definition48ModifiedTransport_positiveSigned
          (dynamics.truncated layer)
          (dynamics.truncated_preserves_integral layer)
          parameters.tau positivePrevious signedPrevious hprevious z

private theorem definition48ExtendedPositiveSignedAux
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N) :
    ∀ (n : ℕ) (z : Boltzmann.Configuration d N),
      definition48IterateOperator dynamics.extendedPositiveTransport
          n initial.positive z ≠ ⊤ ∧
        definition48IterateOperator dynamics.extendedTransport
            n initial.signed z =
          (definition48IterateOperator dynamics.extendedPositiveTransport
            n initial.positive z).toReal := by
  intro n
  induction n with
  | zero =>
      intro z
      exact ⟨initial.pointwise_finite z, rfl⟩
  | succ n ih =>
      intro z
      let positivePrevious :=
        definition48IterateOperator dynamics.extendedPositiveTransport
          n initial.positive
      let signedPrevious :=
        definition48IterateOperator dynamics.extendedTransport
          n initial.signed
      have hprevious : ∀ input,
          positivePrevious input ≠ ⊤ ∧
            signedPrevious input = (positivePrevious input).toReal := by
        intro input
        exact ih input
      simpa only [definition48IterateOperator_succ,
        Definition48SectorDynamics.extendedPositiveTransport,
        Definition48SectorDynamics.extendedTransport] using
        definition48ModifiedTransport_positiveSigned
          dynamics.extended dynamics.extended_preserves_integral
          parameters.tau positivePrevious signedPrevious hprevious z

/-- The positive/signed fiber-sum compatibility in every particle-number
sector is generated by the exact Definition-4.8 dynamics data. -/
theorem definition48GrandCanonicalPositiveSignedCompatibility_of_data
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters) :
    Definition48GrandCanonicalPositiveSignedCompatibility data where
  sectorCompatibility N :=
    { truncated_pointwise := by
        intro ell z
        simpa only [definition48TruncatedPositiveSectorDensity,
          definition48TruncatedSignedSectorDensity,
          definition48ApplyOrderedLayers] using
          definition48TruncatedPositiveSignedAux (data.sector N)
            (data.initial N) ell.1 (Nat.le_of_lt_succ ell.isLt) z
      extended_pointwise := by
        intro n _hn z
        exact definition48ExtendedPositiveSignedAux (data.sector N)
          (data.initial N) n z }

end

end Boltzmann.HardSphere
