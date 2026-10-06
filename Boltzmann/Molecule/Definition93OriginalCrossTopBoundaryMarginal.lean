module

public import Boltzmann.Molecule.Definition93OriginalCrossTopBoundarySource
public import Boltzmann.Molecule.Definition93OriginalCrossTopActualDensityGain
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# The original cross-top weighted native boundary marginal


Locked arXiv:2408.07818v3, Definition 7.3 and Proposition 9.3(2),
printed64--65 and79--81. A genuine auxiliary presentation is chosen once
before every analytic parameter. Indicator tests in the proved original
weighted source identity identify its actual ALL-fixed marginal. The
exchanged velocity reversal preserves native pair volume, and the original
F.top0/G.bottom1 chart preserves native ALL-fixed volume. Both radius
factors remain in the unnormalized density.

The source identity needs only measurability of the SAME nonnegative Q;
infinite weights and integrals are allowed. The subsequent power bound
uses the SAME original support and the two actual reflected windows. No
source equality, finite mass, transformed support, positive reflected
domain, or every-prescribed physical conditional-fiber law is assumed.
The RN identification is native-volume almost everywhere; the explicit
density estimate itself holds at every native boundary tuple.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossTopBoundaryMarginal

open Classical MeasureTheory OriginalCrossTopActualDensityGain
open HardSphere.ActualOutputNormal HardSphere.NativeSphereExactHeightLaw
open OpposedCCCrossBottomResidual SlotZeroOutputJoint OpposedCCJointPairSource
open TwoContactJointReversal FixedTopSlotSurface
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal

noncomputable section

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- The SAME original cross-top source has the explicit reflected native
density, RN identification, and support-derived normalized domination. -/
theorem exists_swapped_presentation_and_native_marginal
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 1 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C) :
    ∃ swapped : data.incidence.Definition73AtomBranchPresentationFamily,
      (∀ atom : data.incidence.Atom, atom ≠ G → swapped atom = presentations atom) ∧
      SimultaneouslySwapped (presentations G) (swapped G) ∧
      (swapped F).bottomEdgeAtSlot 1 = bond ∧
      ∃ swappedSecondBond : (swapped G).topEdgeAtSlot 0 = bond,
        ∀ (d : ℕ) (_hd : 2 ≤ d)
          (schedule : data.incidence.Definition73AtomLinearization)
          (epsilon : ℝ) (_he : 0 < epsilon) (omega0 : HardSphere.CollisionNormal d)
          (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
          (_hQ : Measurable Q),
          let density := nativeBoundaryDensity data wellFormed F G different exhaustive
            presentations swapped bond bondForm uniqueBond swappedSecondBond fixed_shape
            noEmpty schedule epsilon omega0 Q
          let marginal :=
            ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity Q).map
              (fun state => definition73RestrictFixedPhase d data.incidence state.1)
          let nativeVolume :=
            (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
          let factor := ENNReal.ofReal
            (definition73AssociatedEpsilonFactor d data.incidence epsilon)
          Measurable density ∧ marginal = nativeVolume.withDensity density ∧
            marginal.rnDeriv nativeVolume =ᵐ[nativeVolume] density ∧
            ∀ (_hsmall : epsilon ≤ 1 / 64) (upsilon : ℝ)
              (_hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
              (tau : PositiveLayerWidth) (R : ℝ) (B : ℝ≥0∞)
              (_bound : ∀ state, Q state ≤ B)
              (_support : ∀ originalState, Q originalState ≠ 0 →
                (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
                originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
                epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
                (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
                  edge ≠ edge' →
                  (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
                  (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
                  epsilon ^ upsilon ≤ ‖(originalState.1 edge).2 - (originalState.1 edge').2‖)),
              let V := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
                (Metric.closedBall 0 (2 * R))
              let S := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
              let K := ENNReal.ofReal (epsilon ^ upsilon) * B * V * S *
                ENNReal.ofReal (2 * R) ^ 2 * ENNReal.ofReal (tau.1 : ℝ) ^ 2
              (∀ fixed, factor * density fixed ≤ K) ∧
                (∀ᵐ fixed ∂nativeVolume, factor * marginal.rnDeriv nativeVolume fixed ≤ K) ∧
                factor • marginal ≤ K • nativeVolume := by
  obtain ⟨swapped, sameAway, exchanged, swappedFirstBond, swappedSecondBond, sourceLaw⟩ :=
    OriginalCrossTopBoundarySource.exists_swapped_presentation_and_normalized_lintegral_joint_fixed_boundary_test
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty hCF hCG
  refine ⟨swapped, sameAway, exchanged, swappedFirstBond, swappedSecondBond, ?_⟩
  intro d hd schedule epsilon he omega0 Q hQ
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let orderedFor := fun P : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ =>
    orderedBoundaryDensity data wellFormed F G different exhaustive swapped bond
      bondForm uniqueBond swappedSecondBond noEmpty schedule epsilon omega0 P
  let ordered := orderedFor Q
  let density := nativeBoundaryDensity data wellFormed F G different exhaustive
    presentations swapped bond bondForm uniqueBond swappedSecondBond fixed_shape
    noEmpty schedule epsilon omega0 Q
  have profiles := measurable_boundary_densities data wellFormed F G different exhaustive
    presentations swapped bond bondForm uniqueBond swappedSecondBond fixed_shape noEmpty
    schedule epsilon omega0 hQ
  have hDensity : Measurable density := profiles.2
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have chartMP : MeasurePreserving chart
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
      ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) :=
    IncomingOMixedFixedPairVolume.measurePreserving_fixedPairChart
      data wellFormed F G presentations fixed_shape d
  let reverse : (PhasePoint d × PhasePoint d) ≃ᵐ (PhasePoint d × PhasePoint d) :=
    MeasurableEquiv.ofInvolutive
      (fun pair => ((pair.2.1, -pair.2.2), (pair.1.1, -pair.1.2)))
      (by intro pair; simp only [neg_neg, Prod.mk.eta]) (by fun_prop)
  have reverseApply (pair : PhasePoint d × PhasePoint d) :
      reverse pair = ((pair.2.1, -pair.2.2), (pair.1.1, -pair.1.2)) := rfl
  have reverseMP : MeasurePreserving reverse
      ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))
      ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) :=
    Measure.measurePreserving_swap.comp measurePreserving_definition73PhasePairTimeReversal
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  have hReader : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  let nativeVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
  let marginal := (source.withDensity Q).map reader
  let factor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon)
  let c := ENNReal.ofReal (epsilon ^ (d - 1))
  have radiusPositive : 0 < epsilon ^ (d - 1) := pow_pos he _
  have cNonzero : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr radiusPositive)
  have cFinite : c ≠ ∞ := ENNReal.ofReal_ne_top
  have normalization : ENNReal.ofReal
      (definition73AssociatedEpsilonFactor d data.incidence epsilon) = c⁻¹ := by
    rw [IncomingOMixedNormalization.associatedEpsilonFactor_eq_inv_pow
      d data wellFormed F G different exhaustive presentations bond bondForm
      uniqueBond fixed_shape noEmpty epsilon]
    exact ENNReal.ofReal_inv_of_pos radiusPositive
  have marginalLaw : marginal = nativeVolume.withDensity density := by
    apply Measure.ext
    intro s hs
    change (source.withDensity Q).map reader s = nativeVolume.withDensity density s
    rw [Measure.map_apply hReader hs, withDensity_apply _ (hs.preimage hReader),
      withDensity_apply _ hs]
    let weight := s.indicator (fun _ => (1 : ℝ≥0∞))
    have hWeight : Measurable weight := measurable_const.indicator hs
    have hTest : Measurable (fun pair : Definition73FixedPhaseConfiguration d data.incidence ×
        Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        weight pair.1 * Q pair.2) :=
      (hWeight.comp measurable_fst).mul (hQ.comp measurable_snd)
    have test := sourceLaw d hd schedule epsilon he omega0
      (fun pair => weight pair.1 * Q pair.2) hTest
    dsimp only at test
    rw [normalization] at test
    have unnormalized := congrArg (fun value : ℝ≥0∞ => c * value) test
    rw [ENNReal.mul_inv_cancel_left cNonzero cFinite, ← mul_assoc,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top cFinite cFinite)] at unnormalized
    let rawFor := fun (P : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
        (pair : PhasePoint d × PhasePoint d) =>
      let z1 := pair.1
      let z7 := pair.2
      c * c * ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ alpha : ℝ,
        let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
        if epsilon < ‖zeta‖ then
          (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
            (ENNReal.ofReal (max alpha 0) *
              (ENNReal.ofReal (‖zeta‖⁻¹) *
                ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
                  ∫⁻ theta : Metric.sphere
                      (0 : (Submodule.span ℝ
                        {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
                    let eta := heightChart (outputNormal omega0 0 zeta)
                      (epsilon / ‖zeta‖) theta
                    let sigma := (timeF - timeG)⁻¹ •
                      (epsilon • (eta : Velocity d) - zeta)
                    let jointG := forwardJoint epsilon z7 timeG eta
                      (z7.2 + alpha • (eta : Velocity d) + sigma)
                    let shared := jointG.2.2.1
                    (ENNReal.ofReal (‖shared.2 - z1.2‖ ^ (-((d : ℝ) - 2))) *
                      ∫⁻ w : (Submodule.span ℝ
                          {(outputNormal omega0 z1.2 shared.2 : Velocity d)})ᗮ,
                        let jointF := outputJoint epsilon z1 timeF
                          (outputNormal omega0 z1.2 shared.2)
                          (shared.2 + (w : Velocity d)) shared.2
                        P (terminalPairDecoder data wellFormed F G different exhaustive
                          swapped bond bondForm uniqueBond swappedSecondBond noEmpty schedule
                          (reverseSwapJoint jointG, orientJoint 0 (reverseSwapJoint jointF))))
                    ∂((volume : Measure (Submodule.span ℝ
                      {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere)))
        else 0
    have orderedAsRaw (P : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
        (pair : PhasePoint d × PhasePoint d) :
        orderedFor P pair = rawFor P (reverse pair) := rfl
    have reverseTwice (pair : PhasePoint d × PhasePoint d) : reverse (reverse pair) = pair := by
      simp only [reverseApply, neg_neg, Prod.mk.eta]
    have transported : (∫⁻ state, weight (reader state) * Q state ∂source) =
        ∫⁻ pair : PhasePoint d × PhasePoint d,
          orderedFor (fun state => weight (chart.symm (reverse pair)) * Q state) (reverse pair)
          ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
      simp only [orderedAsRaw, reverseTwice]
      exact unnormalized
    have reduction (pair : PhasePoint d × PhasePoint d) :
        orderedFor (fun state => weight (chart.symm pair) * Q state) pair =
          weight (chart.symm pair) * ordered pair := by
      by_cases belongs : chart.symm pair ∈ s
      · simpa only [weight, Set.indicator_of_mem belongs, one_mul] using
          (show orderedFor Q pair = ordered pair from rfl)
      · simp only [weight, Set.indicator_of_notMem belongs, zero_mul]
        simp only [orderedFor, orderedBoundaryDensity, lintegral_zero, mul_zero, ite_self]
    calc
      (∫⁻ state in reader ⁻¹' s, Q state ∂source) =
          ∫⁻ state, weight (reader state) * Q state ∂source := by
        rw [← lintegral_indicator (hs.preimage hReader)]
        apply lintegral_congr
        intro state
        by_cases belongs : reader state ∈ s <;> simp [weight, belongs]
      _ = ∫⁻ pair : PhasePoint d × PhasePoint d,
          orderedFor (fun state => weight (chart.symm (reverse pair)) * Q state) (reverse pair)
          ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := transported
      _ = ∫⁻ pair : PhasePoint d × PhasePoint d,
          weight (chart.symm (reverse pair)) * ordered (reverse pair)
          ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) :=
        lintegral_congr (fun pair => reduction (reverse pair))
      _ = ∫⁻ pair : PhasePoint d × PhasePoint d, weight (chart.symm pair) * ordered pair
          ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) :=
        reverseMP.lintegral_comp_emb reverse.measurableEmbedding
          (fun pair : PhasePoint d × PhasePoint d => weight (chart.symm pair) * ordered pair)
      _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
          weight (chart.symm (chart fixed)) * ordered (chart fixed) :=
        MeasurePreserving.lintegral_map_equiv
          (fun pair : PhasePoint d × PhasePoint d => weight (chart.symm pair) * ordered pair)
          chart chartMP
      _ = ∫⁻ fixed in s, density fixed := by
        rw [← lintegral_indicator hs]
        apply lintegral_congr
        intro fixed
        rw [chart.symm_apply_apply]
        by_cases belongs : fixed ∈ s
        · simpa only [weight, Set.indicator_of_mem belongs, one_mul] using
            (show ordered (chart fixed) = density fixed from rfl)
        · simp only [weight, Set.indicator_of_notMem belongs, zero_mul]
  have rnLaw : marginal.rnDeriv nativeVolume =ᵐ[nativeVolume] density := by
    rw [marginalLaw]
    exact Measure.rnDeriv_withDensity nativeVolume hDensity
  refine ⟨hDensity, marginalLaw, rnLaw, ?_⟩
  intro hsmall upsilon hupsilon tau R B bound support
  let V := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
    (Metric.closedBall 0 (2 * R))
  let S := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
  let K := ENNReal.ofReal (epsilon ^ upsilon) * B * V * S *
    ENNReal.ofReal (2 * R) ^ 2 * ENNReal.ofReal (tau.1 : ℝ) ^ 2
  have densityBound (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
      factor * density fixed ≤ K :=
    normalized_nativeBoundaryDensity_le_power data wellFormed F G different exhaustive
      presentations swapped bond bondForm uniqueBond swappedSecondBond fixed_shape noEmpty
      schedule firstBond secondBond (sameAway F different) exchanged hd he hsmall
      upsilon hupsilon tau R B Q bound support omega0 fixed
  refine ⟨densityBound, ?_, ?_⟩
  · filter_upwards [rnLaw] with fixed equal
    rw [equal]
    exact densityBound fixed
  · change factor • marginal ≤ K • nativeVolume
    rw [marginalLaw, ← withDensity_smul factor hDensity, ← withDensity_const]
    apply withDensity_mono
    exact Filter.Eventually.of_forall densityBound

end

end Boltzmann.Molecule.OriginalCrossTopBoundaryMarginal
