module

public import Boltzmann.Molecule.Definition93OriginalCrossBottomBoundaryWeightedTest
public import Boltzmann.Molecule.Definition93OriginalCrossBottomNativeBoundaryProfile
public import Boltzmann.Molecule.Definition93IncomingOMixedNormalization
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# The original cross-bottom weighted native boundary density


Locked arXiv:2408.07818v3, Definition 7.3, printed pages 64--65, and
Proposition 9.3(2), Case 2, printed page 81, (9.39)--(9.40).
Measurable indicator tests identify the weighted ALL-fixed marginal of
the SAME original scheduled regular joint source. The actual chart reads
F.top0/G.bottom1 directly. Both unnormalized surface-radius factors are
recovered from the proved normalized source law and the original exact
reciprocal normalization; neither the weight nor its integral is assumed
finite. The density retains the real clocks, native incidence height
sphere, strict radial cutoff and complete original raw-state test.

Native profile measurability and base sigma-finiteness are derived.
The RN conclusion is only almost everywhere under native ALL-fixed
volume, not an every-prescribed-physical-fiber or unrestricted Delta law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossBottomBoundaryDensity

open Classical MeasureTheory OriginalCrossBottomNativeBoundaryProfile
open scoped ENNReal

noncomputable section

/-- The original weighted regular source has the derived native
ALL-fixed marginal density and its native-volume RN derivative AE. -/
theorem measurable_map_withDensity_and_rnDeriv_eq_native_density
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let density := nativeBoundaryDensity data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond fixed_shape noEmpty schedule
      epsilon omega0 Q
    let marginal :=
      ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity Q).map
        (fun state => definition73RestrictFixedPhase d data.incidence state.1)
    let boundaryVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
    Measurable density ∧ marginal = boundaryVolume.withDensity density ∧
      marginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume] density := by
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let orderedFor := fun P : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ =>
    orderedBoundaryDensity data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule epsilon omega0 P
  let ordered := orderedFor Q
  let density := nativeBoundaryDensity data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond fixed_shape noEmpty schedule
    epsilon omega0 Q
  have measurableProfiles := measurable_boundary_densities data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond secondBond fixed_shape noEmpty
    schedule epsilon omega0 hQ
  have hDensity : Measurable density := measurableProfiles.2
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have preserving : MeasurePreserving chart
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
      ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) :=
    IncomingOMixedFixedPairVolume.measurePreserving_fixedPairChart
      data wellFormed F G presentations fixed_shape d
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  have hReader : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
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
  have marginalLaw : (source.withDensity Q).map reader =
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)).withDensity density := by
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply hReader hs, withDensity_apply _ (hs.preimage hReader),
      withDensity_apply _ hs]
    let weight := s.indicator (fun _ => (1 : ℝ≥0∞))
    have hWeight : Measurable weight := measurable_const.indicator hs
    have hTest : Measurable (fun pair : Definition73FixedPhaseConfiguration d data.incidence ×
        Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        weight pair.1 * Q pair.2) :=
      (hWeight.comp measurable_fst).mul (hQ.comp measurable_snd)
    have test := OriginalCrossBottomBoundaryWeightedTest.normalized_lintegral_joint_fixed_boundary_test
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hCF hCG hd he omega0 hTest
    dsimp only at test
    rw [normalization] at test
    have unnormalized := congrArg (fun value : ℝ≥0∞ => c * value) test
    rw [ENNReal.mul_inv_cancel_left cNonzero cFinite, ← mul_assoc,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top cFinite cFinite)] at unnormalized
    change (∫⁻ state, weight (reader state) * Q state ∂source) =
      (∫⁻ pair : PhasePoint d × PhasePoint d,
        orderedFor (fun state => weight (chart.symm pair) * Q state) pair
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))))
      at unnormalized
    have reduction (pair : PhasePoint d × PhasePoint d) :
        orderedFor (fun state => weight (chart.symm pair) * Q state) pair =
          weight (chart.symm pair) * ordered pair := by
      by_cases belongs : chart.symm pair ∈ s
      · simpa only [weight, Set.indicator_of_mem belongs, one_mul] using
          (show orderedFor Q pair = ordered pair from rfl)
      · simp only [weight, Set.indicator_of_notMem belongs, zero_mul]
        simp only [orderedFor, orderedBoundaryDensity, lintegral_zero, mul_zero,
          ite_self]
    calc
      (∫⁻ state in reader ⁻¹' s, Q state ∂source) =
          ∫⁻ state, weight (reader state) * Q state ∂source := by
        rw [← lintegral_indicator (hs.preimage hReader)]
        apply lintegral_congr
        intro state
        by_cases belongs : reader state ∈ s <;> simp [weight, belongs]
      _ = ∫⁻ pair : PhasePoint d × PhasePoint d,
          orderedFor (fun state => weight (chart.symm pair) * Q state) pair
          ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) :=
        unnormalized
      _ = ∫⁻ pair : PhasePoint d × PhasePoint d, weight (chart.symm pair) * ordered pair
          ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) :=
        lintegral_congr reduction
      _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
          weight (chart.symm (chart fixed)) * ordered (chart fixed) :=
        MeasurePreserving.lintegral_map_equiv
          (fun pair : PhasePoint d × PhasePoint d => weight (chart.symm pair) * ordered pair)
          chart preserving
      _ = ∫⁻ fixed in s, density fixed := by
        rw [← lintegral_indicator hs]
        apply lintegral_congr
        intro fixed
        rw [chart.symm_apply_apply]
        by_cases belongs : fixed ∈ s
        · simpa only [weight, Set.indicator_of_mem belongs, one_mul] using
            (show ordered (chart fixed) = density fixed from rfl)
        · simp only [weight, Set.indicator_of_notMem belongs, zero_mul]
  change Measurable density ∧ (source.withDensity Q).map reader = volume.withDensity density ∧
    ((source.withDensity Q).map reader).rnDeriv volume =ᵐ[volume] density
  refine ⟨hDensity, marginalLaw, ?_⟩
  rw [marginalLaw]
  exact Measure.rnDeriv_withDensity volume hDensity

end

end Boltzmann.Molecule.OriginalCrossBottomBoundaryDensity
