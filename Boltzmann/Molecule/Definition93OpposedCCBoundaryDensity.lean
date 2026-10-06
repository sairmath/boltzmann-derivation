module

public import Boltzmann.Molecule.Definition93OpposedCCBoundaryWeightedTest
public import Boltzmann.Molecule.Definition93OpposedCCNativeBoundaryProfile
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# The original opposed C/C weighted native boundary density



Locked arXiv:2408.07818v3, Definition 7.3, printed pages 64--65, and
Proposition 9.3(2), Case 1, printed pages 79--80, (9.30)--(9.34).
The actual original scheduled source and literal fixed flags F.top0/G.bottom0
are unchanged. Its weighted ALL-fixed marginal is identified by measurable
indicator tests in the proved full fixed-boundary/raw-state joint law.

The density is precisely the existing double native perpendicular profile,
including both unnormalized radius factors, both signed clocks, the inverse
time-gap Jacobian and both real velocity powers. The existing fixed-pair
chart with arguments G,F followed by product swap preserves native volume
with scalar one. Profile measurability and native base sigma-finiteness are
derived; no finite weight, finite target mass, target sigma-finiteness, L1,
alignment or source-law premise is assumed. Indicator reduction is valid
also for infinite weights. RN equality is only AE under native ALL-fixed
volume, not an every-prescribed-physical-fiber or unrestricted Delta claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCBoundaryDensity

open Classical MeasureTheory OpposedCCNativeBoundaryProfile
open scoped ENNReal

noncomputable section

/-- The SAME arbitrary nonnegative original weight has the measurable
actual native boundary density, with an exact weighted marginal law and
its native-volume RN derivative almost everywhere. -/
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
        edge = (presentations G).bottomEdgeAtSlot 0)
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
  let reversedShape := fun edge => (fixed_shape edge).trans or_comm
  let chart := (OrientedOriginalFixedPairVolume.fixedPairChart
    data wellFormed G F presentations 0 reversedShape d).trans
      (MeasurableEquiv.prodComm :
        (PhasePoint d × PhasePoint d) ≃ᵐ (PhasePoint d × PhasePoint d))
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
  have hOrdered : Measurable ordered := measurableProfiles.1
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
    Measure.measurePreserving_swap.comp
      (OrientedOriginalFixedPairVolume.measurePreserving_fixedPairChart
        data wellFormed G F presentations 0 reversedShape d)
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  have hReader : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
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
    have test := OpposedCCBoundaryWeightedTest.lintegral_joint_fixed_boundary_test
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hCF hCG hd he omega0 hTest
    change (∫⁻ state, weight (reader state) * Q state ∂source) =
      ∫⁻ anchor : PhasePoint d, ∫⁻ boundary : PhasePoint d,
        orderedFor (fun state => weight (chart.symm (anchor, boundary)) * Q state)
          (anchor, boundary) at test
    have reduction (pair : PhasePoint d × PhasePoint d) :
        orderedFor (fun state => weight (chart.symm pair) * Q state) pair =
          weight (chart.symm pair) * ordered pair := by
      by_cases belongs : chart.symm pair ∈ s
      · simpa only [weight, Set.indicator_of_mem belongs, one_mul] using
          (show orderedFor Q pair = ordered pair from rfl)
      · simp only [weight, Set.indicator_of_notMem belongs, zero_mul]
        simp only [orderedFor, orderedBoundaryDensity, lintegral_zero, mul_zero]
    have hPair : Measurable (fun pair : PhasePoint d × PhasePoint d =>
        weight (chart.symm pair) * ordered pair) :=
      (hWeight.comp chart.symm.measurable).mul hOrdered
    calc
      (∫⁻ state in reader ⁻¹' s, Q state ∂source) =
          ∫⁻ state, weight (reader state) * Q state ∂source := by
        rw [← lintegral_indicator (hs.preimage hReader)]
        apply lintegral_congr
        intro state
        by_cases belongs : reader state ∈ s <;> simp [weight, belongs]
      _ = ∫⁻ anchor : PhasePoint d, ∫⁻ boundary : PhasePoint d,
          orderedFor (fun state => weight (chart.symm (anchor, boundary)) * Q state)
            (anchor, boundary) := test
      _ = ∫⁻ anchor : PhasePoint d, ∫⁻ boundary : PhasePoint d,
          weight (chart.symm (anchor, boundary)) * ordered (anchor, boundary) := by
        apply lintegral_congr
        intro anchor
        apply lintegral_congr
        intro boundary
        exact reduction (anchor, boundary)
      _ = ∫⁻ pair : PhasePoint d × PhasePoint d, weight (chart.symm pair) * ordered pair
          ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) :=
        (lintegral_prod _ hPair.aemeasurable).symm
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

end Boltzmann.Molecule.OpposedCCBoundaryDensity
