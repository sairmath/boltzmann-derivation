module

public import Boltzmann.Molecule.Definition93IncomingOMixedNativeFixedDisintegration
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Original incoming mixed-O boundary density



Locked arXiv:2408.07818v3, Definition 7.3, equations (7.4)--(7.6),
printed pages 64--65, and Proposition 9.3(1), printed pages 78--79.

The original fixed labels remain F.top0 and G.bottom1. The proved actual
joint-test law supplies a native free top phase and the existing complete
backward raw-state kernel. The density below integrates the SAME original
nonnegative test over precisely that source at each charted boundary.
Its joint measurability follows from the actual s-finite backward kernel
and the measurable original top-coordinate assembly, not from a supplied
profile-measurability or source-law premise.

Measurable indicator tests identify the original weighted ALL-fixed
marginal with native fixed volume carrying this density. The corresponding
Radon--Nikodym identity is only almost everywhere under that native base.
The weight may be infinite and neither finite target mass, target sigma-
finiteness nor L1 is assumed. No fixed flag is retagged, no original signed
clock or raw-state argument is changed, and no epsilon factor is inserted.
This is not an every-physical-fiber or unrestricted Delta assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedBoundaryDensity

open Classical MeasureTheory ProbabilityTheory
open IncomingOMixedTopChart IncomingOMixedFixedPairVolume
open IncomingOMixedNativeFixedDisintegration RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The original weighted ALL-fixed marginal has the measurable native
free-phase/backward density, with the corresponding native-volume RN
identity AE. No finite weight or target-mass hypothesis is required. -/
theorem measurable_map_withDensity_and_rnDeriv_eq_backward_density
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind G = .O) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let topChart := originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
    let density := fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
      ∫⁻ free : PhasePoint d, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule wellFormed.linePathWellFormed
          presentations epsilon
          (topChart.symm ((fixedChart fixed).1, (free, (fixedChart fixed).2)))
        ∂(volume : Measure (PhasePoint d))
    let marginal :=
      ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity Q).map
        (fun state => definition73RestrictFixedPhase d data.incidence state.1)
    let boundaryVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
    Measurable density ∧ marginal = boundaryVolume.withDensity density ∧
      marginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume] density := by
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
  let backward := backwardRegularStateKernel (d := d) schedule
    wellFormed.linePathWellFormed presentations epsilon
  letI : IsSFiniteKernel backward := isSFiniteKernel_backwardRegularStateKernel
    schedule wellFormed.linePathWellFormed presentations epsilon
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let topInput := fun pair : Definition73FixedPhaseConfiguration d data.incidence × PhasePoint d =>
    topChart.symm ((fixedChart pair.1).1, (pair.2, (fixedChart pair.1).2))
  have hCoordinates : Measurable (fun pair :
      Definition73FixedPhaseConfiguration d data.incidence × PhasePoint d =>
      ((fixedChart pair.1).1, (pair.2, (fixedChart pair.1).2))) :=
    (fixedChart.measurable.comp measurable_fst).fst.prodMk
      (measurable_snd.prodMk (fixedChart.measurable.comp measurable_fst).snd)
  have hTopInput := topChart.symm.measurable.comp hCoordinates
  change Measurable topInput at hTopInput
  have hRaw : Measurable (fun top : Definition73LinePhaseConfiguration d data.incidence =>
      ∫⁻ state, Q state ∂backward top) := hQ.lintegral_kernel
  let inner := fun pair : Definition73FixedPhaseConfiguration d data.incidence × PhasePoint d =>
    ∫⁻ state, Q state ∂backward (topInput pair)
  have hInner := hRaw.comp hTopInput
  change Measurable inner at hInner
  let density := fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
    ∫⁻ free : PhasePoint d, inner (fixed, free) ∂(volume : Measure (PhasePoint d))
  have hDensity : Measurable density :=
    hInner.lintegral_prod_right' (ν := (volume : Measure (PhasePoint d)))
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  have hReader : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  change Measurable density ∧ (source.withDensity Q).map reader = volume.withDensity density ∧
    ((source.withDensity Q).map reader).rnDeriv volume =ᵐ[volume] density
  have marginalLaw : (source.withDensity Q).map reader = volume.withDensity density := by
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
    have test := lintegral_joint_allFixed_test_eq_native_fixed_backward
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      secondBond fixed_shape noEmpty schedule hO hd he hTest
    change (∫⁻ state, weight (reader state) * Q state ∂source) =
      ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫⁻ free : PhasePoint d, ∫⁻ state, weight fixed * Q state
          ∂backward (topInput (fixed, free)) ∂(volume : Measure (PhasePoint d)) ∂volume at test
    calc
      (∫⁻ state in reader ⁻¹' s, Q state ∂source) =
          ∫⁻ state, weight (reader state) * Q state ∂source := by
        rw [← lintegral_indicator (hs.preimage hReader)]
        apply lintegral_congr
        intro state
        by_cases belongs : reader state ∈ s <;> simp [weight, belongs]
      _ = _ := test
      _ = ∫⁻ fixed in s, density fixed ∂volume := by
        rw [← lintegral_indicator hs]
        apply lintegral_congr
        intro fixed
        by_cases belongs : fixed ∈ s
        · simp only [weight, Set.indicator_of_mem belongs, one_mul]
          rfl
        · simp only [weight, Set.indicator_of_notMem belongs, zero_mul, lintegral_zero]
  exact ⟨hDensity, marginalLaw, by
    rw [marginalLaw]
    exact Measure.rnDeriv_withDensity volume hDensity⟩

end

end Boltzmann.Molecule.IncomingOMixedBoundaryDensity
