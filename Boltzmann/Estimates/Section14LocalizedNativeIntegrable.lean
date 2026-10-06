module

public import Boltzmann.Molecule.Section14RegularizedFiniteCompacts
public import Boltzmann.Estimates.Section14NativeLocalizedInput

/-!
# The actual localized Section 14 native tests are integrable

The existing qCase producer supplies measurability, amplitude one, bounded
positions and velocities and the ORIGINAL strict clock domain. These give
a compact box on the literal regularized carrier. Its retained measure is
finite at every copied original root by the proved Point 4 map identity.
Thus the SAME measurable qCase, including its indicators, has a genuine
signed integral and finite absolute lower integral. No terminal composition
or epsilon gain estimate is assumed. Consumer: (14.28), P6.1/Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line, HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
    HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
local notation "R" => Section14RootSegment.incidence (Root)

/-- The actual localized qCase conditions imply signed integrability and
finite absolute integral at EVERY prescribed original root. In particular
the amplitude-one tests from physical_choice_two_localized_native_witness_cases
supply all the test premises without a new source law or regularity assumption. -/
theorem section14_localized_native_test_integrable {d : ℕ}
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (presentations : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (q : Definition73AllEdgeRealAssociatedVariables d (R) → ℝ) (measurableQ : Measurable q)
    (amplitude : ℝ) (bounded : ∀ state, |q state| ≤ amplitude)
    (centers : (R).Edge → Position d) (radius speed : ℝ)
    (support : ∀ state, q state ≠ 0 →
      (Section14RootSegment.stateRecover (Root) state).2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
      ∀ edge : (R).Edge, ‖(state.1 edge).1 - centers edge‖ ≤ radius ∧ ‖(state.1 edge).2‖ ≤ speed)
    (target : PhasePoint d) :
    let mu := retainedFixedTopKernel (Section14RootSegment.schedule (Root) schedule)
      (Section14RootSegment.incidence_linePathWellFormed (Root) (B).wellFormed.linePathWellFormed
        (B).wellFormed.parentAcyclic) (Section14RootSegment.presentations (Root) presentations)
      epsilon (fun _ => target)
    Integrable q mu ∧ (∫⁻ state, ENNReal.ofReal |q state| ∂mu) < ⊤ := by
  intro mu
  letI : IsFiniteMeasureOnCompacts mu :=
    Section14RootSegment.isFiniteMeasureOnCompacts_regularized (Root) schedule
      (B).wellFormed.linePathWellFormed (B).wellFormed.parentAcyclic
      (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom) presentations hd positive target
  let phases : Set ((R).Edge → PhasePoint d) := Set.pi Set.univ fun edge =>
    (Metric.closedBall (centers edge) radius) ×ˢ (Metric.closedBall (0 : Velocity d) speed)
  let clocks : Set (Definition73RealAtomTimes (R)) := Set.pi Set.univ fun atom =>
    Set.Icc (((((B).data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ))
      ((((B).data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ))
  let K := phases ×ˢ clocks
  have compactPhases : IsCompact phases :=
    isCompact_univ_pi fun edge => (isCompact_closedBall (centers edge) radius).prod
      (isCompact_closedBall (0 : Velocity d) speed)
  have compactClocks : IsCompact clocks := isCompact_univ_pi fun _ => isCompact_Icc
  have compactK : IsCompact K := compactPhases.prod compactClocks
  have supportK : Function.support q ⊆ K := by
    intro state nonzero
    obtain ⟨times, positions⟩ := support state nonzero
    constructor
    · intro edge _member
      exact ⟨by simpa only [Metric.mem_closedBall, dist_eq_norm] using (positions edge).1,
        by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using (positions edge).2⟩
    · intro atom _member
      exact ⟨(times.1 atom).1.le, (times.1 atom).2.le⟩
  have finite : Integrable q mu :=
    (integrableOn_iff_integrable_of_support_subset supportK).mp
      (IntegrableOn.of_bound compactK.measure_lt_top measurableQ.aestronglyMeasurable amplitude
        (Filter.Eventually.of_forall (fun state => by simpa only [Real.norm_eq_abs] using bounded state)))
  refine ⟨finite, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun state => abs_nonneg (q state))).mp
    finite.abs.hasFiniteIntegral

/-- The actual normalized regularized density of a bounded localized input
is finite at every observation phase. The existing localization producer
supplies the native test and all of its edge bounds internally. -/
theorem section14_localized_regularized_density_lt_top {d : ℕ}
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (presentations : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (layer : ℕ) (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer)
    {speed : ℝ} (nonnegativeSpeed : 0 ≤ speed) (spatialRadius : ℝ)
    (centers : (B).data.incidence.BottomEnd → Position d)
    (q : Definition73AllEdgeRealAssociatedVariables d (B).data.incidence → ℝ≥0∞)
    (measurableQ : Measurable q) (bounded : ∀ state, q state ≤ 1)
    (support : ∀ state, q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
      (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
      ∀ edge : (B).data.incidence.BottomEnd, ‖(state.1 edge.1).1 - centers edge‖ ≤ spatialRadius)
    (query : ℝ) (phase : PhasePoint d) :
    M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule presentations
      epsilon query q phase < ⊤ := by
  obtain ⟨native, measurableNative, dominated, nativeSupport, density⟩ :=
    M.section14_localized_native_input uniqueRoot connected hasAtom schedule presentations
      positive tau layer singleLayer nonnegativeSpeed spatialRadius centers q measurableQ support
  have bound (state) : native state ≤ 1 := (dominated state).trans (bounded _)
  have finite (state) : native state ≠ ⊤ := (lt_of_le_of_lt (bound state) ENNReal.one_lt_top).ne
  let realTest := fun state => (native state).toReal
  have realBound (state) : |realTest state| ≤ 1 := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal (finite state) ENNReal.one_ne_top).mpr (bound state)
  have realSupport (state) (nonzero : realTest state ≠ 0) :=
    nativeSupport state (fun zero => nonzero (by simp only [realTest, zero, ENNReal.toReal_zero]))
  have integrable := M.section14_localized_native_test_integrable uniqueRoot connected hasAtom
    schedule presentations hd positive tau realTest measurableNative.ennreal_toReal
    1 realBound _ _ speed realSupport (Kinetic.freeTransport (-query) phase)
  have same (state) : ENNReal.ofReal |realTest state| = native state := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal (finite state)
  have finiteNative := integrable.2
  simp_rw [same] at finiteNative
  rw [← density query phase]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top finiteNative

end
end Boltzmann.Molecule.LabeledMolecule
