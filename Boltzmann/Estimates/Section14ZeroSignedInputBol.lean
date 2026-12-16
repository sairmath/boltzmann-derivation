module

public import Boltzmann.Estimates.Section14ZeroInputBol
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Proposition 14.4: the literal signed integral (14.18) and estimate (14.19)

The zero-radius surface keeps omega and uses the original D_t and every
bottom factor. The absolute bound proves integrability at every root and
the signed Bol estimate with a constant independent of L and epsilon.
The original tree sum and prescribed-solution identification remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
open scoped ENNReal BigOperators Topology
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M.data.incidence
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "angularVolume" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

private theorem surface_flux_finite (epsilon : ℝ) (count : ℕ)
    (bound : count ≤ M.data.incidence.atomCount)
    (base : Definition73LinePhaseConfiguration d M.data.incidence) (parameters : Fin count → Parameters) :
    (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon count bound base parameters).2 ≠ ⊤ := by
  induction count generalizing base with
  | zero => exact ENNReal.one_ne_top
  | succ count ih =>
      dsimp only [section14OriginalTreeSurfaceRealization]
      apply ENNReal.mul_ne_top
      · exact ENNReal.ofReal_ne_top
      · exact ih _ _ _

/-- The literal zero-radius tree integral in (14.18), with its original
whole D_t, every original bottom input, and the unnormalized sphere flux. -/
def section14ZeroTreeInputIntegral (tau : PositiveLayerWidth) (time : ℝ)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ) (root : PhasePoint d) : ℝ :=
  ∫ parameters : Fin M.data.incidence.atomCount → Parameters,
    let realized := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations 0 M.data.incidence.atomCount le_rfl (fun _ => root) parameters
    let clocks := section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)
    (realized.2).toReal * (if clocks ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
      ∀ atom, clocks atom < time then ∏ edge, h edge (realized.1.2.1 edge) else 0)
    ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume)

/-- The signed original zero-radius tree integral is absolutely integrable
at EVERY root and satisfies (14.19), uniformly in its D_t truncation.
The constant depends only on d,T,beta; no logarithm, diameter, convergence
assumption or desired output estimate appears in the hypotheses. -/
theorem section14_zero_signed_inputProduct_bol_bound
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = 1)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ)
    (measurable : ∀ edge, Measurable (h edge))
    (spatial : ∀ edge velocity, Continuous (fun position : Position d => h edge (position, velocity)))
    (finite : ∀ edge, bolNormReal (Boltzmann.layerBeta L beta previous) (h edge) ≠ ⊤) :
    let integrand := fun (phase : PhasePoint d) (parameters : Fin M.data.incidence.atomCount → Parameters) =>
      let realized := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations 0 M.data.incidence.atomCount le_rfl (fun _ => freeTransport (-(tau.1 : ℝ)) phase) parameters
      let clocks := section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)
      (realized.2).toReal * (if clocks ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
        ∀ atom, clocks atom < time then ∏ edge, h edge (realized.1.2.1 edge) else 0)
    (∀ phase, Integrable (integrand phase) (Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume))) ∧
      bolNormReal (section14IntermediateBeta L beta previous)
        (fun phase => M.section14ZeroTreeInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations tau time h (freeTransport (-(tau.1 : ℝ)) phase)) ≤
        ENNReal.ofReal ((section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount) *
          ∏ edge, bolNormReal (Boltzmann.layerBeta L beta previous) (h edge) := by
  dsimp only
  let realized := fun (phase : PhasePoint d) (parameters : Fin M.data.incidence.atomCount → Parameters) =>
    M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations 0 M.data.incidence.atomCount le_rfl (fun _ => freeTransport (-(tau.1 : ℝ)) phase) parameters
  let clocks := fun parameters : Fin M.data.incidence.atomCount → Parameters =>
    section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)
  let D := definition73RealAssociatedTimeDomain (B).data.layers tau
  let F := fun (phase : PhasePoint d) (parameters : Fin M.data.incidence.atomCount → Parameters) =>
    (realized phase parameters).2.toReal *
      (if clocks parameters ∈ D ∧ ∀ atom, clocks parameters atom < time then
        ∏ edge, h edge ((realized phase parameters).1.2.1 edge) else 0)
  let A := fun (phase : PhasePoint d) (parameters : Fin M.data.incidence.atomCount → Parameters) =>
    (realized phase parameters).2 * (if clocks parameters ∈ D then
      ∏ edge, ENNReal.ofReal |h edge ((realized phase parameters).1.2.1 edge)| else 0)
  let source := Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume)
  let density := fun phase : PhasePoint d => ∫⁻ parameters, A phase parameters ∂source
  have hclocks : Measurable clocks := (measurePreserving_section14SignedAngularAtomTimes schedule).measurable.comp
    (show Measurable (fun parameters : Fin M.data.incidence.atomCount → Parameters => fun index => (parameters index).1) by fun_prop)
  have region : MeasurableSet {parameters | clocks parameters ∈ D ∧ ∀ atom, clocks parameters atom < time} := by
    apply MeasurableSet.inter ((measurableSet_definition73RealAssociatedTimeDomain (B).data.layers tau).preimage hclocks)
    convert MeasurableSet.iInter (fun atom : (B).data.incidence.Atom =>
      measurableSet_lt ((measurable_pi_apply atom).comp hclocks)
        (measurable_const : Measurable (fun _ : Fin M.data.incidence.atomCount → Parameters => time))) using 1
    ext parameters
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  have hF (phase : PhasePoint d) : Measurable (F phase) := by
    have hrealized : Measurable (realized phase) :=
      (M.measurable_section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations 0 M.data.incidence.atomCount le_rfl).comp
        (f := fun parameters : Fin M.data.incidence.atomCount → Parameters =>
          ((fun _ => freeTransport (-(tau.1 : ℝ)) phase), parameters)) (measurable_const.prodMk measurable_id)
    apply hrealized.snd.ennreal_toReal.mul
    apply Measurable.ite region
    · apply Finset.measurable_prod
      intro edge _
      exact (measurable edge).comp ((measurable_pi_apply edge).comp hrealized.fst.snd.fst)
    · exact measurable_const
  have domination (phase : PhasePoint d) (parameters : Fin M.data.incidence.atomCount → Parameters) :
      ENNReal.ofReal |F phase parameters| ≤ A phase parameters := by
    have fluxFinite := M.surface_flux_finite uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      0 M.data.incidence.atomCount le_rfl (fun _ => freeTransport (-(tau.1 : ℝ)) phase) parameters
    dsimp only [F, A]
    by_cases member : clocks parameters ∈ D ∧ ∀ atom, clocks parameters atom < time
    · rw [ite_eq_left member, ite_eq_left member.1, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal fluxFinite, Finset.abs_prod,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
    · rw [ite_eq_right member, mul_zero, abs_zero, ENNReal.ofReal_zero]
      exact zero_le
  have actual := M.section14_originalTree_zero_input_bol_bound uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange
    h measurable spatial finite
  have normFinite : bolNorm (section14IntermediateBeta L beta previous) density ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.prod_ne_top (fun edge _ => finite edge))) actual
  constructor
  · intro phase
    change Integrable (F phase) source
    obtain ⟨cell, member⟩ := Estimates.latticeBallsCover_all_dimensions d phase.1
    have weighted : maxwellianWeight (section14IntermediateBeta L beta previous) phase * density phase ≤
        bolNorm (section14IntermediateBeta L beta previous) density :=
      (le_iSup (fun point : {z : PhasePoint d // ‖z.1 - latticePosition cell‖ ≤ Real.sqrt (d : ℝ)} =>
        bolIntegrand (section14IntermediateBeta L beta previous) density point.1) ⟨phase, member⟩).trans
          (ENNReal.le_tsum (f := bolLocalSup (section14IntermediateBeta L beta previous) density) cell)
    have densityFinite : density phase < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
      (ne_top_of_le_ne_top normFinite weighted) (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))
    refine ⟨(hF phase).aestronglyMeasurable, (hasFiniteIntegral_iff_norm (F phase)).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using (lintegral_mono (domination phase)).trans_lt densityFinite
  · have comparison (phase : PhasePoint d) :
        ENNReal.ofReal |∫ parameters, F phase parameters ∂source| ≤ density phase := by
      calc
        _ ≤ ∫⁻ parameters, ENNReal.ofReal |F phase parameters| ∂source := by
          simpa only [Real.enorm_eq_ofReal_abs] using (enorm_integral_le_lintegral_enorm (μ := source) (F phase))
        _ ≤ _ := lintegral_mono (domination phase)
    exact (bolNorm_mono comparison).trans actual

end
end Boltzmann.Molecule.LabeledMolecule
