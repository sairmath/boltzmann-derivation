module

public import Boltzmann.Estimates.Section14OriginalTreePaperBol
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Proposition 14.3: the literal signed bottom-input product

In the time-shifted frame used throughout Section 14.1, the input is the
product of the individual h_e at every original bottom end, restricted to
the original whole D. The proved absolute retained estimate gives genuine
integrability at EVERY root phase and the signed Bol norm bound. No
target bound or integrability is assumed. Physical IN from (14.2) remains
a separate identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
open scoped ENNReal BigOperators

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

include allDescendants rhoZero in
/-- The paper's signed input-product estimate on the actual retained
tree integral. The literal whole-D product is constructed in the theorem,
and absolute convergence is proved for EVERY output root phase. -/
theorem section14_signed_inputProduct_paper_bol_bound
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (layer : ℕ) (layerInRange : layer ≤ L)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer)
    {epsilon : ℝ} (he : 0 < epsilon) (previous : ℕ) (inRange : previous + 1 ≤ L)
    (smallEpsilon : epsilon ≤ Real.exp (-(max 1
      (2 * (10 * T + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1) ^ d *
        (Nat.factorial (d + 1) : ℝ) / (beta / (320 * (L : ℝ))) ^ (d + 1)))))
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ)
    (measurable : ∀ edge, Measurable (h edge))
    (finite : ∀ edge, bolNormReal (Boltzmann.layerBeta L beta previous) (h edge) ≠ ⊤) :
    let Q := fun state : State => if state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau then
      ∏ edge, h edge (state.1 edge.1) else 0
    (∀ phase : PhasePoint d, Integrable Q
      (retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon
        (fun _ => freeTransport (-(tau.1 : ℝ)) phase))) ∧
    bolNormReal (section14IntermediateBeta L beta previous)
      (fun phase : PhasePoint d => definition73AssociatedEpsilonFactor d (B).data.incidence epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon
          (fun _ => freeTransport (-(tau.1 : ℝ)) phase)) ≤
      ENNReal.ofReal |Real.log epsilon| *
        ENNReal.ofReal ((section14PaperTreeConstant d T beta * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount) *
          ∏ edge, bolNormReal (Boltzmann.layerBeta L beta previous) (h edge) := by
  dsimp only
  let Q := fun state : State => if state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau then
    ∏ edge, h edge (state.1 edge.1) else 0
  let absolute := fun state : State => ENNReal.ofReal |Q state|
  let inputs := fun (edge : (B).data.incidence.BottomEnd) (phase : PhasePoint d) => ENNReal.ofReal |h edge phase|
  have hQ : Measurable Q := by
    apply Measurable.ite ((measurableSet_definition73RealAssociatedTimeDomain (B).data.layers tau).preimage measurable_snd)
    · apply Finset.measurable_prod
      intro edge _
      exact (measurable edge).comp (by fun_prop)
    · exact measurable_const
  have product (state : State) : absolute state ≤ ∏ edge, inputs edge (state.1 edge.1) := by
    by_cases member : state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau
    · dsimp only [absolute, Q, inputs]
      rw [ite_eq_left member, Finset.abs_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
    · dsimp only [absolute, Q]
      rw [ite_eq_right member, abs_zero, ENNReal.ofReal_zero]
      exact zero_le
  have domain (state : State) (nonzero : absolute state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau := by
    by_contra outside
    apply nonzero
    dsimp only [absolute, Q]
    rw [ite_eq_right outside, abs_zero, ENNReal.ofReal_zero]
  have actual := M.section14_originalTree_paper_bol_bound uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget layer layerInRange singleLayer he previous inRange
    smallEpsilon inputs finite absolute hQ.abs.ennreal_ofReal product domain
  let density := M.section14OriginalTreeRetainedDensity uniqueRoot connected hasAtom schedule presentations epsilon (tau.1 : ℝ) absolute
  have normFinite : bolNorm (section14IntermediateBeta L beta previous) density ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.prod_ne_top (fun edge _ => finite edge))) actual
  have factorPositive : 0 < definition73AssociatedEpsilonFactor d (B).data.incidence epsilon :=
    zpow_pos he _
  constructor
  · intro phase
    let source : Measure State := retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon
      (fun _ => freeTransport (-(tau.1 : ℝ)) phase)
    change Integrable Q source
    obtain ⟨cell, member⟩ := Estimates.latticeBallsCover_all_dimensions d phase.1
    have weighted : maxwellianWeight (section14IntermediateBeta L beta previous) phase * density phase ≤
        bolNorm (section14IntermediateBeta L beta previous) density :=
      (le_iSup (fun point : {z : PhasePoint d // ‖z.1 - latticePosition cell‖ ≤ Real.sqrt (d : ℝ)} =>
        bolIntegrand (section14IntermediateBeta L beta previous) density point.1) ⟨phase, member⟩).trans
        (ENNReal.le_tsum (f := bolLocalSup (section14IntermediateBeta L beta previous) density) cell)
    have densityFinite : density phase < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
      (ne_top_of_le_ne_top normFinite weighted) (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))
    have rawFinite := ENNReal.lt_top_of_mul_ne_top_right densityFinite.ne
      (ENNReal.ofReal_ne_zero_iff.mpr factorPositive)
    change (∫⁻ state : State, ENNReal.ofReal |Q state| ∂source) < ⊤ at rawFinite
    refine ⟨hQ.aestronglyMeasurable, (hasFiniteIntegral_iff_norm Q).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using rawFinite
  · have comparison (phase : PhasePoint d) :
        ENNReal.ofReal |definition73AssociatedEpsilonFactor d (B).data.incidence epsilon *
          ∫ state : State, Q state ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon
            (fun _ => freeTransport (-(tau.1 : ℝ)) phase)| ≤ density phase := by
      change ENNReal.ofReal |_ * _| ≤ ENNReal.ofReal _ * _
      rw [abs_mul, abs_of_pos factorPositive, ENNReal.ofReal_mul factorPositive.le]
      apply mul_le_mul_right
      let source : Measure State := retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon
        (fun _ => freeTransport (-(tau.1 : ℝ)) phase)
      change ENNReal.ofReal |∫ state : State, Q state ∂source| ≤ ∫⁻ state : State, ENNReal.ofReal |Q state| ∂source
      simpa only [Real.enorm_eq_ofReal_abs] using (enorm_integral_le_lintegral_enorm (μ := source) Q)
    exact (bolNorm_mono comparison).trans actual

end

end Boltzmann.Molecule.LabeledMolecule
