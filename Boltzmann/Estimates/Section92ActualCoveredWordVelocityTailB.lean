module

public import Boltzmann.Estimates.Section92ActualCoveredWordFullAssemblyB
public import Boltzmann.Molecule.Definition73RegularExtensionIntegral
public import Boltzmann.Estimates.LatticeBallsCoverDimension
public import Boltzmann.Estimates.Section6InitialGainSourceSize

/-!
# A crude a priori bound for the velocity tail of the covered PLUS payload

Locked arXiv:2408.07818v3: the `Bol` norm (1.15) (printed p. 6), the associated operator (7.6)
and the full-molecule reduction (7.7)–(7.10) (printed pp. 64–65), and the velocity cut of
printed p. 86: "By (6.1), (6.2), (1.29), (1.34), `‖f^A(ℓτ)‖_{Bol^{2β/5}} ≤ C`. The definition of
`‖·‖_{Bol^{2β/5}}` implies that `f^A` decays exponentially in `v`, so we may restrict
`|v_e| ≤ |log ε|^{C*}` for each bottom end `e`, otherwise the exponential decay will overwhelm the
powers `ε^{-(d-1)(|E*|-2|M|)}` in (7.6) and the desired bound becomes trivial."

`Section92ActualCoveredWordFullAssemblyB` bounds the full normalized covered payload by the
capped leaf sum plus the normalized velocity tail
`ε^{-(d-1)(|E*|-2|M|)} · ∫ 1_{cap^c} · W` (`W` = `coveredWeightedPlusPayload … β`) against the
scheduled regular joint measure, and gains `e^{-reserve·|log ε|^{2Cv}}` on that tail. This module
supplies the missing a priori bound of the remaining tail integral, the paper's way:

* The scheduled regular joint measure reads its literal bottom phases through the restricted
  bottom volume (`setLIntegral_definition73ScheduledRegularJointMeasure_bottomWeight`): the
  regular kernel has mass at most one in every bottom fiber, as in (7.10). So any payload
  dominated by a product of bottom-end factors integrates to at most the product of the
  ordinary phase-space integrals of those factors
  (`lintegral_scheduledRegularJointMeasure_le_prod`).
* On the PLUS-shifted cell of each bottom end, the published lattice envelope
  (`coveredPlusPayload_le_lattice_gaussian`) bounds the covered payload by the summable lattice
  weights of the strictly earlier layers times `e^{-(2β/5)|v|²}`; the weight `e^{(β/5)|v|²}` of
  `W` leaves `e^{-(β/5)|v|²}`. Free transport preserves phase volume, so each bottom end costs
  at most `(Bq + 1)·|B(0,√d)|·(5π/β)^{d/2}` (`lintegral_cellGaussianMajorant_le`), where `Bq + 1`
  is the lattice sum of the layer envelope (`covered_layer_lattice_source_envelope`). The
  spatial `ℓ¹` structure of the `Bol` norm is what makes this finite.
* For the full source molecule the normalization is exactly `ε^{-(d-1)·#lines}`
  (`associatedEpsilonFactor_eq_inv_pow`), and the bottom ends are in bijection with the lines.

The theorems:

* `normalized_lintegral_coveredWeightedPlusPayload_le` and `normalized_velocityTail_le_crude`:
  `ε^{-(d-1)(|E*|-2|M|)} · ∫ (1_{cap^c}) W_β ≤ ε^{-(d-1)·#lines} · C_line^{#lines}` with the
  explicit per-line constant `C_line = (Bq + 1)·|B(0,√d)|·(5π/β)^{d/2}` of
  `velocityTailLineConstant` (fixed by `d`, `β` and the solution bound `Bq`, before `ε`);
* `reserve_absorbs_lines`: `e^{-reserve·|log ε|^{2Cv}} · ε^{-a·m} · K^m ≤ ε^N` once
  `m ≤ |log ε|^{C1}`, `C1 + 2 ≤ 2·Cv` and `ε ≤ exp (-max 1 ((a + log K + N)/reserve))`;
* `normalized_velocityTail_le_epsilon_pow`: the normalized velocity tail of FullAssemblyB's full
  payload of weight `βfull` (`βfull + 5·reserve ≤ β`) is at most `ε^N`, for every `N` fixed
  before `ε`, under `#lines ≤ |log ε|^{C1}` and `C1 + 2 ≤ 2·Cv`, below the explicit threshold
  `velocityTailThreshold d β Bbar reserve N` for any `Bbar ≥ Bq` fixed before `ε`;
* `lineCount_cast_le_log_pow`: for every source in FullAssemblyB's membership premise the line
  count is at most `|log ε|^{velocityTailSizeExponent d L}` once `ε ≤ e^{-(Γ+2)}` (the published
  raw carrier caps `Section6InitialGainSourceSize.regular_rawBounds`/`boundedError_rawBounds`
  and `naturalCaps_logBounds`), so `normalized_velocityTail_le_epsilon_pow_of_member` needs only
  `velocityTailSizeExponent d L + 2 ≤ 2·Cv`;
* `exists_actual_word_full_assembly_tail_absorbed_of_sectorB` and
  `exists_actual_word_full_assembly_tail_absorbedB`: FullAssemblyB's
  `exists_actual_word_full_assembly_of_sectorB` and `exists_actual_word_full_assemblyB` with the
  tail term replaced by `ε^N`; the threshold additionally contains
  `memberTailThreshold d Γ β Bbar reserve N`, and each output additionally assumes `Bq ≤ Bbar`.

## A remark on `actual_covered_plus_velocity_tail_le_weighted` (not formalized here)

That published bound replaces each bottom factor by its supremum in the position,
`(Bq + 1)·e^{-(2β/5)|v|²}` (`coveredPlusPayload_le_original_gaussian`), so its right side
integrates a positive function of the bottom velocities only against the scheduled joint
measure, that is (by the bottom-weight formula used below) against bottom volume restricted to
the regular extension set. That set is invariant under a common translation of all bottom
positions (contact times and contact conditions depend only on position and velocity
differences), so each of its velocity sections has Lebesgue measure `0` or `∞`. The right side
is therefore `0` or `+∞`; it is `+∞` already for a molecule without atoms and with one line
(the joint measure is then the pushforward of bottom volume). It is not used here.

## Nonclaims

The general absorption takes `#lines ≤ |log ε|^{C1}` as the size hypothesis of the paper's
Proposition 7.2 (proof part 1); the member forms read it from the published natural-cap
carrier bounds, whose exponent `velocityTailSizeExponent d L` is large, so the cap `Cv` must be
at least half of it plus one. No capped-sector, (9.75), (9.81) or word-rate statement, no
comparison of the cap's `|log ε|` powers in the leaf sum with the paper's budget, and no
producer of FullAssemblyB's sector constants are given here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredWordVelocityTailB

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Main.Section14ActualCompletePointwiseCoveredNativeRecursion
open Section92ActualCoveredOriginalPlusSource Section92ActualCoveredWordGaussianAmplitude
open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredLatticeSourceEnvelope
open scoped ENNReal BigOperators

noncomputable section

/-! ## The scheduled joint measure against bottom-end products -/

section Domination

variable {M : RawIncidence} {d : ℕ}

-- The bottom volume of the scheduled joint measure is built with this finite instance.
attribute [local instance 2000] Fintype.ofFinite

/-- **Bottom-product domination ((7.10)).** If a nonnegative function on the all-edge chart is
dominated by `c` times a product of measurable bottom-end factors evaluated at the literal
bottom phases, its integral against the scheduled regular joint measure is at most `c` times the
product of the ordinary phase-space integrals of the factors. The joint measure reads the bottom
phases through bottom volume restricted to the regular extension set; no normalization of the
regular kernel is assumed. -/
theorem lintegral_scheduledRegularJointMeasure_le_prod [inst : Fintype M.BottomEnd]
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (F : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) (c : ℝ≥0∞)
    (h : M.BottomEnd → PhasePoint d → ℝ≥0∞) (hmeasurable : ∀ edge, Measurable (h edge))
    (dominated : ∀ state, F state ≤ c * ∏ edge, h edge (state.1 edge.val)) :
    (∫⁻ state, F state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ≤
      c * ∏ edge, ∫⁻ z, h edge z := by
  obtain rfl : inst = @Fintype.ofFinite M.BottomEnd Subtype.finite := Subsingleton.elim _ _
  have productMeasurable : Measurable
      (fun bottom : Definition73BottomEndPhaseConfiguration d M => ∏ edge, h edge (bottom edge)) :=
    Finset.measurable_prod _ fun edge _ => (hmeasurable edge).comp (measurable_pi_apply edge)
  have reader : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      definition73BottomEndPhaseRestriction state.1) :=
    measurable_definition73BottomEndPhaseRestriction.comp measurable_fst
  have bottomFormula := schedule.setLIntegral_definition73ScheduledRegularJointMeasure_bottomWeight
    hpath presentations epsilon Set.univ MeasurableSet.univ _ productMeasurable
  simp only [Measure.restrict_univ] at bottomFormula
  calc
    (∫⁻ state, F state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ≤
        ∫⁻ state, c * ∏ edge, h edge (definition73BottomEndPhaseRestriction state.1 edge)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon :=
      lintegral_mono fun state => dominated state
    _ = c * ∫⁻ state, ∏ edge, h edge (definition73BottomEndPhaseRestriction state.1 edge)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon :=
      lintegral_const_mul c (productMeasurable.comp reader)
    _ ≤ c * ∫⁻ bottom, ∏ edge, h edge (bottom edge)
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
      refine mul_le_mul' le_rfl ?_
      rw [bottomFormula]
      exact setLIntegral_le_lintegral _ _
    _ = c * ∏ edge, ∫⁻ z, h edge z := by
      rw [volume_pi, lintegral_fintype_prod_eq_prod fun edge => (hmeasurable edge).aemeasurable]

end Domination

/-! ## One bottom end: the cell Gaussian majorant -/

section Envelope

variable {d : ℕ}

theorem measurableSet_latticeCell (alpha : Fin d → ℤ) : MeasurableSet (latticeCell d alpha) := by
  rw [latticeCell_eq_prod]
  exact measurableSet_closedBall.prod MeasurableSet.univ

theorem measurable_gaussianWeight (c : ℝ) :
    Measurable (fun y : PhasePoint d => ENNReal.ofReal (Real.exp (-c * ‖y.2‖ ^ 2))) :=
  (Real.measurable_exp.comp (measurable_const.mul (measurable_snd.norm.pow_const 2))).ennreal_ofReal

/-- The cell Gaussian majorant of one bottom factor: the lattice weights `A` at the cell of the
free-transported phase, times the Gaussian `e^{-c|v|²}`. -/
def cellGaussianMajorant (A : (Fin d → ℤ) → ℝ≥0∞) (c t : ℝ) (z : PhasePoint d) : ℝ≥0∞ :=
  ∑' alpha : Fin d → ℤ, A alpha *
    (latticeCell d alpha).indicator
      (fun y : PhasePoint d => ENNReal.ofReal (Real.exp (-c * ‖y.2‖ ^ 2))) (freeTransport t z)

/-- The cell constant `|B(0,√d)| · ∫ e^{-c|v|²} dv`. -/
def cellGaussianConstant (d : ℕ) (c : ℝ) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : Position d) (Real.sqrt (d : ℝ))) * gaussianMass c d

theorem cellGaussianConstant_ne_top (d : ℕ) {c : ℝ} (positive : 0 < c) :
    cellGaussianConstant d c ≠ ⊤ :=
  ENNReal.mul_ne_top measure_closedBall_lt_top.ne (gaussianMass_ne_top positive d)

theorem measurable_cellGaussianMajorant (A : (Fin d → ℤ) → ℝ≥0∞) (c t : ℝ) :
    Measurable (cellGaussianMajorant A c t) := by
  unfold cellGaussianMajorant
  exact Measurable.tsum fun alpha => measurable_const.mul
    (((measurable_gaussianWeight c).indicator (measurableSet_latticeCell alpha)).comp
      (measurable_freeTransport t))

/-- One cell term dominates the factor at its own cell. -/
theorem le_cellGaussianMajorant (A : (Fin d → ℤ) → ℝ≥0∞) (c t : ℝ) (alpha : Fin d → ℤ)
    (z : PhasePoint d) (inCell : freeTransport t z ∈ latticeCell d alpha) :
    A alpha * ENNReal.ofReal (Real.exp (-c * ‖z.2‖ ^ 2)) ≤ cellGaussianMajorant A c t z := by
  calc
    A alpha * ENNReal.ofReal (Real.exp (-c * ‖z.2‖ ^ 2)) =
        A alpha * (latticeCell d alpha).indicator
          (fun y : PhasePoint d => ENNReal.ofReal (Real.exp (-c * ‖y.2‖ ^ 2)))
            (freeTransport t z) := by
      rw [Set.indicator_of_mem inCell]
      rfl
    _ ≤ cellGaussianMajorant A c t z :=
      ENNReal.le_tsum (f := fun alpha : Fin d → ℤ => A alpha *
        (latticeCell d alpha).indicator
          (fun y : PhasePoint d => ENNReal.ofReal (Real.exp (-c * ‖y.2‖ ^ 2)))
            (freeTransport t z)) alpha

/-- **One bottom end costs the lattice sum times the cell constant.** Free transport preserves
phase volume, and over one radius-`√d` cell the Gaussian `e^{-c|v|²}` integrates to at most the
ball volume times the Gaussian mass. -/
theorem lintegral_cellGaussianMajorant_le (A : (Fin d → ℤ) → ℝ≥0∞) (c t : ℝ) :
    ∫⁻ z, cellGaussianMajorant A c t z ≤ (∑' alpha, A alpha) * cellGaussianConstant d c := by
  have gaussian := measurable_gaussianWeight (d := d) c
  have termMeasurable : ∀ alpha : Fin d → ℤ, Measurable (fun z : PhasePoint d =>
      (latticeCell d alpha).indicator
        (fun y : PhasePoint d => ENNReal.ofReal (Real.exp (-c * ‖y.2‖ ^ 2))) (freeTransport t z)) :=
    fun alpha => (gaussian.indicator (measurableSet_latticeCell alpha)).comp
      (measurable_freeTransport t)
  have cell : ∀ alpha : Fin d → ℤ,
      ∫⁻ z, (latticeCell d alpha).indicator
        (fun y : PhasePoint d => ENNReal.ofReal (Real.exp (-c * ‖y.2‖ ^ 2)))
          (freeTransport t z) ≤ cellGaussianConstant d c := by
    intro alpha
    rw [(measurePreserving_freeTransport t).lintegral_comp
        (gaussian.indicator (measurableSet_latticeCell alpha)),
      lintegral_indicator (measurableSet_latticeCell alpha)]
    refine (lintegral_latticeCell_le (beta := c) _ alpha).trans ?_
    rw [Measure.addHaar_closedBall_center]
    have sup : bolLocalSup c
        (fun y : PhasePoint d => ENNReal.ofReal (Real.exp (-c * ‖y.2‖ ^ 2))) alpha ≤ 1 := by
      apply iSup_le
      intro z
      change ENNReal.ofReal (Real.exp (c * ‖z.1.2‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-c * ‖z.1.2‖ ^ 2)) ≤ 1
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      have cancel : c * ‖z.1.2‖ ^ 2 + -c * ‖z.1.2‖ ^ 2 = 0 := by ring
      rw [cancel, Real.exp_zero, ENNReal.ofReal_one]
    calc
      _ ≤ volume (Metric.closedBall (0 : Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass c d * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl sup)
      _ = cellGaussianConstant d c := by rw [mul_one]; rfl
  calc
    ∫⁻ z, cellGaussianMajorant A c t z =
        ∑' alpha, ∫⁻ z, A alpha * (latticeCell d alpha).indicator
          (fun y : PhasePoint d => ENNReal.ofReal (Real.exp (-c * ‖y.2‖ ^ 2)))
            (freeTransport t z) :=
      lintegral_tsum fun alpha => (measurable_const.mul (termMeasurable alpha)).aemeasurable
    _ = ∑' alpha, A alpha * ∫⁻ z, (latticeCell d alpha).indicator
          (fun y : PhasePoint d => ENNReal.ofReal (Real.exp (-c * ‖y.2‖ ^ 2)))
            (freeTransport t z) :=
      tsum_congr fun alpha => lintegral_const_mul _ (termMeasurable alpha)
    _ ≤ ∑' alpha, A alpha * cellGaussianConstant d c :=
      ENNReal.tsum_le_tsum fun alpha => mul_le_mul' le_rfl (cell alpha)
    _ = (∑' alpha, A alpha) * cellGaussianConstant d c := ENNReal.tsum_mul_right

end Envelope

/-! ## The covered payload against its bottom ends -/

section Payload

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family}

/-- The majorant of one original bottom end: the lattice envelope of its strictly earlier
layer at the cell of its PLUS-shifted phase, times the Gaussian `e^{-(β/5)|v|²}` left by the
weight `e^{(β/5)|v|²}`. -/
def bottomEndMajorant (input : QualifiedSourceInput source family d p.epsilon) (beta : ℝ)
    (q : TimeDependentDensity d) (edge : source.molecule.data.incidence.BottomEnd) :
    PhasePoint d → ℝ≥0∞ :=
  cellGaussianMajorant
    (coveredLayerLatticeSourceEnvelope p hd two f0 finite beta q
      ((source.molecule.data.layers.startLayerOfBottomEnd edge).1 - 1))
    (beta / 5) (definition73BottomEndStartTime input.lowest input.tau edge)

private theorem bottom_layer_earlier (input : QualifiedSourceInput source family d p.epsilon)
    (ell : ℕ) (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (edge : source.molecule.data.incidence.BottomEnd) :
    (source.molecule.data.layers.startLayerOfBottomEnd edge).1 - 1 < ell := by
  have positive : 1 ≤ (source.molecule.data.layers.startLayerOfBottomEnd edge).1 :=
    input.lowest.trans (AtomLayer.lower_le _)
  have bounded : (source.molecule.data.layers.startLayerOfBottomEnd edge).1 ≤ ell :=
    (AtomLayer.le_upper _).trans highest
  omega

/-- The bottom ends are in bijection with the original lines. -/
theorem card_bottomEnd (source : InitialGainMolecule) :
    Fintype.card source.molecule.data.incidence.BottomEnd =
      source.molecule.data.incidence.lineCount := by
  calc
    _ = Fintype.card source.molecule.data.incidence.Line :=
      Fintype.card_congr source.molecule.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm
    _ = _ := Identity.card

/-- **Pointwise bottom-end domination of the weighted payload.** On every all-edge state the
covered weighted payload of the solution's weight `β` is at most the single initial gain times
the product of the bottom-end majorants at the literal bottom phases. Each bottom end is placed
in a lattice cell by the all-dimensional covering; the original support, clock mask and links
are those of the published lattice bound. -/
theorem coveredWeightedPlusPayload_le_bottomEndMajorant
    (input : QualifiedSourceInput source family d p.epsilon)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    coveredWeightedPlusPayload p hd two f0 finite input beta raw ≤
      ENNReal.ofReal (source.gain.factor d p.epsilon) *
        ∏ edge : source.molecule.data.incidence.BottomEnd,
          bottomEndMajorant p hd two f0 finite input beta q edge (raw.1 edge.val) := by
  choose alpha cells using fun edge : source.molecule.data.incidence.BottomEnd =>
    latticeBallsCover_all_dimensions d
      (freeTransport (definition73BottomEndStartTime input.lowest input.tau edge)
        (raw.1 edge.val)).1
  have lattice := coveredPlusPayload_le_lattice_gaussian p hd two f0 finite input beta
    betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha raw cells
  have carrier : (∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
      ‖(raw.1 edge).2‖ ^ 2) =
      ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2 :=
    Finset.sum_subtype _ (fun _ => Iff.rfl) _
  have gaussianProduct : (∏ edge : source.molecule.data.incidence.BottomEnd,
      ENNReal.ofReal (Real.exp (-(beta / 5) * ‖(raw.1 edge.val).2‖ ^ 2))) =
      ENNReal.ofReal (Real.exp (-(beta / 5) *
        ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum,
      ← Finset.mul_sum]
  have combine : ENNReal.ofReal (Real.exp (-(2 * beta / 5) *
        ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2)) *
      ENNReal.ofReal (Real.exp ((beta / 5) *
        ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2)) =
      ENNReal.ofReal (Real.exp (-(beta / 5) *
        ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  calc
    coveredWeightedPlusPayload p hd two f0 finite input beta raw =
        coveredPlusPayload p hd two f0 finite input raw *
          ENNReal.ofReal (Real.exp ((beta / 5) *
            ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2)) := by
      change coveredPlusPayload p hd two f0 finite input raw *
          ENNReal.ofReal (Real.exp ((beta / 5) *
            ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2)) = _
      rw [carrier]
    _ ≤ (ENNReal.ofReal (source.gain.factor d p.epsilon) *
          (coveredBottomLatticeWeight p hd two f0 finite beta q alpha *
            ENNReal.ofReal (Real.exp (-(2 * beta / 5) *
              ∑ edge : source.molecule.data.incidence.BottomEnd,
                ‖(raw.1 edge.val).2‖ ^ 2)))) *
          ENNReal.ofReal (Real.exp ((beta / 5) *
            ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2)) :=
      mul_le_mul' lattice le_rfl
    _ = ENNReal.ofReal (source.gain.factor d p.epsilon) *
          (coveredBottomLatticeWeight p hd two f0 finite beta q alpha *
            ENNReal.ofReal (Real.exp (-(beta / 5) *
              ∑ edge : source.molecule.data.incidence.BottomEnd,
                ‖(raw.1 edge.val).2‖ ^ 2))) := by
      rw [mul_assoc, mul_assoc, combine]
    _ = ENNReal.ofReal (source.gain.factor d p.epsilon) *
          ∏ edge : source.molecule.data.incidence.BottomEnd,
            (coveredLayerLatticeSourceEnvelope p hd two f0 finite beta q
                ((source.molecule.data.layers.startLayerOfBottomEnd edge).1 - 1) (alpha edge) *
              ENNReal.ofReal (Real.exp (-(beta / 5) * ‖(raw.1 edge.val).2‖ ^ 2))) := by
      rw [Finset.prod_mul_distrib, gaussianProduct]
      rfl
    _ ≤ ENNReal.ofReal (source.gain.factor d p.epsilon) *
          ∏ edge : source.molecule.data.incidence.BottomEnd,
            bottomEndMajorant p hd two f0 finite input beta q edge (raw.1 edge.val) := by
      refine mul_le_mul' le_rfl (Finset.prod_le_prod' fun edge _ => ?_)
      exact le_cellGaussianMajorant _ _ _ _ _ (cells edge)

/-- **The crude integral of the weighted payload.** Against the scheduled regular joint measure
of any atom schedule, the covered weighted payload of the solution's weight `β` integrates to at
most the single initial gain times `((Bq + 1)·|B(0,√d)|·∫ e^{-(β/5)|v|²} dv)^{#lines}`. -/
theorem lintegral_coveredWeightedPlusPayload_le
    (input : QualifiedSourceInput source family d p.epsilon)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization) :
    (∫⁻ state, coveredWeightedPlusPayload p hd two f0 finite input beta state
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon) ≤
      ENNReal.ofReal (source.gain.factor d p.epsilon) *
        (ENNReal.ofReal (Bq + 1) * cellGaussianConstant d (beta / 5)) ^
          source.molecule.data.incidence.lineCount := by
  refine (lintegral_scheduledRegularJointMeasure_le_prod schedule
    source.molecule.wellFormed.linePathWellFormed input.presentations p.epsilon
    (coveredWeightedPlusPayload p hd two f0 finite input beta)
    (ENNReal.ofReal (source.gain.factor d p.epsilon))
    (bottomEndMajorant p hd two f0 finite input beta q)
    (fun _ => measurable_cellGaussianMajorant _ _ _)
    (coveredWeightedPlusPayload_le_bottomEndMajorant p hd two f0 finite input beta betaPositive
      q ell before highest T horizon Bq BqNonnegative solutionBound)).trans ?_
  refine mul_le_mul' le_rfl ?_
  calc
    (∏ edge : source.molecule.data.incidence.BottomEnd,
        ∫⁻ z, bottomEndMajorant p hd two f0 finite input beta q edge z) ≤
        ∏ _edge : source.molecule.data.incidence.BottomEnd,
          ENNReal.ofReal (Bq + 1) * cellGaussianConstant d (beta / 5) := by
      refine Finset.prod_le_prod' fun edge _ => ?_
      refine (lintegral_cellGaussianMajorant_le _ _ _).trans (mul_le_mul' ?_ le_rfl)
      exact (covered_layer_lattice_source_envelope p hd two f0 finite beta betaPositive q ell
        before _ (bottom_layer_earlier p input ell highest edge) Bq BqNonnegative T horizon
        solutionBound).1
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, card_bottomEnd]

/-- For the full source molecule the (7.6) normalization is exactly `ε^{-(d-1)·#lines}`. -/
theorem associatedEpsilonFactor_eq_inv_pow
    (input : QualifiedSourceInput source family d p.epsilon) :
    definition73AssociatedEpsilonFactor d source.molecule.data.incidence p.epsilon =
      (p.epsilon ^ ((d - 1) * source.molecule.data.incidence.lineCount))⁻¹ := by
  unfold definition73AssociatedEpsilonFactor
  rw [definition73AssociatedEpsilonExponent_eq_particleLines_of_full d source.molecule.data
    source.molecule.wellFormed input.full, neg_mul, zpow_neg]
  simp only [RawIncidence.particleLineNumber, RawIncidence.card_lineFinset]
  rw [← Nat.cast_mul, zpow_natCast]

/-- The per-line constant `(Bq + 1)·|B(0,√d)|·(5π/β)^{d/2}` of the crude bound, fixed by the
dimension, the weight and the solution bound. -/
def velocityTailLineConstant (d : ℕ) (beta Bq : ℝ) : ℝ :=
  (Bq + 1) * (cellGaussianConstant d (beta / 5)).toReal

theorem velocityTailLineConstant_nonneg (d : ℕ) (beta : ℝ) {Bq : ℝ} (BqNonnegative : 0 ≤ Bq) :
    0 ≤ velocityTailLineConstant d beta Bq :=
  mul_nonneg (by linarith) ENNReal.toReal_nonneg

theorem velocityTailLineConstant_mono (d : ℕ) (beta : ℝ) {Bq Bbar : ℝ} (bound : Bq ≤ Bbar) :
    velocityTailLineConstant d beta Bq ≤ velocityTailLineConstant d beta Bbar :=
  mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg

/-- **The crude normalized bound (p. 86).** The (7.6)-normalized integral of the covered
weighted payload of the solution's weight `β` is at most `ε^{-(d-1)·#lines}·C_line^{#lines}`
with `C_line = velocityTailLineConstant d β Bq`. -/
theorem normalized_lintegral_coveredWeightedPlusPayload_le
    (input : QualifiedSourceInput source family d p.epsilon)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        p.epsilon) *
      ∫⁻ state, coveredWeightedPlusPayload p hd two f0 finite input beta state
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
      ENNReal.ofReal ((p.epsilon ^ ((d - 1) * source.molecule.data.incidence.lineCount))⁻¹ *
        velocityTailLineConstant d beta Bq ^ source.molecule.data.incidence.lineCount) := by
  have crude := lintegral_coveredWeightedPlusPayload_le p hd two f0 finite input beta
    betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound schedule
  have gainLe : ENNReal.ofReal (source.gain.factor d p.epsilon) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (source.gain.factor_le_one d p.epsilon_positive p.epsilon_lt_one.le)
  have constantEq : ENNReal.ofReal (Bq + 1) * cellGaussianConstant d (beta / 5) =
      ENNReal.ofReal (velocityTailLineConstant d beta Bq) := by
    rw [velocityTailLineConstant, ENNReal.ofReal_mul (by linarith),
      ENNReal.ofReal_toReal (cellGaussianConstant_ne_top d (by positivity))]
  have factorNonnegative :
      0 ≤ (p.epsilon ^ ((d - 1) * source.molecule.data.incidence.lineCount))⁻¹ :=
    inv_nonneg.mpr (pow_nonneg p.epsilon_positive.le _)
  rw [associatedEpsilonFactor_eq_inv_pow p input, ENNReal.ofReal_mul factorNonnegative,
    ENNReal.ofReal_pow (velocityTailLineConstant_nonneg d beta BqNonnegative), ← constantEq]
  refine mul_le_mul' le_rfl (crude.trans ?_)
  calc
    _ ≤ 1 * (ENNReal.ofReal (Bq + 1) * cellGaussianConstant d (beta / 5)) ^
          source.molecule.data.incidence.lineCount := mul_le_mul' gainLe le_rfl
    _ = _ := one_mul _

/-- **The crude normalized velocity tail.** The same bound for the velocity tail beyond any cap
`Cv`, in the exact form of FullAssemblyB's tail term. -/
theorem normalized_velocityTail_le_crude
    (input : QualifiedSourceInput source family d p.epsilon) (Cv : ℝ)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        p.epsilon) *
      ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
        (coveredWeightedPlusPayload p hd two f0 finite input beta) state
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
      ENNReal.ofReal ((p.epsilon ^ ((d - 1) * source.molecule.data.incidence.lineCount))⁻¹ *
        velocityTailLineConstant d beta Bq ^ source.molecule.data.incidence.lineCount) :=
  (mul_le_mul' le_rfl (lintegral_mono fun state => Set.indicator_le_self _ _ state)).trans
    (normalized_lintegral_coveredWeightedPlusPayload_le p hd two f0 finite input beta
      betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound schedule)

end Payload

/-! ## Absorption by the Gaussian reserve -/

section Absorption

/-- **The reserve absorbs the line growth.** For `m ≤ |log ε|^{C1}` lines with
`C1 + 2 ≤ 2·Cv`, the Gaussian tail factor `e^{-reserve·(|log ε|^{Cv})²}` beats `ε^{-a·m}·K^m`
by `ε^N`, below the explicit threshold `exp (-max 1 ((a + log K + N)/reserve))`. -/
theorem reserve_absorbs_lines {reserve Cv C1 K epsilon : ℝ} {a m N : ℕ}
    (reservePositive : 0 < reserve) (C1Nonnegative : 0 ≤ C1) (capRoom : C1 + 2 ≤ 2 * Cv)
    (KOne : 1 ≤ K) (epsilonPositive : 0 < epsilon)
    (small : epsilon ≤ Real.exp (-max 1 (((a : ℝ) + Real.log K + N) / reserve)))
    (size : (m : ℝ) ≤ |Real.log epsilon| ^ C1) :
    Real.exp (-reserve * (|Real.log epsilon| ^ Cv) ^ 2) * ((epsilon ^ (a * m))⁻¹ * K ^ m) ≤
      epsilon ^ N := by
  have logBound : Real.log epsilon ≤ -max 1 (((a : ℝ) + Real.log K + N) / reserve) := by
    have bound := Real.log_le_log epsilonPositive small
    rwa [Real.log_exp] at bound
  have maxOne : (1 : ℝ) ≤ max 1 (((a : ℝ) + Real.log K + N) / reserve) := le_max_left _ _
  have logNegative : Real.log epsilon < 0 := by linarith
  have xEq : |Real.log epsilon| = -Real.log epsilon := abs_of_neg logNegative
  have large : max 1 (((a : ℝ) + Real.log K + N) / reserve) ≤ |Real.log epsilon| := by
    rw [xEq]
    linarith
  have xOne : 1 ≤ |Real.log epsilon| := maxOne.trans large
  have xPositive : 0 < |Real.log epsilon| := by linarith
  have ratio : ((a : ℝ) + Real.log K + N) / reserve ≤ |Real.log epsilon| :=
    (le_max_right _ _).trans large
  have count : (a : ℝ) + Real.log K + N ≤ reserve * |Real.log epsilon| := by
    rw [div_le_iff₀ reservePositive] at ratio
    linarith
  have logK : 0 ≤ Real.log K := Real.log_nonneg KOne
  have KPositive : 0 < K := by linarith
  have powerOne : 1 ≤ |Real.log epsilon| ^ C1 := Real.one_le_rpow xOne C1Nonnegative
  have succEq : |Real.log epsilon| ^ (C1 + 1) = |Real.log epsilon| ^ C1 * |Real.log epsilon| :=
    Real.rpow_add_one xPositive.ne' C1
  have succSuccEq : |Real.log epsilon| ^ (C1 + 2) =
      |Real.log epsilon| ^ (C1 + 1) * |Real.log epsilon| := by
    rw [show C1 + 2 = (C1 + 1) + 1 by ring]
    exact Real.rpow_add_one xPositive.ne' (C1 + 1)
  have capEq : (|Real.log epsilon| ^ Cv) ^ 2 = |Real.log epsilon| ^ (2 * Cv) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul xPositive.le]
    congr 1
    push_cast
    ring
  have capMono : |Real.log epsilon| ^ (C1 + 2) ≤ |Real.log epsilon| ^ (2 * Cv) :=
    Real.rpow_le_rpow_of_exponent_le xOne capRoom
  have powerLe : |Real.log epsilon| ^ C1 ≤ |Real.log epsilon| ^ (C1 + 1) := by
    rw [succEq]
    nlinarith
  have xLe : |Real.log epsilon| ≤ |Real.log epsilon| ^ (C1 + 1) := by
    rw [succEq]
    nlinarith
  have sizeTerm : (m : ℝ) * ((a : ℝ) * |Real.log epsilon| + Real.log K) ≤
      |Real.log epsilon| ^ C1 * ((a : ℝ) * |Real.log epsilon| + Real.log K) :=
    mul_le_mul_of_nonneg_right size (by positivity)
  have expand : |Real.log epsilon| ^ C1 * ((a : ℝ) * |Real.log epsilon| + Real.log K) =
      (a : ℝ) * |Real.log epsilon| ^ (C1 + 1) + |Real.log epsilon| ^ C1 * Real.log K := by
    rw [succEq]
    ring
  have logTerm : |Real.log epsilon| ^ C1 * Real.log K ≤
      |Real.log epsilon| ^ (C1 + 1) * Real.log K :=
    mul_le_mul_of_nonneg_right powerLe logK
  have NTerm : (N : ℝ) * |Real.log epsilon| ≤ (N : ℝ) * |Real.log epsilon| ^ (C1 + 1) :=
    mul_le_mul_of_nonneg_left xLe (Nat.cast_nonneg N)
  have budget : ((a : ℝ) + Real.log K + N) * |Real.log epsilon| ^ (C1 + 1) ≤
      reserve * |Real.log epsilon| * |Real.log epsilon| ^ (C1 + 1) :=
    mul_le_mul_of_nonneg_right count (by positivity)
  have reserveEq : reserve * |Real.log epsilon| * |Real.log epsilon| ^ (C1 + 1) =
      reserve * |Real.log epsilon| ^ (C1 + 2) := by
    rw [succSuccEq]
    ring
  have reserveLe : reserve * |Real.log epsilon| ^ (C1 + 2) ≤
      reserve * (|Real.log epsilon| ^ Cv) ^ 2 := by
    rw [capEq]
    exact mul_le_mul_of_nonneg_left capMono reservePositive.le
  have exponent : -reserve * (|Real.log epsilon| ^ Cv) ^ 2 +
      (m : ℝ) * ((a : ℝ) * |Real.log epsilon| + Real.log K) ≤
      (N : ℝ) * (-|Real.log epsilon|) := by
    linarith
  have epsilonEq : epsilon = Real.exp (-|Real.log epsilon|) := by
    rw [xEq, neg_neg, Real.exp_log epsilonPositive]
  have epsilonPow : Real.exp (((a * m : ℕ) : ℝ) * (-|Real.log epsilon|)) = epsilon ^ (a * m) := by
    rw [Real.exp_nat_mul, ← epsilonEq]
  have KPow : Real.exp ((m : ℝ) * Real.log K) = K ^ m := by
    rw [Real.exp_nat_mul, Real.exp_log KPositive]
  have NPow : Real.exp ((N : ℝ) * (-|Real.log epsilon|)) = epsilon ^ N := by
    rw [Real.exp_nat_mul, ← epsilonEq]
  calc
    Real.exp (-reserve * (|Real.log epsilon| ^ Cv) ^ 2) * ((epsilon ^ (a * m))⁻¹ * K ^ m) =
        Real.exp (-reserve * (|Real.log epsilon| ^ Cv) ^ 2 +
          (m : ℝ) * ((a : ℝ) * |Real.log epsilon| + Real.log K)) := by
      rw [← epsilonPow, ← KPow, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    _ ≤ Real.exp ((N : ℝ) * (-|Real.log epsilon|)) := Real.exp_le_exp.mpr exponent
    _ = epsilon ^ N := NPow

end Absorption

/-! ## The velocity tail of the full assembly -/

section Tail

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family}

/-- The explicit threshold of the tail absorption: it depends only on the dimension, the
weight `β`, a solution bound `Bbar ≥ Bq`, the reserve and the target power `N`. -/
def velocityTailThreshold (d : ℕ) (beta Bbar reserve : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-max 1 ((((d - 1 : ℕ) : ℝ) +
    Real.log (max 1 (velocityTailLineConstant d beta Bbar)) + N) / reserve))

theorem velocityTailThreshold_pos (d : ℕ) (beta Bbar reserve : ℝ) (N : ℕ) :
    0 < velocityTailThreshold d beta Bbar reserve N :=
  Real.exp_pos _

/-- **The velocity tail of FullAssemblyB is at most `ε^N` (p. 86).** For the full payload of
weight `βfull` with `βfull + 5·reserve ≤ β` (the solution's weight), on the same scheduled joint
measure and with the same (7.6) normalization as the tail term of
`exists_actual_word_full_assembly_of_sectorB`: if the number of lines is at most `|log ε|^{C1}`
with `C1 + 2 ≤ 2·Cv`, and `ε` is below the explicit threshold for some `Bbar ≥ Bq`, the
normalized tail is at most `ε^N`. All of `Cv`, `C1`, `reserve`, `N`, `β`, `Bbar` are fixed
before `ε`. -/
theorem normalized_velocityTail_le_epsilon_pow
    (input : QualifiedSourceInput source family d p.epsilon)
    (Cv beta betaFull reserve C1 Bbar : ℝ) (betaPositive : 0 < beta)
    (reservePositive : 0 < reserve) (reserveRoom : betaFull + 5 * reserve ≤ beta)
    (C1Nonnegative : 0 ≤ C1) (capRoom : C1 + 2 ≤ 2 * Cv) (N : ℕ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq) (BqBound : Bq ≤ Bbar)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (small : p.epsilon ≤ velocityTailThreshold d beta Bbar reserve N)
    (size : (source.molecule.data.incidence.lineCount : ℝ) ≤ |Real.log p.epsilon| ^ C1) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        p.epsilon) *
      ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
        (coveredWeightedPlusPayload p hd two f0 finite input betaFull) state
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
      ENNReal.ofReal (p.epsilon ^ N) := by
  have reserveTail := tail_integral_le_reserve p hd two f0 finite input Cv beta betaFull reserve
    reservePositive.le reserveRoom
    (schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon)
  have crude := normalized_velocityTail_le_crude p hd two f0 finite input Cv beta betaPositive q
    ell before highest T horizon Bq BqNonnegative solutionBound schedule
  have lineNonnegative := velocityTailLineConstant_nonneg d beta BqNonnegative
  have lineLe : velocityTailLineConstant d beta Bq ≤
      max 1 (velocityTailLineConstant d beta Bbar) :=
    (velocityTailLineConstant_mono d beta BqBound).trans (le_max_right _ _)
  have absorbed := reserve_absorbs_lines (a := d - 1)
    (m := source.molecule.data.incidence.lineCount) (N := N) reservePositive C1Nonnegative
    capRoom (le_max_left _ _) p.epsilon_positive small size
  have powerLe : velocityTailLineConstant d beta Bq ^ source.molecule.data.incidence.lineCount ≤
      max 1 (velocityTailLineConstant d beta Bbar) ^ source.molecule.data.incidence.lineCount :=
    pow_le_pow_left₀ lineNonnegative lineLe _
  have inverseNonnegative :
      0 ≤ (p.epsilon ^ ((d - 1) * source.molecule.data.incidence.lineCount))⁻¹ :=
    inv_nonneg.mpr (pow_nonneg p.epsilon_positive.le _)
  calc
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
          p.epsilon) *
        ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
          (coveredWeightedPlusPayload p hd two f0 finite input betaFull) state
          ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
            p.epsilon) *
          (ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2)) *
            ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
              (coveredWeightedPlusPayload p hd two f0 finite input beta) state
              ∂schedule.definition73ScheduledRegularJointMeasure input.presentations
                p.epsilon) :=
      mul_le_mul' le_rfl reserveTail
    _ = ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2)) *
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
              p.epsilon) *
            ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
              (coveredWeightedPlusPayload p hd two f0 finite input beta) state
              ∂schedule.definition73ScheduledRegularJointMeasure input.presentations
                p.epsilon) :=
      mul_left_comm _ _ _
    _ ≤ ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2)) *
          ENNReal.ofReal
            ((p.epsilon ^ ((d - 1) * source.molecule.data.incidence.lineCount))⁻¹ *
              velocityTailLineConstant d beta Bq ^ source.molecule.data.incidence.lineCount) :=
      mul_le_mul' le_rfl crude
    _ = ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2) *
          ((p.epsilon ^ ((d - 1) * source.molecule.data.incidence.lineCount))⁻¹ *
            velocityTailLineConstant d beta Bq ^ source.molecule.data.incidence.lineCount)) :=
      (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
    _ ≤ ENNReal.ofReal (p.epsilon ^ N) := by
      apply ENNReal.ofReal_le_ofReal
      refine le_trans ?_ absorbed
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left powerLe inverseNonnegative)
        (Real.exp_nonneg _)

end Tail

/-! ## The line count from the source membership -/

section Size

open Section6InitialGainSourceSize

/-- The natural-cap line-count exponent `L + ((10d)²)^L·(1 + 20d) + 2` of Proposition 7.2
(proof part 1), fixed by the dimension and the number of layers. -/
def velocityTailSizeExponent (d layers : ℕ) : ℕ :=
  layers + ((10 * d) ^ 2) ^ layers * (1 + 20 * d) + 2

theorem proposition104SizeExponent_eq (p : Proposition325Parameters) {d layers : ℕ}
    (dimensionEq : p.scaleDimension = d) (layersEq : p.L = layers) :
    p.proposition104SizeExponent = velocityTailSizeExponent d layers := by
  subst dimensionEq
  subst layersEq
  rfl

/-- **The number of lines is at most `|log ε|^{velocityTailSizeExponent d L}`** for every source
in the membership premise of FullAssemblyB (regular `F` or bounded error `F` representative at
the cap layer), once `ε ≤ e^{-(Γ+2)}`: the published raw carrier caps and their natural-cap
logarithmic bound. -/
theorem lineCount_cast_le_log_pow (p : Proposition325Parameters) {d layers Gamma : ℕ}
    (hd : 2 ≤ d) (dimensionEq : p.scaleDimension = d) (layersEq : p.L = layers)
    (GammaEq : p.Gamma = Gamma) (small : p.epsilon ≤ Real.exp (-((Gamma : ℝ) + 2)))
    (source : InitialGainMolecule) (capLayer : PositiveCumulantLayerIndex p.L)
    (member : source.ExactIsFRepresentative (p.fParameters capLayer) ∨
      source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) :
    (source.molecule.data.incidence.lineCount : ℝ) ≤
      |Real.log p.epsilon| ^ ((velocityTailSizeExponent d layers : ℕ) : ℝ) := by
  have logBound : Real.log p.epsilon ≤ -((Gamma : ℝ) + 2) := by
    have bound := Real.log_le_log p.epsilon_positive small
    rwa [Real.log_exp] at bound
  have GammaNonnegative : (0 : ℝ) ≤ Gamma := Nat.cast_nonneg Gamma
  have logNegative : Real.log p.epsilon < 0 := by linarith
  have logSmall : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon| := by
    rw [GammaEq, abs_of_neg logNegative]
    linarith
  have dimension : 1 ≤ p.scaleDimension := by omega
  have lines : source.molecule.data.incidence.lineCount ≤
      (p.fParameters capLayer).exactFLineBound := by
    rcases member with regular | error
    · exact (regular_rawBounds p capLayer source regular).1
    · exact (boundedError_rawBounds p capLayer source error).1
  have caps := (naturalCaps_logBounds p dimension logSmall capLayer).1
  rw [Real.rpow_natCast, ← proposition104SizeExponent_eq p dimensionEq layersEq]
  exact (Nat.cast_le.mpr lines).trans caps

/-- The threshold of the member-based tail absorption. -/
def memberTailThreshold (d Gamma : ℕ) (beta Bbar reserve : ℝ) (N : ℕ) : ℝ :=
  min (velocityTailThreshold d beta Bbar reserve N) (Real.exp (-((Gamma : ℝ) + 2)))

theorem memberTailThreshold_pos (d Gamma : ℕ) (beta Bbar reserve : ℝ) (N : ℕ) :
    0 < memberTailThreshold d Gamma beta Bbar reserve N :=
  lt_min (velocityTailThreshold_pos d beta Bbar reserve N) (Real.exp_pos _)

variable {d : ℕ}

/-- **The velocity tail is at most `ε^N` for every member source (p. 86).** The tail term of
FullAssemblyB for a source in its membership premise, with the line count supplied by the
membership: the cap must satisfy `velocityTailSizeExponent d L + 2 ≤ 2·Cv`, and the threshold
`memberTailThreshold d Γ β Bbar reserve N` depends only on constants fixed before `ε`. -/
theorem normalized_velocityTail_le_epsilon_pow_of_member
    (p : Proposition325Parameters) (hd : 2 ≤ d) {layers Gamma : ℕ}
    (dimensionEq : p.scaleDimension = d) (layersEq : p.L = layers) (GammaEq : p.Gamma = Gamma)
    (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (source : InitialGainMolecule) {family : Family}
    (input : QualifiedSourceInput source family d p.epsilon)
    (capLayer : PositiveCumulantLayerIndex p.L)
    (member : source.ExactIsFRepresentative (p.fParameters capLayer) ∨
      source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer))
    (Cv beta betaFull reserve Bbar : ℝ) (betaPositive : 0 < beta)
    (reservePositive : 0 < reserve) (reserveRoom : betaFull + 5 * reserve ≤ beta)
    (capRoom : (velocityTailSizeExponent d layers : ℝ) + 2 ≤ 2 * Cv) (N : ℕ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq) (BqBound : Bq ≤ Bbar)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (small : p.epsilon ≤ memberTailThreshold d Gamma beta Bbar reserve N) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        p.epsilon) *
      ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
        (coveredWeightedPlusPayload p hd two f0 finite input betaFull) state
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
      ENNReal.ofReal (p.epsilon ^ N) :=
  normalized_velocityTail_le_epsilon_pow p hd two f0 finite input Cv beta betaFull reserve
    (velocityTailSizeExponent d layers) Bbar betaPositive reservePositive reserveRoom
    (Nat.cast_nonneg _) capRoom N q ell before highest T horizon Bq BqNonnegative BqBound
    solutionBound schedule (small.trans (min_le_left _ _))
    (lineCount_cast_le_log_pow p hd dimensionEq layersEq GammaEq
      (small.trans (min_le_right _ _)) source capLayer member)

end Size

/-! ## The full assembly with the velocity tail absorbed -/

section Assembly

open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB ChoicesB OrientationsB AnglesB)
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open Section92ActualSelectedAtomsB Section92ActualWordReadbackB Section92ActualWordPairingB
open MixedFixedRootCompositionReorderWordB MixedFixedRootCompositionReorderWordGraphB
open Section92ActualCoveredWordOuterIntegralB

variable {d : ℕ}

/-- **The (9.75) word-rate assembly on the full covered payload with the velocity tail paid
(p. 86), from given word-sector bounds.** `exists_actual_word_full_assembly_of_sectorB` with its
normalized velocity tail replaced by `ε^N`. Besides the constants of the assembly, the cap `Cv`
must satisfy `velocityTailSizeExponent d L + 2 ≤ 2·Cv`, and a solution bound `Bbar` and the
target power `N` are fixed before the threshold, which is the assembly's threshold capped by
`memberTailThreshold d Γ β Bbar reserve N`. For every output the solution bound satisfies
`Bq ≤ Bbar`; the line count is supplied by the membership premise. -/
theorem exists_actual_word_full_assembly_tail_absorbed_of_sectorB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth)
    (Cv beta gamma betaFull reserve Bbar : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40)
    (reservePositive : 0 < reserve) (reserveUpper : reserve ≤ 1)
    (reserveRoom : betaFull + 5 * reserve ≤ beta)
    (capRoom : (velocityTailSizeExponent d layers : ℝ) + 2 ≤ 2 * Cv) (N : ℕ) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
          ∀ omitted : Finset source.molecule.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              source.molecule.data.layers tau omitted) ≤
              ENNReal.ofReal (((Real.sqrt gamma)⁻¹ *
                (let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
                 let A := c * (1 + 8 * (Gamma : ℝ))
                 Real.exp (64 * A ^ 3) * c) * (Delta.1 : ℝ)) ^
                source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                  ((max (max 0 Cv + 2)
                    (((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ) + 1)) *
                    ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
        ∀ (output : PerLeafCore constants input) (select : Leaf output.word → ℕ → Bool)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau →
        ∀ (q : TimeDependentDensity d) (ell : ℕ),
          ActualCoveredProposition61Before p dimension two f0 finite beta q ell →
          source.molecule.data.layers.bounds.ellHi ≤ ell →
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq → Bq ≤ Bbar →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (Csec : Leaf output.word → ℝ≥0∞), (∀ leaf, Csec leaf ≠ ⊤) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d),
            wordPairingB output leaf (select leaf) noTwo choices schedule input.presentations theta
              (Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB p dimension two
                f0 finite output leaf (select leaf) noTwo choices orientations theta beta Bq alpha
                  Cv) ≤ Csec leaf) →
          ∀ sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization,
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, coveredWeightedPlusPayload p dimension two f0 finite input betaFull state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon) ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal B * Csec leaf *
              ENNReal.ofReal
                (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                    source.molecule.data.incidence.atomCount *
                  |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                    ((Finset.univ \ selectedTerminalComponentsB
                      (outputCoSpineBCore output leaf (select leaf) noTwo).2).card : ℝ))) *
              endDyadicConstant d reserve ^ source.molecule.data.incidence.endEdges.card *
              volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
                input.tau (Finset.univ \ sourceSelectedAtomsB output leaf (select leaf) noTwo)) *
              (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
                collisionSphereMeasure d)) Set.univ +
            ENNReal.ofReal (p.epsilon ^ N) := by
  obtain ⟨epsilon0, positive, main⟩ := exists_actual_word_full_assembly_of_sectorB
    layers Gamma Delta Cv beta gamma betaFull reserve dimension betaPositive gammaPositive
      gammaUpper gammaReserve reservePositive reserveUpper reserveRoom
  refine ⟨min epsilon0 (memberTailThreshold d Gamma beta Bbar reserve N),
    lt_min positive (memberTailThreshold_pos d Gamma beta Bbar reserve N), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  obtain ⟨B, bOne, clocks, perOutput⟩ := main p dimensionEq layersEq GammaEq
    (small.trans (min_le_left _ _)) two f0 finite source family constants input capLayer member
  refine ⟨B, bOne, clocks, ?_⟩
  intro output select noTwo separated tau_same q ell before highest T horizon Bq
    BqNonnegative BqBound solutionBound Csec finiteSec sector sourceSchedule
  exact (perOutput output select noTwo separated tau_same q ell before highest T horizon Bq
    BqNonnegative solutionBound Csec finiteSec sector sourceSchedule).trans
      (add_le_add le_rfl (normalized_velocityTail_le_epsilon_pow_of_member p dimension
        dimensionEq layersEq GammaEq two f0 finite source input capLayer member Cv beta betaFull
        reserve Bbar betaPositive reservePositive reserveRoom capRoom N q ell before highest T
        horizon Bq BqNonnegative BqBound solutionBound sourceSchedule
        (small.trans (min_le_right _ _))))

/-- **The (9.75) word-rate assembly on the full covered payload with the velocity tail paid
(p. 86), from the literal extended fold.** `exists_actual_word_full_assemblyB` with its
normalized velocity tail replaced by `ε^N`, under the same additional constants and
hypotheses as `exists_actual_word_full_assembly_tail_absorbed_of_sectorB`. -/
theorem exists_actual_word_full_assembly_tail_absorbedB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth)
    (Cv beta gamma betaFull reserve Bbar : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40)
    (reservePositive : 0 < reserve) (reserveUpper : reserve ≤ 1)
    (reserveRoom : betaFull + 5 * reserve ≤ beta)
    (capRoom : (velocityTailSizeExponent d layers : ℝ) + 2 ≤ 2 * Cv) (N : ℕ) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
          ∀ omitted : Finset source.molecule.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              source.molecule.data.layers tau omitted) ≤
              ENNReal.ofReal (((Real.sqrt gamma)⁻¹ *
                (let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
                 let A := c * (1 + 8 * (Gamma : ℝ))
                 Real.exp (64 * A ^ 3) * c) * (Delta.1 : ℝ)) ^
                source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                  ((max (max 0 Cv + 2)
                    (((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ) + 1)) *
                    ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
        ∀ (output : PerLeafCore constants input) (select : Leaf output.word → ℕ → Bool)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau → p.tau.1 ≤ Delta.1 →
        ∀ (q : TimeDependentDensity d) (ell : ℕ),
          ActualCoveredProposition61Before p dimension two f0 finite beta q ell →
          source.molecule.data.layers.bounds.ellHi ≤ ell →
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq → Bq ≤ Bbar →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∃ Cf : Leaf output.word → ℝ≥0∞, (∀ leaf, Cf leaf ≠ ⊤) ∧
          ∀ sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization,
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, coveredWeightedPlusPayload p dimension two f0 finite input betaFull state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon) ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal B * Cf leaf *
              ENNReal.ofReal
                (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                    source.molecule.data.incidence.atomCount *
                  |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                    ((Finset.univ \ selectedTerminalComponentsB
                      (outputCoSpineBCore output leaf (select leaf) noTwo).2).card : ℝ))) *
              endDyadicConstant d reserve ^ source.molecule.data.incidence.endEdges.card *
              volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
                input.tau (Finset.univ \ sourceSelectedAtomsB output leaf (select leaf) noTwo)) *
              (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
                collisionSphereMeasure d)) Set.univ +
            ENNReal.ofReal (p.epsilon ^ N) := by
  obtain ⟨epsilon0, positive, main⟩ := exists_actual_word_full_assemblyB
    layers Gamma Delta Cv beta gamma betaFull reserve dimension betaPositive gammaPositive
      gammaUpper gammaReserve reservePositive reserveUpper reserveRoom
  refine ⟨min epsilon0 (memberTailThreshold d Gamma beta Bbar reserve N),
    lt_min positive (memberTailThreshold_pos d Gamma beta Bbar reserve N), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  obtain ⟨B, bOne, clocks, perOutput⟩ := main p dimensionEq layersEq GammaEq
    (small.trans (min_le_left _ _)) two f0 finite source family constants input capLayer member
  refine ⟨B, bOne, clocks, ?_⟩
  intro output select noTwo separated tau_same tauRange q ell before highest T horizon Bq
    BqNonnegative BqBound solutionBound
  obtain ⟨Cf, finiteCf, capped⟩ := perOutput output select noTwo separated tau_same tauRange
    q ell before highest T horizon Bq BqNonnegative solutionBound
  refine ⟨Cf, finiteCf, fun sourceSchedule => (capped sourceSchedule).trans ?_⟩
  exact add_le_add le_rfl (normalized_velocityTail_le_epsilon_pow_of_member p dimension
    dimensionEq layersEq GammaEq two f0 finite source input capLayer member Cv beta betaFull
    reserve Bbar betaPositive reservePositive reserveRoom capRoom N q ell before highest T
    horizon Bq BqNonnegative BqBound solutionBound sourceSchedule
    (small.trans (min_le_right _ _)))

end Assembly

end

end Boltzmann.Estimates.Section92ActualCoveredWordVelocityTailB
