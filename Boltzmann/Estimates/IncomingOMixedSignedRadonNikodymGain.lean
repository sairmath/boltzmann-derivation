module

public import Boltzmann.Molecule.Definition93IncomingOMixedBoundaryDensity
public import Boltzmann.Estimates.IncomingOMixedScaledUniformLogGain
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Original incoming mixed signed boundary RN logarithmic gain



Locked arXiv:2408.07818v3, Definition7.3(4), printed64--65 and
Proposition9.3(1), complete printed78--79; fixed constants printed14.

The original fixed labels remain F.top0/G.bottom1, with F=C/G=O and
either F bottom bond slot. Positive and negative weighted ORIGINAL
ALL-fixed marginals define the signed RN function independently of the
native free-phase/backward source used to estimate it. The complete
original Q, signed clocks, support and epsilon factor are unchanged.

The actual mixed boundary-density theorem identifies both nonnegative
RN derivatives native-volume AE. Measurability of the literal original
top-coordinate assembly gives the exact lower-integral bind identity.
The finite-B logarithmic gain supplies genuine Q integrability on that
bind source BEFORE the positive/negative signed decomposition. Thus the
signed RN function agrees AE with the normalized actual bind functional
and has output essential bound B*epsilon^upsilon*|log epsilon|^(p+3).

No global boundary L1, finite marginal mass, source-law, fixed-speed or
every-physical-fiber premise is added. The threshold precedes upsilon,
the arbitrary real exponent Cstar, Q and B. Input boundedness remains
pointwise; no ambient essential-input restriction to singular fibers,
physical Delta identity or full P9.3/Section6 closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedSignedRadonNikodymGain

open Classical MeasureTheory
open IncomingOMixedTopChart IncomingOMixedFixedPairVolume RegularJointBackwardAssembly
open IncomingOMixedBoundaryDensity
open scoped ENNReal

noncomputable section

/-- The independently defined original signed ALL-fixed RN function agrees
native-volume AE with the actual mixed bind functional and obeys its output
essential logarithmic bound, without a global boundary integrability premise. -/
theorem measurable_ae_eq_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot slot = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C) (hO : data.incidence.atomKind G = .O)
    (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (hsmall :
      let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
      let kappa : ℝ := 2 * max 1 T
      let q : ℝ := 1 + 1 / Real.log 2
      let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
      let D₀ : ℝ := (d : ℝ) * 2 * (2 : ℝ) ^ (d - 1)
      let K_C : ℝ :=
        (2 : ℝ) ^ (d + 1) *
          (D₀ * (tau.1 : ℝ) + 2 * kappa * sigma.toReal +
            32 * D₀ * kappa * q ^ 2 + 8 * D₀ * (tau.1 : ℝ) * q) +
        D₀ * (tau.1 : ℝ) * (2 : ℝ) ^ (d + 1) * (1 + 16 * q) +
        (3 + T) * (tau.1 : ℝ) * sigma.toReal * (2 : ℝ) ^ d +
        4 * (tau.1 : ℝ) * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
      let Ktotal : ℝ := K_C +
        (HardSphere.collisionSphereMeasure d Set.univ).toReal * (2 : ℝ) ^ (d + 1)
      epsilon ≤ Real.exp (-(max 1 Ktotal)))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (cases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      (∀ state, Q state ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
            max ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
                (state.1 ((presentations G).bottomEdgeAtSlot 1)).1‖
              ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
                (state.1 ((presentations G).bottomEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |state.2 F - state.2 G|))) :
    let originalSource := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let boundaryVolume : Measure (Definition73FixedPhaseConfiguration d data.incidence) := volume
    let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence state.1
    let positiveMarginal :=
      (originalSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
    let negativeMarginal :=
      (originalSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let RQ := fun originalFixed => factor *
      ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
        (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal)
    let topChart := originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
    let source := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
      (volume : Measure (PhasePoint d)).bind (fun free : PhasePoint d =>
        backwardRegularStateKernel schedule wellFormed.linePathWellFormed presentations epsilon
          (topChart.symm ((fixedChart originalFixed).1, (free, (fixedChart originalFixed).2))))
    let J := fun originalFixed => factor * ∫ state, Q state ∂source originalFixed
    Measurable RQ ∧ RQ =ᵐ[boundaryVolume] J ∧
      eLpNorm RQ ∞ boundaryVolume ≤
        ENNReal.ofReal (B * epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) := by
  let Original := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let originalSource := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let boundaryVolume : Measure Boundary := volume
  let reader := fun state : Original => definition73RestrictFixedPhase d data.incidence state.1
  let positiveMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
  let negativeMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let RQ := fun originalFixed : Boundary => factor *
    ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
      (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal)
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
  let backward := backwardRegularStateKernel (d := d) schedule
    wellFormed.linePathWellFormed presentations epsilon
  let topInput := fun (originalFixed : Boundary) (free : PhasePoint d) =>
    topChart.symm ((fixedChart originalFixed).1, (free, (fixedChart originalFixed).2))
  let source := fun originalFixed : Boundary =>
    (volume : Measure (PhasePoint d)).bind (fun free : PhasePoint d =>
      backward (topInput originalFixed free))
  let density := fun (test : Original → ℝ≥0∞) (originalFixed : Boundary) =>
    ∫⁻ free : PhasePoint d, ∫⁻ state, test state
      ∂backward (topInput originalFixed free) ∂(volume : Measure (PhasePoint d))
  let J := fun originalFixed : Boundary => factor * ∫ state, Q state ∂source originalFixed
  let gainConstant := B * epsilon ^ upsilon *
    |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)
  change Measurable RQ ∧ RQ =ᵐ[boundaryVolume] J ∧
    eLpNorm RQ ∞ boundaryVolume ≤ ENNReal.ofReal gainConstant
  have gain (originalFixed : Boundary) : Integrable Q (source originalFixed) ∧
      |factor * ∫ state, Q state ∂source originalFixed| ≤ gainConstant := by
    exact IncomingOMixedScaledUniformLogGain.integrable_and_abs_normalizedIntegral_le_scaled_original_cases_log
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hC hO hd he tau hsmall
      upsilon hupsilon originalFixed Cstar Q hQ B hB bound support cases
  have lower_eq (originalFixed : Boundary) (test : Original → ℝ≥0∞)
      (meas : Measurable test) :
      (∫⁻ state, test state ∂source originalFixed) = density test originalFixed := by
    have hCoordinates : Measurable (fun free : PhasePoint d =>
        ((fixedChart originalFixed).1, (free, (fixedChart originalFixed).2))) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have hTopInput := topChart.symm.measurable.comp hCoordinates
    change Measurable (topInput originalFixed) at hTopInput
    have hKernelInput := backward.measurable.comp hTopInput
    exact Measure.lintegral_bind hKernelInput.aemeasurable meas.aemeasurable
  have hdPositive : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
  have positiveIdentification :=
    (measurable_map_withDensity_and_rnDeriv_eq_backward_density
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      secondBond fixed_shape noEmpty schedule hO hdPositive he
      (ENNReal.measurable_ofReal.comp hQ)).2.2
  have negativeIdentification :=
    (measurable_map_withDensity_and_rnDeriv_eq_backward_density
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      secondBond fixed_shape noEmpty schedule hO hdPositive he
      (ENNReal.measurable_ofReal.comp hQ.neg)).2.2
  change positiveMarginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume]
    density (fun state => ENNReal.ofReal (Q state)) at positiveIdentification
  change negativeMarginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume]
    density (fun state => ENNReal.ofReal (-Q state)) at negativeIdentification
  have measurableRQ : Measurable RQ :=
    measurable_const.mul
      ((ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv positiveMarginal boundaryVolume)).sub
        (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv negativeMarginal boundaryVolume)))
  have actualEquality : RQ =ᵐ[boundaryVolume] J := by
    filter_upwards [positiveIdentification, negativeIdentification] with originalFixed hpos hneg
    change factor *
      ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
        (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal) =
      factor * ∫ state, Q state ∂source originalFixed
    rw [hpos, hneg]
    rw [← lower_eq originalFixed (fun state => ENNReal.ofReal (Q state))
      (ENNReal.measurable_ofReal.comp hQ),
      ← lower_eq originalFixed (fun state => ENNReal.ofReal (-Q state))
        (ENNReal.measurable_ofReal.comp hQ.neg)]
    exact congrArg (fun value : ℝ => factor * value)
      (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (gain originalFixed).1).symm
  refine ⟨measurableRQ, actualEquality, ?_⟩
  rw [eLpNorm_exponent_top measurableRQ.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [actualEquality] with originalFixed equality
  rw [equality]
  simpa only [J, Real.norm_eq_abs] using (gain originalFixed).2

end

end Boltzmann.Molecule.IncomingOMixedSignedRadonNikodymGain
