module

public import Boltzmann.Molecule.Definition93OutgoingOriginalBoundaryDensity
public import Boltzmann.Estimates.OutgoingOriginalOFunctionalBound
public import Boltzmann.Estimates.OutgoingOriginalCFunctionalBound

/-!
# Signed original all-bottom boundary RN logarithmic gains



Locked arXiv:2408.07818v3, Definition 7.3, printed 64--65, and the
complete Proposition 9.3(1) proof, printed 78--79.

The original fixed labels are F.bottom0/G.bottom1. The independently
defined signed RN function uses the positive and negative Q-weighted
ORIGINAL scheduled-joint marginals and native ALL-fixed volume. The
proved nonnegative boundary-density law identifies each RN derivative
with the actual retained-bottom lower integral at fixedBottomChart.

The existing bounded-either gains first supply genuine Q integrability
on every actual retained-bottom fiber. Only then is the Bochner integral
identified with the difference of the two lower integrals. The existing
O/C functional bounds transfer through this native-volume AE equality.
The original Q, signed clocks, D, epsilon factor, thresholds and powers
p+2 (O) / p+3 (C) are unchanged; G's kind is arbitrary.

There is no input L1, source-law, endpoint-speed, global boundary L1,
finite marginal mass or ambient essential-input restriction premise.
This is the original regular-source RN output, not an identification of
every physical conditional fiber or unrestricted Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalSignedRadonNikodymGain

open Classical MeasureTheory
open RetainedFixedBottomDisintegration OutgoingOriginalFixedBottomVolume
open OutgoingOriginalBoundaryDensity
open scoped ENNReal

noncomputable section

private theorem measurable_and_ae_eq_retainedBottom_integral
    {d : ℕ} (data : MoleculeData) (F G : data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q)
    (integrable : ∀ originalFixed : Definition73FixedPhaseConfiguration d data.incidence,
      Integrable Q (retainedFixedBottomKernel schedule presentations epsilon
        (fixedBottomChart data F G presentations fixed_shape d originalFixed))) :
    let originalSource := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let boundaryVolume : Measure (Definition73FixedPhaseConfiguration d data.incidence) := volume
    let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence state.1
    let positiveMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
    let negativeMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let RQ := fun originalFixed => factor *
      ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
        (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal)
    let chart := fixedBottomChart data F G presentations fixed_shape d
    let J := fun originalFixed => factor * ∫ state, Q state
      ∂retainedFixedBottomKernel schedule presentations epsilon (chart originalFixed)
    Measurable RQ ∧ RQ =ᵐ[boundaryVolume] J := by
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
  let chart := fixedBottomChart data F G presentations fixed_shape d
  let source := fun originalFixed : Boundary =>
    retainedFixedBottomKernel schedule presentations epsilon (chart originalFixed)
  let density := fun (test : Original → ℝ≥0∞) (originalFixed : Boundary) =>
    ∫⁻ state, test state ∂source originalFixed
  let J := fun originalFixed : Boundary => factor * ∫ state, Q state ∂source originalFixed
  change Measurable RQ ∧ RQ =ᵐ[boundaryVolume] J
  have positiveIdentification :=
    (measurable_map_withDensity_and_rnDeriv_eq_retainedBottom_density
      data F G presentations fixed_shape schedule hpath epsilon
      (ENNReal.measurable_ofReal.comp hQ)).2.2
  have negativeIdentification :=
    (measurable_map_withDensity_and_rnDeriv_eq_retainedBottom_density
      data F G presentations fixed_shape schedule hpath epsilon
      (ENNReal.measurable_ofReal.comp hQ.neg)).2.2
  have positiveNative : positiveMarginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume]
      density (fun state => ENNReal.ofReal (Q state)) := by
    convert positiveIdentification using 1 <;> congr!
  have negativeNative : negativeMarginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume]
      density (fun state => ENNReal.ofReal (-Q state)) := by
    convert negativeIdentification using 1 <;> congr!
  have measurableRQ : Measurable RQ :=
    measurable_const.mul
      ((ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv positiveMarginal boundaryVolume)).sub
        (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv negativeMarginal boundaryVolume)))
  refine ⟨measurableRQ, ?_⟩
  filter_upwards [positiveNative, negativeNative] with originalFixed hpos hneg
  change factor *
    ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
      (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal) =
    factor * ∫ state, Q state ∂source originalFixed
  rw [hpos, hneg]
  exact congrArg (fun value : ℝ => factor * value)
    (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable originalFixed)).symm

/-- The original all-bottom O signed RN function agrees native-volume AE
with the actual retained-bottom functional and has the unchanged p+2 gain. -/
theorem measurable_ae_eq_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_O_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (hsmall :
      let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
      let kappa : ℝ := 2 * max 1 T
      let q : ℝ := 1 + 1 / Real.log 2
      let Kbox : ℝ := (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * (tau.1 : ℝ)) +
          4 * (tau.1 : ℝ) * (16 : ℝ) ^ (d - 1) +
          (tau.1 : ℝ) * (3 + T) * (2 * (3 + T)) ^ d)
      let Ktotal : ℝ := Kbox +
        (HardSphere.collisionSphereMeasure d Set.univ).toReal * (2 : ℝ) ^ (d + 1)
      epsilon ≤ Real.exp (-(max 1 Ktotal)))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (paperCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      ∀ originalState, Q originalState ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
          max ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
              (originalState.1 ((presentations G).bottomEdgeAtSlot 1)).1‖
            ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
              (originalState.1 ((presentations G).bottomEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G|)) :
    let originalSource := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let boundaryVolume : Measure (Definition73FixedPhaseConfiguration d data.incidence) := volume
    let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence state.1
    let positiveMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
    let negativeMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let RQ := fun originalFixed => factor *
      ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
        (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal)
    let chart := fixedBottomChart data F G presentations fixed_shape d
    let J := fun originalFixed => factor * ∫ state, Q state
      ∂retainedFixedBottomKernel schedule presentations epsilon (chart originalFixed)
    Measurable RQ ∧ RQ =ᵐ[boundaryVolume] J ∧
      eLpNorm RQ ∞ boundaryVolume ≤
        ENNReal.ofReal (B * epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)) := by
  let chart := fixedBottomChart data F G presentations fixed_shape d
  have fiberIntegrable (originalFixed : Definition73FixedPhaseConfiguration d data.incidence) :
      Integrable Q (retainedFixedBottomKernel schedule presentations epsilon (chart originalFixed)) :=
    (OutgoingOriginalOBoundedEitherGain.integrable_and_abs_normalizedIntegral_le_original_bounded_either_O_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hO hd2 he tau hsmall upsilon hupsilon
      (chart originalFixed) Cstar Q hQ B hB bound support paperCases).1
  have identification := measurable_and_ae_eq_retainedBottom_integral
    data F G presentations fixed_shape schedule wellFormed.linePathWellFormed epsilon Q hQ
    fiberIntegrable
  have functional :=
    OutgoingOriginalOFunctionalBound.measurable_and_eLpNorm_top_normalizedIntegral_le_bounded_either_O_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hO hd2 he tau hsmall upsilon hupsilon
      Cstar Q hQ B hB bound support paperCases
  exact ⟨identification.1, identification.2,
    (eLpNorm_congr_ae (p := ∞) identification.2).trans_le functional.2⟩

/-- The original all-bottom C signed RN function agrees native-volume AE
with the actual retained-bottom functional and has the unchanged p+3 gain. -/
theorem measurable_ae_eq_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_C_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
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
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (paperCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      ∀ originalState, Q originalState ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
          max ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
              (originalState.1 ((presentations G).bottomEdgeAtSlot 1)).1‖
            ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
              (originalState.1 ((presentations G).bottomEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G|)) :
    let originalSource := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let boundaryVolume : Measure (Definition73FixedPhaseConfiguration d data.incidence) := volume
    let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence state.1
    let positiveMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
    let negativeMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let RQ := fun originalFixed => factor *
      ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
        (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal)
    let chart := fixedBottomChart data F G presentations fixed_shape d
    let J := fun originalFixed => factor * ∫ state, Q state
      ∂retainedFixedBottomKernel schedule presentations epsilon (chart originalFixed)
    Measurable RQ ∧ RQ =ᵐ[boundaryVolume] J ∧
      eLpNorm RQ ∞ boundaryVolume ≤
        ENNReal.ofReal (B * epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) := by
  let chart := fixedBottomChart data F G presentations fixed_shape d
  have fiberIntegrable (originalFixed : Definition73FixedPhaseConfiguration d data.incidence) :
      Integrable Q (retainedFixedBottomKernel schedule presentations epsilon (chart originalFixed)) :=
    (OutgoingOriginalCBoundedEitherGain.integrable_and_abs_normalizedIntegral_le_bounded_either_case_C_log
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hC hd2 he tau hsmall upsilon hupsilon
      (chart originalFixed) Cstar Q hQ B hB bound support paperCases).1
  have identification := measurable_and_ae_eq_retainedBottom_integral
    data F G presentations fixed_shape schedule wellFormed.linePathWellFormed epsilon Q hQ
    fiberIntegrable
  have functional :=
    OutgoingOriginalCFunctionalBound.measurable_and_eLpNorm_top_normalizedIntegral_le_bounded_either_C_log
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hC hd2 he tau hsmall upsilon hupsilon
      Cstar Q hQ B hB bound support paperCases
  exact ⟨identification.1, identification.2,
    (eLpNorm_congr_ae (p := ∞) identification.2).trans_le functional.2⟩

end

end Boltzmann.Molecule.OutgoingOriginalSignedRadonNikodymGain
