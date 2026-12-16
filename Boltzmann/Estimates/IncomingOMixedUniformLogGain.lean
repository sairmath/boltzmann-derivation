module

public import Boltzmann.Molecule.Definition93IncomingOMixedSignedCasesGain
public import Boltzmann.Molecule.Definition93IncomingOMixedFiberReadback
public import Boltzmann.Estimates.IncomingOMixedUniformLogCoefficient

/-!
# Original incoming mixed native-source uniform logarithmic gain



Locked arXiv:2408.07818v3, Proposition 9.3(1), complete printed pages
78--79 and the fixed-constant convention on printed page 14.

The ORIGINAL fixed labels F.top0/G.bottom1, either F bottom bond slot,
F=C/G=O, signed original clocks and complete real Q remain unchanged.
The source is the explicit native free-phase volume bound to the actual
backward raw kernel, not a retained-TOP source with changed fixed flags.
The signed-cases theorem first establishes genuine Q integrability there.

Only when the signed source integral is nonzero, the measurable lower
bind identity and the integral-norm inequality give a nonzero absolute
density. The existing every-input mixed readback then obtains BOTH fixed
endpoint speed bounds from ONE same Q-support state. No outer null set
is restricted to a fiber. The exact slot-dependent numerical comparison
supplies coefficient one at ((d+1)*max(0,Cstar)+3).

The explicit d/original-upper-layer/tau-only threshold precedes upsilon,
the arbitrary original fixed tuple, the real exponent Cstar and Q.
Pointwise abs(Q)<=1, original all-edge speed support, original D and the
distinct-layer OR literal (9.22) condition stay explicit. No endpoint-speed,
source-law, profile-measurability, contact, L1 or ambient-essential-input
premise is introduced. No physical conditional-fiber, unrestricted Delta,
orientation reduction or full P9.3 conclusion is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedUniformLogGain

open Classical MeasureTheory
open IncomingOMixedTopChart IncomingOMixedFixedPairVolume RegularJointBackwardAssembly
open scoped ENNReal

noncomputable section

/-- The paper's distinct-layer OR original9.22 condition yields a uniform
pointwise logarithmic bound and actual raw-source integrability, with no
supplied fixed-speed or L1 premise and unchanged original fixed flags. -/
theorem integrable_and_abs_normalizedIntegral_le_original_cases_log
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
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ 1)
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
    let topChart := originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let fixedPair := (fixedPairChart data wellFormed F G presentations fixed_shape d) fixed
    let source := (volume : Measure (PhasePoint d)).bind (fun free : PhasePoint d =>
      backwardRegularStateKernel schedule wellFormed.linePathWellFormed presentations epsilon
        (topChart.symm (fixedPair.1, (free, fixedPair.2))))
    Integrable Q source ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ state, Q state ∂source| ≤
        epsilon ^ upsilon * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3) := by
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let fixedPair := (fixedPairChart data wellFormed F G presentations fixed_shape d) fixed
  let backward := backwardRegularStateKernel (d := d) schedule
    wellFormed.linePathWellFormed presentations epsilon
  let topInput := fun free : PhasePoint d =>
    topChart.symm (fixedPair.1, (free, fixedPair.2))
  let source := (volume : Measure (PhasePoint d)).bind
    (fun free : PhasePoint d => backward (topInput free))
  let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
  let kappa : ℝ := 2 * max 1 T
  let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
  let q : ℝ := 1 + 1 / Real.log 2
  let D₀ : ℝ := (d : ℝ) * 2 * (2 : ℝ) ^ (d - 1)
  let K_C : ℝ :=
    (2 : ℝ) ^ (d + 1) *
      (D₀ * (tau.1 : ℝ) + 2 * kappa * sigma.toReal +
        32 * D₀ * kappa * q ^ 2 + 8 * D₀ * (tau.1 : ℝ) * q) +
    D₀ * (tau.1 : ℝ) * (2 : ℝ) ^ (d + 1) * (1 + 16 * q) +
    (3 + T) * (tau.1 : ℝ) * sigma.toReal * (2 : ℝ) ^ d +
    4 * (tau.1 : ℝ) * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
  let Ktotal : ℝ := K_C + sigma.toReal * (2 : ℝ) ^ (d + 1)
  change epsilon ≤ Real.exp (-(max 1 Ktotal)) at hsmall
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 Ktotal))))
  let R := |Real.log epsilon| ^ Cstar
  have hR : 0 ≤ R := Real.rpow_nonneg (abs_nonneg _) Cstar
  have gain := IncomingOMixedSignedCasesGain.integrable_and_abs_normalizedIntegral_le_original_cases
    data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hC hO hd he heOne
    upsilon ⟨hupsilon.1, hupsilon.2.le⟩ tau fixed Q hQ 1 R hR bound
    (fun state nonzero => by
      obtain ⟨speeds, domain⟩ := support state nonzero
      exact ⟨domain, speeds _, speeds _⟩) cases
  change Integrable Q source ∧
    |definition73AssociatedEpsilonFactor d data.incidence epsilon *
      ∫ state, Q state ∂source| ≤ _
  refine ⟨gain.1, ?_⟩
  by_cases zero : (∫ state, Q state ∂source) = 0
  · rw [zero, mul_zero, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg he.le upsilon)
      (Real.rpow_nonneg (abs_nonneg _) _)
  · have hCoordinates : Measurable (fun free : PhasePoint d =>
        (fixedPair.1, (free, fixedPair.2))) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have hTopInput := topChart.symm.measurable.comp hCoordinates
    change Measurable topInput at hTopInput
    have hKernelInput := backward.measurable.comp hTopInput
    have lower_eq : (∫⁻ state, ENNReal.ofReal |Q state| ∂source) =
        ∫⁻ free : PhasePoint d, ∫⁻ state, ENNReal.ofReal |Q state|
          ∂backward (topInput free) ∂(volume : Measure (PhasePoint d)) :=
      Measure.lintegral_bind hKernelInput.aemeasurable hQ.abs.ennreal_ofReal.aemeasurable
    have densityNonzero :
        (∫⁻ free : PhasePoint d, ∫⁻ state, ENNReal.ofReal |Q state|
          ∂backward (topInput free) ∂(volume : Measure (PhasePoint d))) ≠ 0 := by
      intro densityZero
      have absoluteZero : (∫⁻ state, ENNReal.ofReal |Q state| ∂source) = 0 :=
        lower_eq.trans densityZero
      have abs_le_zero : |∫ state, Q state ∂source| ≤ 0 := by
        simpa only [Real.norm_eq_abs, absoluteZero, ENNReal.toReal_zero] using
          (norm_integral_le_lintegral_norm (μ := source) Q)
      exact zero (abs_eq_zero.mp (le_antisymm abs_le_zero (abs_nonneg _)))
    have endpoints :=
      IncomingOMixedFiberReadback.fixed_endpoint_speeds_of_density_ne_zero
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        secondBond fixed_shape noEmpty schedule hO he fixed
        (fun state => ENNReal.ofReal |Q state|) R
        (fun state nonzero => by
          have qNonzero : Q state ≠ 0 := by
            intro qZero
            exact nonzero (by simp only [qZero, abs_zero, ENNReal.ofReal_zero])
          exact ⟨(support state qNonzero).1 _, (support state qNonzero).1 _⟩)
        densityNonzero
    have firstSpeed : ‖fixedPair.1.2‖ ≤ R := endpoints.1
    have lastSpeed : ‖fixedPair.2.2‖ ≤ R := endpoints.2
    have coefficient :=
      HardSphere.IncomingOMixedUniformLogCoefficient.incoming_mixed_coefficient_toReal_le_log
        hd he data.layers.bounds.ellHi (tau.1 : ℝ) (NNReal.coe_nonneg tau.1)
        hsmall slot upsilon hupsilon Cstar fixedPair.1 fixedPair.2 firstSpeed lastSpeed
    exact gain.2.2.trans coefficient

end

end Boltzmann.Molecule.IncomingOMixedUniformLogGain
