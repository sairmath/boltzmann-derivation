module

public import Boltzmann.Molecule.Definition93OriginalTwoTopSerialSignedCasesGain
public import Boltzmann.Molecule.Definition93OriginalTwoTopFixedSpeedReadback
public import Boltzmann.Estimates.OriginalTwoTopSerialUniformLogCoefficient

/-!
# Original serial two-top actual-source uniform logarithmic gain



Locked arXiv:2408.07818v3, Proposition 9.3(1), complete printed
pages 78--79 and the fixed-constant convention on printed page 14.

The ORIGINAL fixed labels F.top0/G.top1, serial bond F.bottom0=G.top0,
signed original clocks and complete real Q are unchanged. F is C and G
may have either kind. The original-cases theorem first establishes raw
retained-top-source L1. Only when the actual real integral is nonzero,
its simultaneous fixed-top AE readback and original all-edge Q-support
bound BOTH supplied fixed velocities on one same support state.

The purely numerical serial coefficient theorem then gives coefficient
one with exponent (d+1)*max(0,Cstar)+3. Its explicit threshold depends
only on d, the ORIGINAL upper layer and tau, before upsilon, the arbitrary
real support exponent Cstar, fixed phases and Q. The original epsilon
factor is retained, and the zero-integral case uses only nonnegativity.

Pointwise abs(Q)<=1, original time D and the paper's distinct-layer OR
literal (9.22) alternatives are explicit. No supplied endpoint speed,
L1, source law, ambient-AE trace or global time reversal is added. This
is neither an unrestricted Delta identity nor full Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopSerialUniformLogGain

open Classical MeasureTheory
open RetainedFixedTopDisintegration OriginalTwoTopFixedPairVolume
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
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C) (hd : 2 ≤ d)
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
    (fixed : FixedTopPhase d data.incidence) (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ 1)
    (support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (cases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      (∀ state, Q state ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
            max ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
                (state.1 ((presentations G).topEdgeAtSlot 1)).1‖
              ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
                (state.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |state.2 F - state.2 G|))) :
    Integrable Q (retainedFixedTopKernel schedule
      wellFormed.linePathWellFormed presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule
          wellFormed.linePathWellFormed presentations epsilon fixed| ≤
        epsilon ^ upsilon * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3) := by
  let fixedF : FixedTopEdge data.incidence :=
    ⟨⟨(presentations F).topEdgeAtSlot 0,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot 1,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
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
  let mu := retainedFixedTopKernel schedule
    wellFormed.linePathWellFormed presentations epsilon fixed
  have hR : 0 ≤ R := Real.rpow_nonneg (abs_nonneg _) Cstar
  have gain := OriginalTwoTopSerialSignedCasesGain.integrable_and_abs_normalizedIntegral_le_original_cases
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hC hd he heOne
    upsilon ⟨hupsilon.1, hupsilon.2.le⟩ tau fixed Q hQ 1 R zero_le_one hR bound
    (fun state nonzero => by
      obtain ⟨speeds, domain⟩ := support state nonzero
      exact ⟨domain, speeds _, speeds _⟩) cases
  refine ⟨gain.1, ?_⟩
  by_cases zero : (∫ state, Q state ∂mu) = 0
  · change |definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ state, Q state ∂mu| ≤ _
    rw [zero, mul_zero, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg he.le upsilon)
      (Real.rpow_nonneg (abs_nonneg _) _)
  · have endpoints := OriginalTwoTopFixedSpeedReadback.fixed_top_endpoint_speeds_of_integral_ne_zero
      data wellFormed F G presentations fixed_shape schedule epsilon fixed Q R
      (fun state nonzero => ⟨(support state nonzero).1 _, (support state nonzero).1 _⟩) zero
    have firstSpeed : ‖(fixed fixedF).2‖ ≤ R := endpoints.1
    have lastSpeed : ‖(fixed fixedG).2‖ ≤ R := endpoints.2
    have coefficient :=
      HardSphere.OriginalTwoTopSerialUniformLogCoefficient.original_two_top_serial_coefficient_toReal_le_log
        hd he data.layers.bounds.ellHi (tau.1 : ℝ) (NNReal.coe_nonneg tau.1)
        hsmall upsilon hupsilon Cstar (fixed fixedF) (fixed fixedG) firstSpeed lastSpeed
    exact gain.2.trans coefficient

end

end Boltzmann.Molecule.OriginalTwoTopSerialUniformLogGain
