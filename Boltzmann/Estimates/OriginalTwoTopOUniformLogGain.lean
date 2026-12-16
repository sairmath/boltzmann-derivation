module

public import Boltzmann.Molecule.Definition93OriginalTwoTopOSignedCasesGain
public import Boltzmann.Estimates.OriginalTwoTopOUniformLogCoefficient
public import Boltzmann.Molecule.Definition93OriginalTwoTopFixedSpeedReadback

/-!
# Original two-top O actual-source uniform logarithmic gain

Locked arXiv:2408.07818v3, Proposition 9.3(1),
complete printed pages 78--79 and the fixed-constant convention on page 14.

The literal original fixed labels F.top0/G.top1 and bond F.bottom1=G.top0
are unchanged. F is O and G may have either kind. The original-cases
source estimate first proves actual raw-source integrability. In the
nonzero signed-integral branch, one original support state with the actual
fixed-top readback bounds both supplied endpoint velocities. The exact O
coefficient comparison then yields exponent (d+1)*max(0,Cstar)+2.

The threshold depends only on d, the original layer ceiling and tau, and
precedes upsilon, fixed phases, Cstar and Q. The original epsilon factor,
time domain and SAME real Q are retained without reflection or fixed-flag
retagging. Pointwise abs(Q)<=1 is required, not an ambient essential-norm
trace. No supplied fixed-speed, L1, contact or source correspondence
premise is added. This is not a physical Delta identification, arbitrary
orientation transfer or a closure of Proposition 9.3 or Section 6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopOUniformLogGain

open Classical MeasureTheory
open RetainedFixedTopDisintegration OriginalTwoTopFixedPairVolume
open scoped ENNReal

noncomputable section

/-- Either distinct original layers or the original (9.22) support gives
actual raw-source L1 and a coefficient-one logarithmic gain for F=O,
with the original fixed flags, signed clocks and normalization. -/
theorem integrable_and_abs_normalizedIntegral_le_original_cases_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O) (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (hsmall :
      let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
      let kappa : ℝ := 2 * max 1 T
      let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
      let q : ℝ := 1 + 1 / Real.log 2
      let Kbox : ℝ := sigma.toReal *
        ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * (tau.1 : ℝ)) +
          4 * (tau.1 : ℝ) * (16 : ℝ) ^ (d - 1) +
          (tau.1 : ℝ) * (3 + T) * (2 * (3 + T)) ^ d)
      let Ktransverse : ℝ :=
        4 * (tau.1 : ℝ) * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
      let KshortBox : ℝ := sigma.toReal * (2 : ℝ) ^ (d + 1)
      epsilon ≤ Real.exp (-(max 1 (Kbox + Ktransverse + KshortBox))))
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
        epsilon ^ upsilon * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2) := by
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
  let Kbox : ℝ := sigma.toReal *
    ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * (tau.1 : ℝ)) +
      4 * (tau.1 : ℝ) * (16 : ℝ) ^ (d - 1) +
      (tau.1 : ℝ) * (3 + T) * (2 * (3 + T)) ^ d)
  let Ktransverse : ℝ :=
    4 * (tau.1 : ℝ) * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
  let KshortBox : ℝ := sigma.toReal * (2 : ℝ) ^ (d + 1)
  let Ktotal : ℝ := Kbox + Ktransverse + KshortBox
  change epsilon ≤ Real.exp (-(max 1 Ktotal)) at hsmall
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 Ktotal))))
  let R := |Real.log epsilon| ^ Cstar
  let mu := retainedFixedTopKernel schedule
    wellFormed.linePathWellFormed presentations epsilon fixed
  have hR : 0 ≤ R := Real.rpow_nonneg (abs_nonneg _) Cstar
  have gain := OriginalTwoTopOSignedCasesGain.integrable_and_abs_normalizedIntegral_le_original_cases
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hO hd he heOne
    upsilon ⟨hupsilon.1, hupsilon.2.le⟩ tau fixed Q hQ 1 R zero_le_one hR bound
    (fun state nonzero => by
      obtain ⟨speeds, domain⟩ := support state nonzero
      exact ⟨domain, speeds _⟩) cases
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
      HardSphere.OriginalTwoTopOUniformLogCoefficient.original_two_top_O_coefficient_toReal_le_log
        hd he data.layers.bounds.ellHi (tau.1 : ℝ) (NNReal.coe_nonneg tau.1)
        hsmall upsilon Cstar (fixed fixedF) (fixed fixedG) firstSpeed lastSpeed
    exact gain.2.trans coefficient

end

end Boltzmann.Molecule.OriginalTwoTopOUniformLogGain
