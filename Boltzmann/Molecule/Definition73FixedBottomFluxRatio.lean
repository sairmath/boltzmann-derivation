module

public import Boltzmann.Molecule.Definition73FixedBottomFluxProducts

/-!
# The actual off-contact printed-flux/Jacobian ratio

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4 and Proposition 7.5 proof, printed pages 64--67. The printed
normal is the separation divided by epsilon, whereas the radial Jacobian
uses the separation divided by its ACTUAL radius. They are not identified
away from contact.

On the existing strict incoming stratum, their actual real-valued ratio
is the product of the actual radii divided by epsilon. Every incoming
phase is read from the SAME inverse shared-history chart with the given
bottom tuple, every original output time remains, and no independent
incoming data or contact equations are supplied. The positive diameter
keeps both negative parts on their strict incoming branches.

This radius-product formula proves continuity of the actual inverse-
Jacobian-times-printed-flux density on the whole strict stratum, using
the existing continuous incoming-edge readers. The radius product itself
is globally continuous; the density is asserted equal to it only on the
strict stratum. Empty atom products remain one. No positive dimension,
schedule, regular solution, inverse residual map, Jacobian identity,
flux-agreement premise, measure normalization, approximate-identity limit
or full associated-Delta assertion is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem localRadialFluxRatio_toReal
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (input : ℝ × (PhasePoint d × PhasePoint d))
    (hstrict : input.1 ∈ definition73IncomingTimes
      (input.2.1.1 - input.2.2.1) (input.2.1.2 - input.2.2.2)) :
    ((definition73RadialFlux (input.2.1.1 - input.2.2.1)
        (input.2.1.2 - input.2.2.2) input.1)⁻¹ *
      definition73IncomingFlux epsilon input).toReal =
      ‖input.2.1.1 - input.2.2.1 +
        input.1 • (input.2.1.2 - input.2.2.2)‖ / epsilon := by
  let separation := input.2.1.1 - input.2.2.1 +
    input.1 • (input.2.1.2 - input.2.2.2)
  let coefficient : ℝ := ⟪input.2.1.2 - input.2.2.2, separation⟫_ℝ
  have negative : coefficient < 0 := hstrict
  have nonzero : separation ≠ 0 := by
    intro equal
    have impossible := negative
    simp only [coefficient, equal, inner_zero_right] at impossible
    exact lt_irrefl 0 impossible
  have radiusPositive : 0 < ‖separation‖ := norm_pos_iff.mpr nonzero
  have radialNegative : coefficient / ‖separation‖ < 0 :=
    div_neg_of_neg_of_pos negative radiusPositive
  have printedNegative : coefficient / epsilon < 0 :=
    div_neg_of_neg_of_pos negative hepsilon
  have radialReader :
      (definition73RadialFlux (input.2.1.1 - input.2.2.1)
        (input.2.1.2 - input.2.2.2) input.1).toReal =
        -(coefficient / ‖separation‖) := by
    change (ENNReal.ofReal (-min (coefficient / ‖separation‖) 0)).toReal = _
    rw [min_eq_left radialNegative.le,
      ENNReal.toReal_ofReal (neg_nonneg.mpr radialNegative.le)]
  have coefficientReader : HardSphere.collisionCoefficient input.2.1.2 input.2.2.2
      (definition73ContactNormal epsilon input) = coefficient / epsilon := by
    simp only [HardSphere.collisionCoefficient, definition73ContactNormal, inner_smul_right]
    change epsilon⁻¹ * coefficient = coefficient / epsilon
    rw [div_eq_mul_inv, mul_comm]
  have printedReader : (definition73IncomingFlux epsilon input).toReal =
      -(coefficient / epsilon) := by
    unfold definition73IncomingFlux
    rw [coefficientReader, min_eq_left printedNegative.le,
      ENNReal.toReal_ofReal (neg_nonneg.mpr printedNegative.le)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, radialReader, printedReader]
  change (-(coefficient / ‖separation‖))⁻¹ * (-(coefficient / epsilon)) =
    ‖separation‖ / epsilon
  field_simp [negative.ne, radiusPositive.ne', hepsilon.ne']

variable {M : RawIncidence} {d : ℕ}

/-- On the actual strict stratum, the REAL density is the product of actual
radius/epsilon factors, not an off-contact assertion that printed flux and
radial Jacobian agree. All incoming phases are the literal shared readers. -/
theorem definition73FixedBottomFluxRatio_toReal_eq_prod_radius
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (hstrict : outputs ∈ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom) :
    ((definition73FixedBottomRadialJacobianProduct hpath presentations bottom outputs)⁻¹ *
      definition73FixedBottomPrintedFluxProduct
        hpath presentations epsilon bottom outputs).toReal =
      ∏ atom : M.Atom,
        let incoming := (presentations atom).incomingPhasePair
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
            (bottom, outputs)).1
        ‖incoming.1.1 - incoming.2.1 +
          (outputs atom).2 • (incoming.1.2 - incoming.2.2)‖ / epsilon := by
  unfold definition73FixedBottomRadialJacobianProduct definition73FixedBottomPrintedFluxProduct
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro atom _
  have localRatio := localRadialFluxRatio_toReal hepsilon
    ((outputs atom).2, (presentations atom).incomingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, outputs)).1) (hstrict atom)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_inv] using localRatio

/-- The actual real inverse-Jacobian-times-printed-flux density is continuous
on the genuine strict stratum. Continuity is derived from the exact radius
formula and the existing linear shared-history incoming readers. -/
theorem continuousOn_definition73FixedBottomFluxRatio_toReal
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    ContinuousOn
      (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
        ((definition73FixedBottomRadialJacobianProduct hpath presentations bottom outputs)⁻¹ *
          definition73FixedBottomPrintedFluxProduct
            hpath presentations epsilon bottom outputs).toReal)
      (definition73FixedBottomPrintedStrictStratum hpath presentations bottom) := by
  have continuousRadiusProduct : Continuous
      (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
        ∏ atom : M.Atom,
          let incoming := (presentations atom).incomingPhasePair
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
              (bottom, outputs)).1
          ‖incoming.1.1 - incoming.2.1 +
            (outputs atom).2 • (incoming.1.2 - incoming.2.2)‖ / epsilon) := by
    apply continuous_finsetProd
    intro atom _
    have hsection : Continuous
        (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦ (bottom, outputs)) :=
      continuous_const.prodMk continuous_id
    have hincoming := (continuous_definition73HistoryIncoming
      (d := d) hpath presentations atom).comp hsection
    have htime : Continuous
        (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦ (outputs atom).2) :=
      (continuous_apply atom).snd
    exact ((hincoming.fst.fst.sub hincoming.snd.fst).add
      (htime.smul (hincoming.fst.snd.sub hincoming.snd.snd))).norm.div_const epsilon
  apply continuousRadiusProduct.continuousOn.congr
  intro outputs hstrict
  exact definition73FixedBottomFluxRatio_toReal_eq_prod_radius
    hpath presentations hepsilon bottom outputs hstrict

end

end Boltzmann.Molecule
