module

public import Boltzmann.Molecule.Definition73FixedBottomDerivativeBlocks
public import Boltzmann.Molecule.Definition73AtomBlockDeterminant
public import Boltzmann.Molecule.Definition73PrintedLocalJacobian
public import Mathlib.Data.ENNReal.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The actual fixed-bottom global printed Jacobian

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.4),
and the descendant-first coordinate integrations in Proposition 7.5,
printed pages 64--67. At each actual strict output history with every
bottom phase fixed as a parameter, the determinant of the existing global
printed atom-residual map is the product of its actual local determinants.
Its nonnegative Jacobian density is the product of the existing radial
fluxes evaluated at the genuine shared-edge incoming readers.

The conditional finite block-determinant lemma is applied only after its
future-zero premise has been discharged by the actual derivative-block
theorems. Each actual diagonal block is then identified with the existing
local phase-and-radius derivative. Finite-product identities for absolute
value and nonnegative real embedding introduce no extra phase factor,
reciprocal, or normalization assumption.

This theorem is about the fixed-bottom atom-output carrier, not the full
map in which bottom phases also vary. All real diameters, dimensions,
actual bottom ends, original atom kinds and ordered phase/time coordinates
are retained, including empty atom products. No block identity, Jacobian,
regular-state existence, physical condition, measure transport, or global
associated Delta identification is assumed or newly asserted as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The signed determinant of the actual fixed-bottom map is the product
of the actual local determinants. Both future-zero and diagonal block
identities are derived from the original history rather than assumed. -/
theorem det_fderiv_definition73FixedBottomPrintedResidual_eq_prod_local
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (hstrict : outputs ∈ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom) :
    (fderiv ℝ
      (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom) outputs).det =
      ∏ atom : M.Atom,
        (fderiv ℝ
          (definition73PrintedPhaseRadiusCoordinates (M.atomKind atom) epsilon
            ((presentations atom).incomingPhasePair
              ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
                (bottom, outputs)).1)) (outputs atom)).det := by
  let E := Definition73LocalPhaseTimeOutput d
  let derivative : (M.Atom → E) →L[ℝ] (M.Atom → E) :=
    fderiv ℝ (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom) outputs
  have hfuture : ∀ current later : M.Atom,
      schedule.indexOf current < schedule.indexOf later →
        (LinearMap.proj current).comp
          (derivative.toLinearMap.comp
            (LinearMap.single ℝ (fun _ : M.Atom ↦ E) later)) = 0 := by
    intro current later hlt
    exact congrArg (fun block : E →L[ℝ] E ↦ block.toLinearMap)
      (schedule.fderiv_definition73FixedBottomPrintedResidual_block_eq_zero_of_indexOf_lt
        hpath presentations epsilon bottom outputs hstrict current later hlt)
  change derivative.toLinearMap.det = _
  rw [schedule.det_atomIndexedLinearMap_of_futureBlocks_zero derivative.toLinearMap hfuture]
  apply Finset.prod_congr rfl
  intro atom _
  exact congrArg (fun block : E →L[ℝ] E ↦ block.det)
    (schedule.fderiv_definition73FixedBottomPrintedResidual_diagonalBlock
      hpath presentations epsilon bottom outputs hstrict atom)

/-- The genuine fixed-bottom global Jacobian density is exactly the finite
product of actual radial fluxes on the original strict stratum. The local
incoming phases are still read from the same reconstructed shared state. -/
theorem ofReal_abs_det_fderiv_definition73FixedBottomPrintedResidual
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (hstrict : outputs ∈ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom) :
    ENNReal.ofReal |(fderiv ℝ
      (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom) outputs).det| =
      ∏ atom : M.Atom,
        let incoming := (presentations atom).incomingPhasePair
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
            (bottom, outputs)).1
        definition73RadialFlux (incoming.1.1 - incoming.2.1)
          (incoming.1.2 - incoming.2.2) (outputs atom).2 := by
  let localDeterminant : M.Atom → ℝ := fun atom ↦
    (fderiv ℝ
      (definition73PrintedPhaseRadiusCoordinates (M.atomKind atom) epsilon
        ((presentations atom).incomingPhasePair
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
            (bottom, outputs)).1)) (outputs atom)).det
  rw [schedule.det_fderiv_definition73FixedBottomPrintedResidual_eq_prod_local
    hpath presentations epsilon bottom outputs hstrict]
  change ENNReal.ofReal |∏ atom : M.Atom, localDeterminant atom| = _
  rw [Finset.abs_prod, ENNReal.ofReal_prod_of_nonneg
    (s := Finset.univ) (f := fun atom : M.Atom ↦ |localDeterminant atom|)
    (fun _ _ ↦ abs_nonneg _)]
  apply Finset.prod_congr rfl
  intro atom _
  exact ofReal_abs_det_fderiv_definition73PrintedPhaseRadiusCoordinates
    (M.atomKind atom) epsilon
    ((presentations atom).incomingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, outputs)).1) (outputs atom) (hstrict atom)

/-- Real-valued form of the same product Jacobian. It is obtained from the
actual nonnegative identity, not by cancellation of an infinite quantity. -/
theorem abs_det_fderiv_definition73FixedBottomPrintedResidual
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (hstrict : outputs ∈ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom) :
    |(fderiv ℝ
      (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom) outputs).det| =
      (∏ atom : M.Atom,
        let incoming := (presentations atom).incomingPhasePair
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
            (bottom, outputs)).1
        definition73RadialFlux (incoming.1.1 - incoming.2.1)
          (incoming.1.2 - incoming.2.2) (outputs atom).2).toReal := by
  have h := congrArg ENNReal.toReal
    (schedule.ofReal_abs_det_fderiv_definition73FixedBottomPrintedResidual
      hpath presentations epsilon bottom outputs hstrict)
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
