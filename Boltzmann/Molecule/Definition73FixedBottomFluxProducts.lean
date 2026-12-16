module

public import Boltzmann.Molecule.Definition73FixedBottomPrintedCoordinates
public import Boltzmann.Molecule.Definition73HistoryLinearCoordinates
public import Mathlib.Data.ENNReal.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Actual fixed-bottom radial and printed flux products

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.4),
and the local integrations of Proposition 7.5, printed pages 64--67.
Both products use the same incoming phases read from the actual inverse
shared-history chart, with every original atom time and bottom phase retained.
The first product is literally the radial-flux product in the fixed-bottom
Jacobian formula; the second uses the printed epsilon-normal incoming flux.

Both are jointly measurable in all bottom phases and output/time coordinates.
On the exact strict incoming stratum the radial product is positive and
finite. Equality with the printed product is proved only from a separate
actual separation-radius equation at every atom, without deriving individual
contact equations from an aggregate identity. Strictness is not needed for
that comparison. Empty atom products are one, and every real diameter and
natural dimension is retained. No schedule, measure, derivative, global
Delta product, physical realization, or normalization is assumed or defined.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The literal product of actual radial fluxes at all shared-edge incoming
readers. Its diameter independence is explicit; the original times remain. -/
def definition73FixedBottomRadialJacobianProduct
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) : ℝ≥0∞ :=
  ∏ atom : M.Atom,
    let incoming := (presentations atom).incomingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, outputs)).1
    definition73RadialFlux (incoming.1.1 - incoming.2.1)
      (incoming.1.2 - incoming.2.2) (outputs atom).2

/-- The printed incoming negative-part flux at each actual atom. Away from
the contact-radius equations this need not equal the radial product. -/
def definition73FixedBottomPrintedFluxProduct
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) : ℝ≥0∞ :=
  ∏ atom : M.Atom,
    let incoming := (presentations atom).incomingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, outputs)).1
    definition73IncomingFlux epsilon ((outputs atom).2, incoming)

/-- Joint measurability of the actual radial product on the whole history
carrier; no strictness or contact condition is imposed on this function. -/
theorem measurable_definition73FixedBottomRadialJacobianProduct
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    Measurable (fun history : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) ↦
      definition73FixedBottomRadialJacobianProduct hpath presentations history.1 history.2) := by
  unfold definition73FixedBottomRadialJacobianProduct
  apply Finset.measurable_prod
  intro atom _
  have hdecoded := (definition73AtomOutputHistoryMeasurableEquiv
    (d := d) hpath presentations).symm.measurable
  have hincoming := (presentations atom).measurable_incomingPhasePair.comp hdecoded.fst
  have htime : Measurable (fun history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) ↦ (history.2 atom).2) :=
    ((measurable_pi_apply atom).comp measurable_snd).snd
  have hposition := hincoming.fst.fst.sub hincoming.snd.fst
  have hvelocity := hincoming.fst.snd.sub hincoming.snd.snd
  have hparameters := (hposition.prodMk hvelocity).prodMk htime
  have hflux : Measurable (fun input : (Velocity d × Velocity d) × ℝ ↦
      definition73RadialFlux input.1.1 input.1.2 input.2) := by
    unfold definition73RadialFlux
    fun_prop
  have hresult := hflux.comp hparameters
  exact hresult

/-- The actual printed product is jointly measurable in every bottom,
outgoing-phase and time coordinate at each fixed real diameter. -/
theorem measurable_definition73FixedBottomPrintedFluxProduct
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measurable (fun history : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) ↦
      definition73FixedBottomPrintedFluxProduct
        hpath presentations epsilon history.1 history.2) := by
  unfold definition73FixedBottomPrintedFluxProduct
  apply Finset.measurable_prod
  intro atom _
  have hdecoded := (definition73AtomOutputHistoryMeasurableEquiv
    (d := d) hpath presentations).symm.measurable
  have hincoming := (presentations atom).measurable_incomingPhasePair.comp hdecoded.fst
  have htime : Measurable (fun history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) ↦ (history.2 atom).2) :=
    ((measurable_pi_apply atom).comp measurable_snd).snd
  have hparameters := htime.prodMk hincoming
  have hflux : Measurable (definition73IncomingFlux (d := d) epsilon) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  have hresult := hflux.comp hparameters
  exact hresult

/-- Every actual strict incoming factor is positive and finite, hence so
is their finite product, including the empty-atom product one. -/
theorem definition73FixedBottomRadialJacobianProduct_pos_ne_top
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (hstrict : outputs ∈ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom) :
    0 < definition73FixedBottomRadialJacobianProduct hpath presentations bottom outputs ∧
      definition73FixedBottomRadialJacobianProduct hpath presentations bottom outputs ≠ ⊤ := by
  let incoming : M.Atom → PhasePoint d × PhasePoint d := fun atom ↦
    (presentations atom).incomingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, outputs)).1
  have hlocal (atom : M.Atom) :
      0 < definition73RadialFlux ((incoming atom).1.1 - (incoming atom).2.1)
          ((incoming atom).1.2 - (incoming atom).2.2) (outputs atom).2 ∧
        definition73RadialFlux ((incoming atom).1.1 - (incoming atom).2.1)
          ((incoming atom).1.2 - (incoming atom).2.2) (outputs atom).2 ≠ ⊤ := by
    have hsign : (outputs atom).2 ∈ definition73IncomingTimes
        ((incoming atom).1.1 - (incoming atom).2.1)
        ((incoming atom).1.2 - (incoming atom).2.2) := hstrict atom
    have hnonzero : (incoming atom).1.1 - (incoming atom).2.1 +
        (outputs atom).2 • ((incoming atom).1.2 - (incoming atom).2.2) ≠ 0 := by
      intro hzero
      simp [definition73IncomingTimes, hzero] at hsign
    have hnegative := div_neg_of_neg_of_pos hsign (norm_pos_iff.mpr hnonzero)
    simp only [definition73RadialFlux, min_eq_left hnegative.le]
    exact ⟨ENNReal.ofReal_pos.mpr (neg_pos.mpr hnegative), ENNReal.ofReal_ne_top⟩
  unfold definition73FixedBottomRadialJacobianProduct
  exact ⟨pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun atom _ ↦ (hlocal atom).1.ne')),
    ENNReal.prod_ne_top (fun atom _ ↦ (hlocal atom).2)⟩

/-- Separate actual radius equations at every atom identify the two
products term by term. No strictness, vector equation or aggregate premise
is used to infer any individual contact equation. -/
theorem definition73FixedBottomRadialJacobianProduct_eq_printedFluxProduct_of_contact
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (hcontact : ∀ atom : M.Atom,
      let incoming := (presentations atom).incomingPhasePair
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, outputs)).1
      ‖incoming.1.1 - incoming.2.1 +
        (outputs atom).2 • (incoming.1.2 - incoming.2.2)‖ = epsilon) :
    definition73FixedBottomRadialJacobianProduct hpath presentations bottom outputs =
      definition73FixedBottomPrintedFluxProduct hpath presentations epsilon bottom outputs := by
  unfold definition73FixedBottomRadialJacobianProduct definition73FixedBottomPrintedFluxProduct
  apply Finset.prod_congr rfl
  intro atom _
  exact definition73RadialFlux_eq_incomingFlux_at_contact
    ((outputs atom).2, (presentations atom).incomingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, outputs)).1) (hcontact atom)

end

end Boltzmann.Molecule
