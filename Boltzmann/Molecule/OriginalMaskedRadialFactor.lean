module

public import Boltzmann.Molecule.Definition814MaskedVectorRemainder

/-!
# One original radial/flux factor at an arbitrary explicit mask

This is the positive-profile input required by the actual joint native
pairing consumer. The mask is retained literally, so it may be the
extraction union from the simultaneous complementary-row chart. It is
not identified with a new tree-consumed mask.

Only the selected original atom's radius profile and printed incoming
flux are extracted. Its two original ordered Bool vector factors stay
inside the same remainder, and every other original atom retains its
complete masked profile and printed flux exactly once. The full original
state and the same joint Q are never changed. No source-measure, contact,
profile-limit, or singular-slice identity is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalMaskedRadialFactor

open Classical MeasureTheory
open MaskedVectorRemainder
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The genuine remaining original factors after extracting one radial
profile and printed flux. Both original serial Bool labels are retained,
with exactly the supplied mask and no independent-component assumption. -/
def remainingAfterRadialFlux
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (mask : Finset (M.Atom × Bool))
    (vectors : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : M.Atom → ℝ → ℝ≥0∞) (atom : M.Atom)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ≥0∞ :=
  Q state *
    maskedVectorCoordinateProfile mask vectors atom false
      (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom).1.1 *
    maskedVectorCoordinateProfile mask vectors atom true
      (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom).1.2 *
    ∏ other ∈ Finset.univ.erase atom,
      maskedResidualProfiles mask vectors radial other
        (definition73AllEdgeLiteralPrintedResidual presentations epsilon state other) *
      definition73IncomingFlux epsilon
        (state.2 other, (presentations other).incomingPhasePair state.1)

/-- Exact pointwise extraction at the literal original atom, for any
explicit finite mask. In particular this applies to an extraction union
without asserting that this union is a tree-consumed carrier. -/
theorem maskedRemainderDensity_eq_radial_flux_mul_remaining
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (mask : Finset (M.Atom × Bool))
    (vectors : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : M.Atom → ℝ → ℝ≥0∞) (atom : M.Atom)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    maskedRemainderDensity presentations epsilon mask vectors radial Q state =
      radial atom
          (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom).2 *
        definition73IncomingFlux epsilon
          (state.2 atom, (presentations atom).incomingPhasePair state.1) *
        remainingAfterRadialFlux presentations epsilon mask vectors radial atom Q state := by
  classical
  unfold maskedRemainderDensity definition73AllEdgeProfileFluxProduct
  rw [← Finset.mul_prod_erase Finset.univ
    (fun other : M.Atom =>
      maskedResidualProfiles mask vectors radial other
        (definition73AllEdgeLiteralPrintedResidual presentations epsilon state other) *
      definition73IncomingFlux epsilon
        (state.2 other, (presentations other).incomingPhasePair state.1))
    (Finset.mem_univ atom)]
  unfold remainingAfterRadialFlux maskedResidualProfiles
  ac_rfl

/-- Measurability of the actual finite-erase remainder, proved directly
from its factors rather than by dividing the full density. It holds
jointly on every original edge and all original signed atom clocks. -/
theorem measurable_remainingAfterRadialFlux
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (mask : Finset (M.Atom × Bool))
    (vectors : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : M.Atom → ℝ → ℝ≥0∞)
    (hv : ∀ atom branch, Measurable (vectors atom branch))
    (hr : ∀ atom, Measurable (radial atom)) (atom : M.Atom)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) (hQ : Measurable Q) :
    Measurable (remainingAfterRadialFlux presentations epsilon mask vectors radial atom Q) := by
  have hresidual :=
    measurable_definition73AllEdgeLiteralPrintedResidual (d := d) presentations epsilon
  have hselected := (measurable_pi_apply atom).comp hresidual
  have hfirst := (measurable_maskedVectorCoordinateProfile mask vectors hv atom false).comp
    hselected.fst.fst
  have hsecond := (measurable_maskedVectorCoordinateProfile mask vectors hv atom true).comp
    hselected.fst.snd
  have hflux : Measurable (definition73IncomingFlux (d := d) epsilon) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  have hothers : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
        ∏ other ∈ Finset.univ.erase atom,
          maskedResidualProfiles mask vectors radial other
            (definition73AllEdgeLiteralPrintedResidual presentations epsilon state other) *
          definition73IncomingFlux epsilon
            (state.2 other, (presentations other).incomingPhasePair state.1)) := by
    apply Finset.measurable_prod
    intro other _
    exact ((measurable_maskedResidualProfiles mask vectors radial hv hr other).comp
      ((measurable_pi_apply other).comp hresidual)).mul
      (hflux.comp (((measurable_pi_apply other).comp measurable_snd).prodMk
        ((presentations other).measurable_incomingPhasePair.comp measurable_fst)))
  exact ((hQ.mul hfirst).mul hsecond).mul hothers

end
end Boltzmann.Molecule.OriginalMaskedRadialFactor
