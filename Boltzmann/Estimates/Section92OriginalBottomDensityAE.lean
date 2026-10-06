module

public import Boltzmann.Molecule.Definition73RegularExtensionIntegral
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Original bottom-density AE transport before cutting

The original scheduled joint measure pushes to a restriction of ordinary
bottom phase volume. Phase-volume AE equality at each genuine bottom end
therefore holds when evaluated inside this SAME original source integral.
Finite bottom products preserve it before any cut or conditional readback.
Every other factor, including PLUS Q, gain and original epsilon powers,
may remain inside an arbitrary common multiplier.

No AE assertion is restricted to a copied diagonal, fixed angular fiber or
RF pushforward. This bridges an I3 AE input to original source integration;
it does not supply a native recursion or any pointwise Bol estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92OriginalBottomDensityAE

open Classical MeasureTheory Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- All literal original bottom readings inherit phase-volume density AE
congruence from the source's proved restricted-volume bottom pushforward. -/
theorem ae_scheduled_original_bottom_density_eq
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (first second : M.BottomEnd → PhasePoint d → ℝ)
    (equal : ∀ edge, first edge =ᵐ[volume] second edge) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon,
      ∀ edge : M.BottomEnd,
        first edge (state.1 edge.val) = second edge (state.1 edge.val) := by
  letI : Fintype M.BottomEnd := Fintype.ofFinite M.BottomEnd
  have bottomEqual : ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d M ∂volume,
      ∀ edge, first edge (bottom edge) = second edge (bottom edge) := by
    rw [volume_pi]
    exact (Measure.ae_eq_pi equal).mono fun bottom agree edge => congrFun agree edge
  have pushforward := schedule.definition73ScheduledRegularJointMeasure_restrict_map_bottom
    path presentations epsilon Set.univ MeasurableSet.univ (d := d)
  simp only [Measure.restrict_univ] at pushforward
  have below : (schedule.definition73ScheduledRegularJointMeasure
      (d := d) presentations epsilon).map
        (fun state => definition73BottomEndPhaseRestriction state.1) ≤
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    rw [pushforward]
    exact Measure.restrict_le_self
      (μ := (volume : Measure (Definition73BottomEndPhaseConfiguration d M)))
      (s := definition73RegularExtensionBottomSet presentations epsilon Set.univ)
  have transported := bottomEqual.filter_mono (MeasureTheory.ae_mono below)
  exact ae_of_ae_map
    (measurable_definition73BottomEndPhaseRestriction.comp measurable_fst).aemeasurable transported

/-- The same nonnegative original-source integral after replacing every
bottom density by its AE-equal native representative. The multiplier may
contain the complete original Q, initial gains and cut cells. -/
theorem lintegral_original_bottom_density_congr
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (first second : M.BottomEnd → PhasePoint d → ℝ)
    (equal : ∀ edge, first edge =ᵐ[volume] second edge)
    (multiplier : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) :
    (∫⁻ state, multiplier state * ENNReal.ofReal
      (∏ edge : M.BottomEnd, first edge (state.1 edge.val))
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
    ∫⁻ state, multiplier state * ENNReal.ofReal
      (∏ edge : M.BottomEnd, second edge (state.1 edge.val))
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  apply lintegral_congr_ae
  filter_upwards [ae_scheduled_original_bottom_density_eq
    schedule path presentations epsilon first second equal] with state agree
  congr 2
  exact Finset.prod_congr rfl (fun edge _ => agree edge)

/-- The identical finite-product replacement also preserves the original
real signed integral. No normalization or integrability input is added. -/
theorem integral_original_bottom_density_congr
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (first second : M.BottomEnd → PhasePoint d → ℝ)
    (equal : ∀ edge, first edge =ᵐ[volume] second edge)
    (multiplier : Definition73AllEdgeRealAssociatedVariables d M → ℝ) :
    (∫ state, multiplier state *
      (∏ edge : M.BottomEnd, first edge (state.1 edge.val))
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
    ∫ state, multiplier state *
      (∏ edge : M.BottomEnd, second edge (state.1 edge.val))
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  apply integral_congr_ae
  filter_upwards [ae_scheduled_original_bottom_density_eq
    schedule path presentations epsilon first second equal] with state agree
  congr 1
  exact Finset.prod_congr rfl (fun edge _ => agree edge)

end

end Boltzmann.Estimates.Section92OriginalBottomDensityAE
