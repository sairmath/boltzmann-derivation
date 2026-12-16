module

public import Boltzmann.Molecule.Definition73FullRegularTimeEventMeasure

/-!
# Exact endpoint replacement for the actual regular associated measure

Locked source: arXiv:2408.07818v3, equation (7.5), Proposition 7.5,
equation (7.15), and Remark 7.6, printed pages 64--67.
The independently proved fixed-event-time nullity holds for the actual
regular associated measure on the original full-star phase and real-time
carrier. A finite conjunction gives simultaneous endpoint avoidance for
every original atom. Consequently the measure restricted to the whole
strict real associated domain equals its restriction to the literal closed
layer bands together with the SAME strict parent ordering.

No total-order sector, unrelated time-tie exclusion, closed predecessor
comparison, or nonnegative-time conversion is introduced. The real-domain
comparison needs no positive-lowest-layer hypothesis; the separate source
positive-orthant bridge retains that requirement. Fullness, every bottom
and empty end in the existing measure, all real diameters, natural
dimensions and empty atom carriers are preserved.

This is an equality for the actual singular regular measure, derived from
ordinary-bottom clock nullity and exact time-event masses, not from ambient
time-nullity, a finite-total-mass assumption or Proposition 7.5. No physical
indicator, grazing elimination, input-sign comparison, epsilon prefactor,
new operator or test-density hypothesis is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

attribute [local instance 2000] Fintype.ofFinite

/-- The actual associated measure simultaneously avoids one prescribed
real event time at each atom, including on the complete original carrier. -/
theorem ae_definition73FullRegularAssociatedMeasure_avoids_atomTimes
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (excludedTimes : M.Atom → ℝ) :
    ∀ᵐ input ∂schedule.definition73FullRegularAssociatedMeasure (d := d)
        hfull hpath presentations epsilon,
      ∀ atom : M.Atom, input.2 atom ≠ excludedTimes atom := by
  have hperAtom : ∀ atom : M.Atom,
      ∀ᵐ input ∂schedule.definition73FullRegularAssociatedMeasure (d := d)
          hfull hpath presentations epsilon,
        input.2 atom ≠ excludedTimes atom := by
    intro atom
    exact measure_eq_zero_iff_ae_notMem.mp
      (schedule.definition73FullRegularAssociatedMeasure_fixedTime_eq_zero
        hfull hpath presentations epsilon atom (excludedTimes atom))
  exact ae_all_iff.mpr hperAtom

/-- Almost everywhere for the actual regular associated measure, strict
layer bands are equivalent to closed bands with the same parent order. -/
theorem ae_definition73FullRegularAssociatedMeasure_realAssociatedTimeDomain_iff_closedLayers
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    ∀ᵐ input ∂schedule.definition73FullRegularAssociatedMeasure (d := d)
        hfull hpath presentations epsilon,
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau ↔
        (∀ atom : M.Atom,
          (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) ≤ input.2 atom ∧
            input.2 atom ≤ ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)) ∧
        ∀ parent child : M.Atom, M.Parent parent child →
          input.2 child < input.2 parent := by
  have hlower := schedule.ae_definition73FullRegularAssociatedMeasure_avoids_atomTimes
    (d := d) hfull hpath presentations epsilon
    (fun atom ↦ (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ))
  have hupper := schedule.ae_definition73FullRegularAssociatedMeasure_avoids_atomTimes
    (d := d) hfull hpath presentations epsilon
    (fun atom ↦ ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ))
  filter_upwards [hlower, hupper] with input hnotLower hnotUpper
  constructor
  · intro hstrict
    exact ⟨fun atom ↦ ⟨(hstrict.1 atom).1.le, (hstrict.1 atom).2.le⟩, hstrict.2⟩
  · rintro ⟨hclosed, hparent⟩
    refine ⟨?_, hparent⟩
    intro atom
    exact ⟨lt_of_le_of_ne (hclosed atom).1 (hnotLower atom).symm,
      lt_of_le_of_ne (hclosed atom).2 (hnotUpper atom)⟩

/-- Restricting the actual regular associated measure to the whole strict
real D gives exactly its closed-layer restriction with strict parent order. -/
theorem definition73FullRegularAssociatedMeasure_restrict_realAssociated_eq_closedLayers
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    (schedule.definition73FullRegularAssociatedMeasure (d := d)
      hfull hpath presentations epsilon).restrict
        (Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau) =
      (schedule.definition73FullRegularAssociatedMeasure (d := d)
        hfull hpath presentations epsilon).restrict
        {input : Definition73RealAssociatedVariables d M |
          (∀ atom : M.Atom,
            (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) ≤ input.2 atom ∧
              input.2 atom ≤ ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)) ∧
          ∀ parent child : M.Atom, M.Parent parent child →
            input.2 child < input.2 parent} := by
  apply Measure.restrict_congr_set
  filter_upwards
    [schedule.ae_definition73FullRegularAssociatedMeasure_realAssociatedTimeDomain_iff_closedLayers
      (d := d) hfull hpath presentations epsilon layers tau] with input hinput
  exact propext hinput

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
