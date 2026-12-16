module

public import Boltzmann.Molecule.ActualEmptyComponentGeometry
public import Boltzmann.Molecule.Definition91ActualEmptyEndAmbientMeasure
public import Boltzmann.Estimates.ActualEmptyOriginalSupportLogBound
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# An actual empty component: source equality and its own-norm bound


Locked Proposition9.1(4), equations (9.8)--(9.9), printed75--77. The
canonical complete component of an original empty edge has exactly that
retained edge, no atoms and no fixed ends. Those facts and a genuine
presentation family are derived before dimension, epsilon and the test.
The literal edge decoder is retained in the conclusion. The existing
empty-source theorem proves that its actual associated measure equals
the ORIGINAL associated Lebesgue volume, for every dimension and real
epsilon; no measure identity is supplied as a premise.

Consequently an arbitrary measurable input in native ambient L-infinity
has an almost-everywhere bound by its OWN lpNorm, including norm zero.
Together with almost-everywhere original all-star phase-box support,
the existing empty-end logarithmic estimate derives actual source L1 and
the coefficient-one bound. The dimension-only threshold is exactly
exp(-max(1,c_d^2)); both support exponents are real, and the single inverse
epsilon power is unchanged. No continuity, compactness, numerical B,
source L1, finite source mass, carrier, zero-atom or fullness premise is
added. The zero-atom case needs no nontrivial time event or layer width.

This ambient-AE argument is justified by the proved empty-source equality
ONLY; it is not a trace assertion for singular collision sources. Other
source components remain untouched. No weighted/event gain or general
physical Delta identification is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyComponentOwnNormBound

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

/-- The actual original empty component has its native ambient source and
the coefficient-one logarithmic estimate using the SAME measurable Q's own norm. -/
theorem exists_full_family_source_eq_ambient_and_own_norm_bound
    (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
    (edge : sourceData.incidence.Edge)
    (empty : sourceData.incidence.edgeForm edge = .emptyEnd)
    (schedule : (componentRestrictionData sourceData wellFormed
      {sourceData.incidence.moleculeComponentOfEdge edge}).incidence.Definition73AtomLinearization) :
    let component := sourceData.incidence.moleculeComponentOfEdge edge
    let target := componentRestrictionData sourceData wellFormed {component}
    let hpath := (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      wellFormed {component}).linePathWellFormed
    let realization :=
      ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
        wellFormed {component}
    ∃ hfull : target.incidence.IsFull,
      ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
        (∃ targetEdge : target.incidence.Edge,
          (realization.edgeEquiv.symm targetEdge).1 = edge ∧
          (∀ other : target.incidence.Edge, other = targetEdge) ∧
          target.incidence.edgeForm targetEdge = .emptyEnd ∧ target.incidence.atomCount = 0) ∧
        (∀ (d : ℕ) (epsilon : ℝ),
          schedule.definition73FullRegularAssociatedMeasure (d := d)
              hfull hpath presentations epsilon =
            definition73RealAssociatedLebesgueVolume d target.incidence) ∧
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          epsilon ≤ Real.exp
            (-(max 1 ((Estimates.euclideanBallVolumeConstant d).toReal ^ 2))) →
          ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
            (Q : Definition73RealAssociatedVariables d target.incidence → ℝ),
            Measurable Q →
            MemLp Q ∞ (definition73RealAssociatedLebesgueVolume d target.incidence) →
            (∀ᵐ input ∂definition73RealAssociatedLebesgueVolume d target.incidence,
              Q input ≠ 0 → ∀ star : Definition73StarEdge target.incidence,
                ‖(input.1 star).1 - centers star.1‖ ≤ |Real.log epsilon| ^ Cx ∧
                ‖(input.1 star).2‖ ≤ |Real.log epsilon| ^ Cv) →
            Integrable Q (schedule.definition73FullRegularAssociatedMeasure
              hfull hpath presentations epsilon) ∧
              |schedule.definition73FullRegularAssociatedIntegral
                  hfull hpath presentations epsilon Q| ≤
                (epsilon ^ (d - 1))⁻¹ *
                  lpNorm Q ∞ (definition73RealAssociatedLebesgueVolume d target.incidence) *
                  |Real.log epsilon| ^ ((d : ℝ) * (Cx + Cv) + 1) := by
  let component := sourceData.incidence.moleculeComponentOfEdge edge
  let target := componentRestrictionData sourceData wellFormed {component}
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  let hpath : target.incidence.LinePathWellFormed := targetWellFormed.linePathWellFormed
  obtain ⟨targetEdge, original, only, targetEmpty, zero, hfull⟩ :=
    ActualEmptyComponentGeometry.exists_original_empty_edge_zero_atoms_and_full
      sourceData wellFormed edge empty
  let presentations : target.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty target.incidence
      hpath targetWellFormed.atomsHaveTwoBottomPorts atom).some
  refine ⟨hfull, presentations, ⟨targetEdge, original, only, targetEmpty, zero⟩, ?_, ?_⟩
  · intro d epsilon
    exact ActualEmptyEndAmbientMeasure.fullRegularAssociatedMeasure_eq_ambient (d := d)
      schedule hpath presentations targetEdge only targetEmpty zero epsilon
  · intro d hd epsilon he hsmall Cx Cv centers Q hQ hMem support
    have bound : ∀ᵐ input ∂definition73RealAssociatedLebesgueVolume d target.incidence,
        |Q input| ≤ lpNorm Q ∞ (definition73RealAssociatedLebesgueVolume d target.incidence) := by
      simpa only [Real.norm_eq_abs] using ae_le_lpNorm_exponent_top hMem
    exact ActualEmptyOriginalSupportLogBound.integrable_and_abs_associatedIntegral_le_log_power
      hd schedule hpath presentations targetEdge only targetEmpty zero he hsmall
      (lpNorm Q ∞ (definition73RealAssociatedLebesgueVolume d target.incidence))
      Cx Cv centers lpNorm_nonneg hQ bound support

end

end Boltzmann.Molecule.ActualEmptyComponentOwnNormBound
