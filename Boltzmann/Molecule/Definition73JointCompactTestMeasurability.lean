module

public import Boltzmann.Molecule.Definition73LiteralRadiusResidualPullback
public import Mathlib.Topology.Algebra.Support

/-!
# Compact sections and the joint original mollified integrand

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4, Proposition 7.5 proof and Remarks 7.6--7.7, printed
pages 64--67. The original joint coordinates retain every bottom phase,
ordered outgoing phase and atom time. Each fixed-bottom section of a
continuous compactly supported joint test is again continuous and compactly
supported, including when an indexing carrier is empty.

For a Borel measurable profile, the ORIGINAL ordinary mollified integrand
is measurable jointly in the dilation scale, bottom phases and atom outputs.
It uses the literal radius-minus-epsilon residual and the printed flux
exactly once. The proof composes the existing joint printed-history map with
its actual residual translation and uses the existing joint printed-flux
measurability. No inverse or selected solution is involved.

The measurable-profile premise belongs only to this explicit helper. It is
not added to any approximate-identity limit theorem, and no Borel version of
an arbitrary profile is silently selected. There is no joint inverse
measurability, integrability, limit interchange, physical-indicator or full
Delta claim. All real diameters and scales and every natural dimension are
retained; no measure or finite-carrier instance is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- A continuous compact joint test restricts to a continuous compact test
at each literal original bottom configuration. -/
theorem continuous_hasCompactSupport_definition73JointCompactTest_section
    (Q : (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    Continuous (fun outputs => Q (bottom, outputs)) ∧
      HasCompactSupport (fun outputs => Q (bottom, outputs)) := by
  refine ⟨hQ.comp (continuous_const.prodMk continuous_id), ?_⟩
  apply HasCompactSupport.of_support_subset_isCompact
    (hcompact.isCompact.image continuous_snd)
  intro outputs nonzero
  exact ⟨(bottom, outputs), subset_tsupport Q nonzero, rfl⟩

/-- With an explicitly Borel measurable profile, the actual ordinary
printed-flux mollified integrand is jointly measurable in its scale and ALL
original joint coordinates. This is an auxiliary measurability statement,
not an added profile hypothesis for a limiting result. -/
theorem measurable_definition73LiteralResidual_scaledPrintedFlux_joint
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) → ℝ)
    (hQ : Measurable Q)
    (profile : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hprofile : Measurable profile) :
    Measurable (fun input : ℝ × (Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d)) =>
      (input.1 ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
        profile (input.1 • definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon input.2.1 input.2.2)) *
        (definition73FixedBottomPrintedFluxProduct
          hpath presentations epsilon input.2.1 input.2.2).toReal * Q input.2) := by
  letI : BorelSpace (Definition73LocalPhaseTimeOutput d) := by
    change BorelSpace (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
    infer_instance
  letI : SecondCountableTopology (Definition73LocalPhaseTimeOutput d) := by
    change SecondCountableTopology
      (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
    infer_instance
  letI : MeasurableSMul₂ ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) := by
    exact ⟨continuous_smul.measurable⟩
  have residualMeasurable : Measurable
      (fun history : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) =>
        definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon history.1 history.2) :=
    (definition73PrintedHistoryRadiusResidualMeasurableEquiv
      (M := M) (d := d) epsilon).measurable.comp
        (measurable_definition73PrintedHistoryResidual hpath presentations epsilon).snd
  have scaledResidualMeasurable : Measurable
      (fun input : ℝ × (Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d)) =>
        input.1 • definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon input.2.1 input.2.2) :=
    measurable_fst.smul (residualMeasurable.comp measurable_snd)
  have fluxMeasurable : Measurable
      (fun input : ℝ × (Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d)) =>
        (definition73FixedBottomPrintedFluxProduct
          hpath presentations epsilon input.2.1 input.2.2).toReal) :=
    ((measurable_definition73FixedBottomPrintedFluxProduct
      (d := d) hpath presentations epsilon).comp measurable_snd).ennreal_toReal
  exact (((measurable_fst.pow_const
      (Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d))).mul
        (hprofile.comp scaledResidualMeasurable)).mul fluxMeasurable).mul
      (hQ.comp measurable_snd)

end

end Boltzmann.Molecule
