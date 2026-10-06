module

public import Boltzmann.Molecule.OriginalUnionProfileLimit
public import Boltzmann.Molecule.Definition73NonfullFixedCoordinateTransfer

/-!
# Original union profiles converge to the actual regular joint source

Locked source: Definition 7.3 and Proposition 7.5, printed pp.64--67;
Proposition 8.14 / Remark 8.15, printed pp.72--74.

The SAME continuous compact observable is stated on the original all-edge
phase/time carrier. Its history pullback is continuous and compact by the
existing exact homeomorphism, so the proved original-union profile limit
applies with no new L1 or source-identification premise.

The existing compact residual-Dirac transfer identifies the target with
the original scheduled regular joint measure. Its exact nonfull coordinate
version also gives the joint star/time plus ALL-fixed-label target. This
second target is the existing singular joint pushforward, not a product
with independent fixed-parameter volume or an arbitrary fixed-fiber law.

All original union-chain blocks, fixed phases, empty ends and signed clocks
remain. The local profiles need no additional Borel or continuity premise.
No new determinant or approximation argument is needed; no physical-
indicator test or full mixed-fixed Proposition 8.14 operator is identified.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalUnionRegularSourceLimit

open Classical MeasureTheory Filter
open ActualUnionResidualImage OriginalUnionProfileLimit UnionScheduleCoordinates
open NonfullFixedCoordinateTransfer
open OriginalUnionStarSource
open scoped Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Positive-scale original-union L1 and the common profile limit target
the SAME original regular joint source, equivalently its exact nonfull
star/time and retained-fixed coordinates. No source equality is assumed. -/
theorem integrable_and_tendsto_originalUnion_regularSource
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (profile : UnionResidual hpath presentations first second d → ℝ)
    (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual : UnionResidual hpath presentations first second d,
      profile residual ∂volume = 1) :
    let H := (UnionPhaseBlocks hpath first second d ×
      Definition73FixedPhaseConfiguration d M) × Definition73RealAtomTimes M
    let mu : Measure H := ((blockMeasure hpath first second hacyclic d).prod
      (volume : Measure (Definition73FixedPhaseConfiguration d M))).prod
        (volume : Measure (Definition73RealAtomTimes M))
    let state := fun input : H =>
      (allEdgeReader hpath first second d input.1.2 input.1.1, input.2)
    let history := fun input : H =>
      definition73AtomOutputHistoryMeasurableEquiv hpath presentations (state input)
    let C := UnionResidual hpath presentations first second d
    let kernel := fun (scale : ℝ) (residual : C) =>
      scale ^ Module.finrank ℝ C * profile (scale • residual)
    let integrand := fun (scale : ℝ) (input : H) =>
      kernel scale (projectResidual hpath presentations first second
        (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon
          (history input).1 (history input).2)) *
        (definition73FixedBottomPrintedFluxProduct hpath presentations epsilon
          (history input).1 (history input).2).toReal * Q (state input)
    (∀ scale : ℝ, 0 < scale → Integrable (integrand scale) mu) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ originalState, Q originalState
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
    Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
      atTop (𝓝 (∫ input : Definition73RealAssociatedVariables d M ×
          Definition73FixedPhaseConfiguration d M,
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input)
          ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro H mu state history C kernel integrand
  let historyTest := fun input : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) =>
    Q ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm input)
  have continuousHistory : Continuous historyTest :=
    continuous_definition73HistoryPullback hpath presentations hQ
  have compactHistory : HasCompactSupport historyTest :=
    hasCompactSupport_definition73HistoryPullback hpath presentations hcompact
  have hybrid :
      (∀ scale : ℝ, 0 < scale → Integrable (integrand scale) mu) ∧
      Tendsto (fun scale : ℝ => ∫ input : H, integrand scale input ∂mu)
        atTop (𝓝 (∫ bottom : Definition73BottomEndPhaseConfiguration d M,
          ∫ outputs : M.Atom → Definition73LocalPhaseTimeOutput d,
            historyTest (bottom, outputs)
              ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom)) := by
    have result := integrable_and_tendsto_originalUnionProfile
      schedule hpath hacyclic presentations first second hd hepsilon historyTest
        continuousHistory compactHistory profile hprofile hprofileCompact hprofileOne
    simpa only [historyTest, MeasurableEquiv.symm_apply_apply] using result
  have regularTarget :
      (∫ originalState, Q originalState
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫ bottom : Definition73BottomEndPhaseConfiguration d M,
        ∫ outputs : M.Atom → Definition73LocalPhaseTimeOutput d,
          historyTest (bottom, outputs)
            ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom :=
    integral_definition73ScheduledRegularJointMeasure_compact
      schedule hpath presentations epsilon Q hQ hcompact
  have continuousNonfull : Continuous (fun input : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M =>
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input)) :=
    hQ.comp continuous_nonfullFixedCoordinateMeasurableEquiv_symm
  have compactNonfull : HasCompactSupport (fun input : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M =>
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input)) :=
    hcompact.comp_homeomorph (nonfullFixedCoordinateHomeomorph (d := d) (M := M)).symm
  have nonfullTarget :
      (∫ input : Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M,
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input)
          ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) =
      ∫ bottom : Definition73BottomEndPhaseConfiguration d M,
        ∫ outputs : M.Atom → Definition73LocalPhaseTimeOutput d,
          historyTest (bottom, outputs)
            ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom := by
    have result := integral_nonfullFixedRegularJointMeasure_compact
      schedule hpath presentations epsilon
      (fun input => Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input))
      continuousNonfull compactNonfull
    simpa only [MeasurableEquiv.symm_apply_apply] using result
  refine ⟨hybrid.1, ?_, ?_⟩
  · rw [regularTarget]
    exact hybrid.2
  · rw [nonfullTarget]
    exact hybrid.2

end

end Boltzmann.Molecule.OriginalUnionRegularSourceLimit
