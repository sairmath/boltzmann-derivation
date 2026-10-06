module

public import Boltzmann.Molecule.ActualConsumedResidualSlice
public import Boltzmann.Molecule.Definition73PrintedHistoryEmbedding
public import Boltzmann.Molecule.Definition73LiteralResidualCompactTest

/-!
# Joint measurability of the actual weighted inverse test and its zero slice


Definition 7.3 and Remark 8.15 retain the whole original bottom tuple.
The existing joint strict-history embedding, followed by the exact radial
translation, gives a measurable zero extension of the weighted test.
The extension is proved to be the existing per-bottom inverse test, not
a newly chosen source or a separately measurable substitute. Its literal
complementary-residual pullback is therefore jointly measurable, including
empty carriers. No ambient AE assertion is restricted to the zero slice.
This prerequisite makes no measure transport, limit or physical Q claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualResidualSliceJointMeasurability

open Classical MeasureTheory Set
open ActualConsumedResidualSlice

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Joint measurability follows from the already proved actual strict
embedding, with the original weighted inverse and exact image unchanged. -/
theorem measurable_inverseTest_joint
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ) (hQ : Measurable Q) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) =>
      definition73FixedBottomLiteralResidualCompactTest
        schedule hpath presentations epsilon input.1
        (fun outputs => Q (input.1, outputs)) input.2) := by
  let B := Definition73BottomEndPhaseConfiguration d M
  let R := M.Atom → Definition73LocalPhaseTimeOutput d
  let S := definition73PrintedHistoryStrictStratum (d := d) hpath presentations
  let forward : S → B × R := fun history =>
    (history.val.1, definition73FixedBottomLiteralPrintedResidual
      hpath presentations epsilon history.val.1 history.val.2)
  have embedded : MeasurableEmbedding forward :=
    ((MeasurableEquiv.refl B).prodCongr
      (definition73PrintedHistoryRadiusResidualMeasurableEquiv
        (M := M) (d := d) epsilon)).measurableEmbedding.comp
      (measurableEmbedding_definition73PrintedHistoryResidual
        schedule hpath presentations epsilon)
  let weighted : B × R → ℝ := fun history =>
    ((definition73FixedBottomRadialJacobianProduct
      hpath presentations history.1 history.2)⁻¹ *
      definition73FixedBottomPrintedFluxProduct
        hpath presentations epsilon history.1 history.2).toReal * Q history
  have weightedMeasurable : Measurable weighted :=
    (((measurable_definition73FixedBottomRadialJacobianProduct
      (d := d) hpath presentations).inv.mul
        (measurable_definition73FixedBottomPrintedFluxProduct
          (d := d) hpath presentations epsilon)).ennreal_toReal).mul hQ
  let extended : B × R → ℝ := Function.extend forward
    (fun history : S => weighted history.val) (fun _ => 0)
  have extendedMeasurable : Measurable extended :=
    embedded.measurable_extend
      (weightedMeasurable.comp measurable_subtype_coe) measurable_const
  have same : (fun input : B × R =>
      definition73FixedBottomLiteralResidualCompactTest
        schedule hpath presentations epsilon input.1
        (fun outputs => Q (input.1, outputs)) input.2) = extended := by
    funext input
    by_cases member : input ∈ Set.range forward
    · obtain ⟨history, rfl⟩ := member
      rw [show extended (forward history) = weighted history.val from
        embedded.injective.extend_apply _ _ history]
      let coordinates := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
        schedule hpath presentations epsilon history.val.1
      have strict : history.val.2 ∈ coordinates.source := history.property
      have inTarget : coordinates history.val.2 ∈ coordinates.target :=
        coordinates.map_source strict
      change (if coordinates history.val.2 ∈ coordinates.target then
        ((definition73FixedBottomRadialJacobianProduct
            hpath presentations history.val.1 (coordinates.symm (coordinates history.val.2)))⁻¹ *
          definition73FixedBottomPrintedFluxProduct hpath presentations epsilon history.val.1
            (coordinates.symm (coordinates history.val.2))).toReal *
          Q (history.val.1, coordinates.symm (coordinates history.val.2)) else 0) = _
      rw [ite_eq_left inTarget, coordinates.left_inv strict]
    · have outside : input.2 ∉ definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon input.1 ''
            definition73FixedBottomPrintedStrictStratum hpath presentations input.1 := by
        rintro ⟨outputs, strict, sameResidual⟩
        apply member
        exact ⟨⟨(input.1, outputs), strict⟩, Prod.ext rfl sameResidual⟩
      change (if input.2 ∈ definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon input.1 ''
            definition73FixedBottomPrintedStrictStratum hpath presentations input.1 then
          _ else 0) = extended input
      rw [ite_eq_right outside]
      exact (Function.extend_apply'
        (fun history : S => weighted history.val) (fun _ : B × R => (0 : ℝ))
        input member).symm
  rw [same]
  exact extendedMeasurable

/-- Insert zero only in consumed O-vector slots. Measurability is on the
actual bottom/complement PRODUCT, not deduced from fiberwise AE facts. -/
theorem measurable_inverseTest_complement_joint
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (epsilon : ℝ)
    (Q : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ) (hQ : Measurable Q) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
        ComplementResidual hpath presentations selection d =>
      definition73FixedBottomLiteralResidualCompactTest
        schedule hpath presentations epsilon input.1
        (fun outputs => Q (input.1, outputs))
        (insertConsumedZero hpath presentations selection input.2)) :=
  (measurable_inverseTest_joint schedule hpath presentations epsilon Q hQ).comp
    (f := fun input : Definition73BottomEndPhaseConfiguration d M ×
      ComplementResidual hpath presentations selection d =>
      (input.1, insertConsumedZero hpath presentations selection input.2))
    (measurable_fst.prodMk
      ((continuous_insertConsumedZero (d := d) hpath presentations selection).measurable.comp
        measurable_snd))

end

end Boltzmann.Molecule.ActualResidualSliceJointMeasurability
