module

public import Boltzmann.Molecule.Definition73FixedBottomResidualDirac
public import Boltzmann.Molecule.Definition73PrintedResidualDirac
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Literal radius-minus-epsilon residual pullback

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.4),
and Proposition 7.5, printed pages 64--67. The previously constructed
residual coordinates retain the actual separation radius and use the
simultaneous target `(0, epsilon)`. Here the final real coordinate at every
actual atom is translated to radius-minus-epsilon, giving the literal
printed scalar residual and the all-zero target.

The finite measurable equivalence changes no vector residual or atom index.
On the unchanged strict subtype, composing the actual residual embedding
with this equivalence and pulling back the zero Dirac gives exactly the
previous prescribed-radius Dirac pullback. This uses the actual comap
composition theorem and inverse target, not an assumed measure identity
or a conclusion extracted from an ordinary-volume integral.

The independent residual-Dirac measure consequently has an exact expression
in the literal scalar-residual coordinates, with the same inverse radial
Jacobian and printed flux density. Translation also preserves the actual
derivative at every base point; the original strict condition then identifies
the literal-map absolute determinant with the already proved radial product.

All actual bottom phases, shared-edge readers, atom kinds, ordered phases,
real diameters, dimensions and empty atom cases are retained. No chronological,
physical, grazing, endpoint, arbitrary fixed-end, or full-paper Delta claim
is made, and no new volume or measure normalization is imposed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Translate only the real radial coordinate at every actual atom,
preserving its entire ordered vector-residual block. -/
def definition73PrintedHistoryRadiusResidualMeasurableEquiv (epsilon : ℝ) :
    (M.Atom → Definition73LocalPhaseTimeOutput d) ≃ᵐ
      (M.Atom → Definition73LocalPhaseTimeOutput d) :=
  MeasurableEquiv.piCongrRight fun _ : M.Atom ↦
    definition73PrintedRadiusResidualMeasurableEquiv epsilon

/-- The actual fixed-bottom map with the literal radius-minus-epsilon
coordinate. Its shared-edge incoming readers are those of the original map. -/
def definition73FixedBottomLiteralPrintedResidual
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    (M.Atom → Definition73LocalPhaseTimeOutput d) →
      (M.Atom → Definition73LocalPhaseTimeOutput d) :=
  definition73PrintedHistoryRadiusResidualMeasurableEquiv epsilon ∘
    definition73FixedBottomPrintedResidual hpath presentations epsilon bottom

/-- At each actual atom, the vector block is the original printed residual
and the scalar block is exactly separation norm minus epsilon. -/
theorem definition73FixedBottomLiteralPrintedResidual_apply
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) (atom : M.Atom) :
    definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom
        outputs atom =
      let incoming := (presentations atom).incomingPhasePair
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, outputs)).1
      (definition73PrintedVectorResidual (M.atomKind atom) epsilon
          ((outputs atom).2, incoming) (outputs atom).1,
        ‖incoming.1.1 - incoming.2.1 + (outputs atom).2 •
          (incoming.1.2 - incoming.2.2)‖ - epsilon) := rfl

/-- The actual zero-target pullback through the literal scalar-residual
map equals the original prescribed-radius pullback on the same strict subtype. -/
theorem comap_dirac_definition73FixedBottomLiteralPrintedResidual
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    (Measure.dirac (fun _ : M.Atom ↦ (0 : Definition73LocalPhaseTimeOutput d))).comap
        ((definition73FixedBottomPrintedStrictStratum hpath presentations bottom).domRestrict
          (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom)) =
      (Measure.dirac (fun _ : M.Atom ↦ ((0 : PhasePoint d × PhasePoint d), epsilon))).comap
        ((definition73FixedBottomPrintedStrictStratum hpath presentations bottom).domRestrict
          (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom)) := by
  let translation := definition73PrintedHistoryRadiusResidualMeasurableEquiv
    (M := M) (d := d) epsilon
  let original :=
    (definition73FixedBottomPrintedStrictStratum hpath presentations bottom).domRestrict
      (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom)
  have horiginal : MeasurableEmbedding original :=
    measurableEmbedding_definition73FixedBottomPrintedResidual
      schedule hpath presentations epsilon bottom
  have htarget :
      (Measure.dirac (fun _ : M.Atom ↦ (0 : Definition73LocalPhaseTimeOutput d))).comap
          translation =
        Measure.dirac (fun _ : M.Atom ↦ ((0 : PhasePoint d × PhasePoint d), epsilon)) := by
    rw [← translation.map_symm, Measure.map_dirac' translation.symm.measurable]
    congr 1
    funext atom
    change ((0 : PhasePoint d × PhasePoint d), (0 : ℝ) + epsilon) =
      ((0 : PhasePoint d × PhasePoint d), epsilon)
    exact Prod.ext rfl (zero_add epsilon)
  change (Measure.dirac (fun _ : M.Atom ↦ (0 : Definition73LocalPhaseTimeOutput d))).comap
      (translation ∘ original) =
    (Measure.dirac (fun _ : M.Atom ↦ ((0 : PhasePoint d × PhasePoint d), epsilon))).comap
      original
  rw [← Measure.comap_comap (f := original) (g := translation)
    (fun _ hs ↦ horiginal.measurableSet_image.mpr hs) translation.injective
    (fun _ hs ↦ translation.measurableSet_image.mpr hs)
    (Measure.dirac (fun _ : M.Atom ↦ (0 : Definition73LocalPhaseTimeOutput d))), htarget]

/-- The independently defined measure has exactly the literal zero-residual
pullback expression, with its original inverse Jacobian and printed flux. -/
theorem definition73FixedBottomResidualDiracMeasure_eq_literal_pullback
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom =
      Measure.map (Subtype.val :
        definition73FixedBottomPrintedStrictStratum hpath presentations bottom →
          (M.Atom → Definition73LocalPhaseTimeOutput d))
        (((Measure.dirac (fun _ : M.Atom ↦ (0 : Definition73LocalPhaseTimeOutput d))).comap
          ((definition73FixedBottomPrintedStrictStratum hpath presentations bottom).domRestrict
            (definition73FixedBottomLiteralPrintedResidual
              hpath presentations epsilon bottom))).withDensity
          (fun outputs ↦
            (definition73FixedBottomRadialJacobianProduct
              hpath presentations bottom outputs.1)⁻¹ *
            definition73FixedBottomPrintedFluxProduct
              hpath presentations epsilon bottom outputs.1)) := by
  rw [comap_dirac_definition73FixedBottomLiteralPrintedResidual
    schedule hpath presentations epsilon bottom]
  rfl

/-- Subtracting the fixed radial target leaves the actual derivative
unchanged at every base point, without a supplied differentiability premise. -/
theorem fderiv_definition73FixedBottomLiteralPrintedResidual
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) :
    fderiv ℝ (definition73FixedBottomLiteralPrintedResidual
        hpath presentations epsilon bottom) outputs =
      fderiv ℝ (definition73FixedBottomPrintedResidual
        hpath presentations epsilon bottom) outputs := by
  have htranslation : definition73FixedBottomLiteralPrintedResidual
      hpath presentations epsilon bottom =
      fun current ↦ definition73FixedBottomPrintedResidual
        hpath presentations epsilon bottom current -
        (fun _ : M.Atom ↦ ((0 : PhasePoint d × PhasePoint d), epsilon)) := by
    funext current atom
    apply Prod.ext
    · exact (sub_zero _).symm
    · rfl
  rw [htranslation]
  exact fderiv_sub_const _

/-- On the original strict stratum, the actual literal-map absolute
determinant is the same positive finite radial Jacobian product. -/
theorem ofReal_abs_det_fderiv_definition73FixedBottomLiteralPrintedResidual
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (hstrict : outputs ∈ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom) :
    ENNReal.ofReal |(fderiv ℝ (definition73FixedBottomLiteralPrintedResidual
      hpath presentations epsilon bottom) outputs).det| =
      definition73FixedBottomRadialJacobianProduct hpath presentations bottom outputs := by
  rw [fderiv_definition73FixedBottomLiteralPrintedResidual]
  exact schedule.ofReal_abs_det_fderiv_definition73FixedBottomPrintedResidual
    hpath presentations epsilon bottom outputs hstrict

end

end Boltzmann.Molecule
