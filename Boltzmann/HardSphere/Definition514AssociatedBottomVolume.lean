module

public import Boltzmann.HardSphere.Definition514AssociatedBottomCoordinates
public import Boltzmann.HardSphere.Proposition516Equation590LayeredConfiguration

/-!
# Ordinary bottom phase volume on all actual Definition-5.14 parts

Locked source: arXiv:2408.07818v3, the complete-component decomposition
preceding (5.58), used in (5.61), printed pp. 52--53; Definition 7.3(1), (4)
and Remark 7.4, printed pp. 64--65.

The already constructed actual bottom-coordinate measurable equivalence
preserves genuine finite-product phase Lebesgue volume. Its exact original
bottom-end dependent-sum equivalence is followed by finite dependent
currying. Both steps preserve ordinary product measures without probability
normalization; no nonempty-end or nonempty-part hypothesis is required.
The inverse and unrestricted nonnegative change-of-variables formula use
the SAME chart, including fixed and empty bottom ends.

This is ordinary ALL-bottom volume only. It does not identify all-edge
Lebesgue measure with a singular regular-contact measure, assert a
star-edge integration formula, or factor an associated operator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory
open scoped ENNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

-- Retain the actual finite carriers and the derived bottom-volume enumeration.
attribute [local instance 100] Fintype.ofFinite

/-- The actual original-to-component bottom chart preserves ordinary
product Lebesgue volume on every bottom end, including empty ends. -/
theorem measurePreserving_definition514AssociatedBottomMeasurableEquiv (d : ℕ) :
    MeasurePreserving (definition514AssociatedBottomMeasurableEquiv M Hprev d)
      volume volume := by
  have reindex := MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : M.1.data.incidence.BottomEnd => PhasePoint d)
    (definition514ComponentBottomEndFamilyEquiv M Hprev)
  have inverseReindex := MeasurePreserving.symm
    (MeasurableEquiv.piCongrLeft
      (fun _ : M.1.data.incidence.BottomEnd => PhasePoint d)
      (definition514ComponentBottomEndFamilyEquiv M Hprev)) reindex
  have curry := MeasureTheory.measurePreserving_finitePiCurry
    (fun (part : Option (Definition514SingleRoot M Hprev))
      (_ : (definition514ComponentPart M Hprev part).data.incidence.BottomEnd) =>
        (volume : Measure (PhasePoint d)))
  simp only [MeasureTheory.volume_pi] at inverseReindex ⊢
  exact curry.comp inverseReindex

/-- Assembling the actual component bottom phases back into the original
bottom carrier preserves the SAME genuine ordinary product volumes. -/
theorem measurePreserving_definition514AssociatedBottomMeasurableEquiv_symm (d : ℕ) :
    MeasurePreserving (definition514AssociatedBottomMeasurableEquiv M Hprev d).symm
      volume volume :=
  MeasurePreserving.symm (definition514AssociatedBottomMeasurableEquiv M Hprev d)
    (measurePreserving_definition514AssociatedBottomMeasurableEquiv M Hprev d)

/-- Nonnegative integration over all original bottom phases is exactly
integration over the actual component-bottom family. No measurability or
integrability premise is needed for this measurable-equivalence formula. -/
theorem lintegral_comp_definition514AssociatedBottomMeasurableEquiv (d : ℕ)
    (f : (∀ part : Option (Definition514SingleRoot M Hprev),
      Definition73BottomEndPhaseConfiguration d
        (definition514ComponentPart M Hprev part).data.incidence) → ℝ≥0∞) :
    (∫⁻ bottom, f (definition514AssociatedBottomMeasurableEquiv M Hprev d bottom)) =
      ∫⁻ componentBottoms, f componentBottoms := by
  exact (measurePreserving_definition514AssociatedBottomMeasurableEquiv M Hprev d
    ).lintegral_comp_emb
      (definition514AssociatedBottomMeasurableEquiv M Hprev d).measurableEmbedding f

end

end Boltzmann.HardSphere
