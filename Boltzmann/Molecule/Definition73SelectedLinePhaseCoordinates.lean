module

public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization
public import Mathlib.Logic.Equiv.Set

/-!
# Exact selected-line coordinates in ordinary all-line phase volume

Locked source: arXiv:2408.07818v3, Definition 3.1(2), Definition
7.3(1), and Remark 7.4(1), printed pages 26 and 64--65. The carrier
contains every ORIGINAL particle line, including lines with no atoms.
An injective selection gives precisely its named phase coordinates;
the complementary carrier is the literal complement of its actual range.

The chart first splits the original coordinates by range membership,
then reindexes the selected range through the genuine equivalence
`Equiv.ofInjective`. The inverse uses that same equivalence, not a
supplied alignment or an arbitrarily chosen different representation.
Only the ordinary volume theorem needs a finite selected index carrier.
Its product-volume identity has scalar one, with actual phase-volume
sigma-finiteness derived internally. Empty selections, empty complements,
zero dimension and original empty particle lines are all retained.

This is REFERENCE volume factorization. It does not assert independence
or absolute continuity of an actual live, history or contact measure,
nor any four-line contact or simultaneous-time nullity application.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ} {J : Type*}

/-- Selected phase coordinates in their original index order, together
with every original phase outside the actual selected range. -/
def definition73SelectedLinePhaseMeasurableEquiv
    (selected : J → M.Line) (hinjective : Function.Injective selected) :
    Definition73LinePhaseConfiguration d M ≃ᵐ
      (J → PhasePoint d) ×
        ({line : M.Line // line ∉ Set.range selected} → PhasePoint d) :=
  (MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : M.Line ↦ PhasePoint d) (fun line ↦ line ∈ Set.range selected)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft
        (fun _ : Set.range selected ↦ PhasePoint d)
        (Equiv.ofInjective selected hinjective)).symm
      (MeasurableEquiv.refl
        ({line : M.Line // line ∉ Set.range selected} → PhasePoint d)))

/-- Every forward coordinate is the literal selected or complementary
original line reader; no phase transport occurs. -/
theorem definition73SelectedLinePhaseMeasurableEquiv_apply
    (selected : J → M.Line) (hinjective : Function.Injective selected)
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73SelectedLinePhaseMeasurableEquiv selected hinjective phases =
      ((fun index ↦ phases (selected index)),
        fun line : {line : M.Line // line ∉ Set.range selected} ↦ phases line.1) := rfl

/-- The inverse reads the unique actual selected index on the selected
range, and otherwise reads the unchanged literal complementary coordinate. -/
theorem definition73SelectedLinePhaseMeasurableEquiv_symm_apply
    (selected : J → M.Line) (hinjective : Function.Injective selected)
    (coordinates : (J → PhasePoint d) ×
      ({line : M.Line // line ∉ Set.range selected} → PhasePoint d))
    (line : M.Line) :
    (definition73SelectedLinePhaseMeasurableEquiv selected hinjective).symm coordinates line =
      if member : line ∈ Set.range selected then
        coordinates.1 ((Equiv.ofInjective selected hinjective).symm ⟨line, member⟩)
      else coordinates.2 ⟨line, member⟩ := by
  have readers := (definition73SelectedLinePhaseMeasurableEquiv selected hinjective).apply_symm_apply
    coordinates
  rw [definition73SelectedLinePhaseMeasurableEquiv_apply] at readers
  by_cases member : line ∈ Set.range selected
  · simpa only [dite_eq_left member, Equiv.apply_ofInjective_symm] using
      congrFun (congrArg Prod.fst readers)
        ((Equiv.ofInjective selected hinjective).symm ⟨line, member⟩)
  · simpa only [dite_eq_right member] using
      congrFun (congrArg Prod.snd readers) ⟨line, member⟩

/-- Ordinary ALL-line phase volume is exactly the selected finite-product
volume times the complementary product volume, with no extra scalar. -/
theorem measurePreserving_definition73SelectedLinePhaseMeasurableEquiv [Fintype J]
    (selected : J → M.Line) (hinjective : Function.Injective selected) :
    MeasurePreserving (definition73SelectedLinePhaseMeasurableEquiv (d := d) selected hinjective)
      (volume : Measure (Definition73LinePhaseConfiguration d M))
      ((volume : Measure (J → PhasePoint d)).prod
        (volume : Measure
          ({line : M.Line // line ∉ Set.range selected} → PhasePoint d))) := by
  -- Match the actual subtype split's finite range carrier, rather than
  -- selecting a second Fintype instance from the finite source J.
  letI : Fintype (Set.range selected) :=
    Subtype.fintype (fun line : M.Line ↦ line ∈ Set.range selected)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Set.range selected → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure
      ({line : M.Line // line ∉ Set.range selected} → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have split := volume_preserving_piEquivPiSubtypeProd
    (fun _ : M.Line ↦ PhasePoint d) (fun line ↦ line ∈ Set.range selected)
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : Set.range selected ↦ PhasePoint d)
    (Equiv.ofInjective selected hinjective)).symm _
  exact (reindex.prod (MeasurePreserving.id (volume : Measure
    ({line : M.Line // line ∉ Set.range selected} → PhasePoint d)))).comp split

end

end Boltzmann.Molecule
