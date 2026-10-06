module

public import Boltzmann.Molecule.Definition814ActualCutStarVectorSplit
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Native volume splitting on the actual untouched original star edges

The ActualCutStarVectorSplit allocation partitions the literal untouched original integrated
edges into their actual free and fixed complete-component outputs. The
complement of the true allocation is identified explicitly with the false
allocation, preserving the original edge itself. The resulting measurable
equivalence is the actual restriction pair, not an arbitrary equal-cardinal
reindexing.

Its native phase volume is exactly free volume times fixed volume. Tonelli
therefore gives the same arbitrary jointly measurable nonnegative test
function, with the free block outermost. Empty blocks and dimension zero
need no separate nonemptiness premise. Original fixed-end parameters are
not in this integrated carrier. No contact/radial measure or full source
law is identified here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.UntouchedStarVolumeSplit

open Classical MeasureTheory
open RawIncidence.OvSegment OriginalVectorChart GeneralCutStarData
open ActualCutStarVectorSplit
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) (d : ℕ)

local notation "hp" => wellFormed.linePathWellFormed
local notation "Untouched" => OriginalUntouchedStar hp selection
local notation "Free" => UntouchedOnSide data wellFormed selection true
local notation "Fixed" => UntouchedOnSide data wellFormed selection false
local notation "sideOf" => fun edge : Untouched =>
  OriginalStarSide data wellFormed selection
    (originalStarBlockEquiv hp selection (Sum.inl edge))

/-- The Boolean complement is the literal fixed-output edge carrier,
with the original untouched edge unchanged. -/
def untouchedFalseEquiv :
    {edge : Untouched // ¬ sideOf edge = true} ≃ Fixed :=
  Equiv.subtypeEquivRight (fun edge => by
    change (¬ sideOf edge = true) ↔ sideOf edge = false
    cases sideOf edge <;> simp)

theorem untouchedFalseEquiv_val
    (edge : {edge : Untouched // ¬ sideOf edge = true}) :
    (untouchedFalseEquiv data wellFormed selection edge).val = edge.val := rfl

/-- Transport only through the explicit identity-on-edges complement
equivalence. No phase coordinate is translated or rescaled. -/
def untouchedFalsePhaseEquiv :
    ({edge : Untouched // ¬ sideOf edge = true} → PhasePoint d) ≃ᵐ
      (Fixed → PhasePoint d) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fixed => PhasePoint d)
    (untouchedFalseEquiv data wellFormed selection)

/-- The simultaneous actual free/fixed restriction map. -/
def untouchedPhaseSplit :
    (Untouched → PhasePoint d) ≃ᵐ
      ((Free → PhasePoint d) × (Fixed → PhasePoint d)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Untouched => PhasePoint d) (fun edge => sideOf edge = true)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
        (untouchedFalsePhaseEquiv data wellFormed selection d))

theorem untouchedPhaseSplit_apply (phases : Untouched → PhasePoint d) :
    untouchedPhaseSplit data wellFormed selection d phases =
      ((fun edge : Free => phases edge.val), fun edge : Fixed => phases edge.val) := by
  apply Prod.ext
  · rfl
  · funext edge
    obtain ⟨original, rfl⟩ :=
      (untouchedFalseEquiv data wellFormed selection).surjective edge
    change MeasurableEquiv.piCongrLeft (fun _ : Fixed => PhasePoint d)
        (untouchedFalseEquiv data wellFormed selection)
        (fun source => phases source.val)
        (untouchedFalseEquiv data wellFormed selection original) = phases original.val
    rw [MeasurableEquiv.piCongrLeft_apply_apply]

/-- Reassembly reads every original free coordinate back literally. -/
theorem untouchedPhaseSplit_symm_free
    (free : Free → PhasePoint d) (fixed : Fixed → PhasePoint d) (edge : Free) :
    (untouchedPhaseSplit data wellFormed selection d).symm (free, fixed) edge.val =
      free edge := by
  have readers :=
    (untouchedPhaseSplit data wellFormed selection d).apply_symm_apply (free, fixed)
  rw [untouchedPhaseSplit_apply] at readers
  exact congrFun (congrArg Prod.fst readers) edge

/-- Reassembly reads every original fixed-output coordinate back literally;
these are integrated star edges, not inherited fixed-end parameters. -/
theorem untouchedPhaseSplit_symm_fixed
    (free : Free → PhasePoint d) (fixed : Fixed → PhasePoint d) (edge : Fixed) :
    (untouchedPhaseSplit data wellFormed selection d).symm (free, fixed) edge.val =
      fixed edge := by
  have readers :=
    (untouchedPhaseSplit data wellFormed selection d).apply_symm_apply (free, fixed)
  rw [untouchedPhaseSplit_apply] at readers
  exact congrFun (congrArg Prod.snd readers) edge

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance untouchedSideVolume_sigmaFinite (side : Bool) :
    SigmaFinite (volume : Measure
      (UntouchedOnSide data wellFormed selection side → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- The literal edge partition preserves native volume with coefficient
one, including when either actual component block is empty. -/
theorem measurePreserving_untouchedPhaseSplit :
    MeasurePreserving (untouchedPhaseSplit data wellFormed selection d)
      (volume : Measure (Untouched → PhasePoint d))
      ((volume : Measure (Free → PhasePoint d)).prod
        (volume : Measure (Fixed → PhasePoint d))) := by
  letI : SigmaFinite (volume : Measure
      ({edge : Untouched // ¬ sideOf edge = true} → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have split := volume_preserving_piEquivPiSubtypeProd
    (fun _ : Untouched => PhasePoint d) (fun edge => sideOf edge = true)
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : Fixed => PhasePoint d) (untouchedFalseEquiv data wellFormed selection)
  exact ((MeasurePreserving.id (volume : Measure (Free → PhasePoint d))).prod
    reindex).comp split

theorem volume_map_untouchedPhaseSplit :
    (volume : Measure (Untouched → PhasePoint d)).map
        (untouchedPhaseSplit data wellFormed selection d) =
      (volume : Measure (Free → PhasePoint d)).prod
        (volume : Measure (Fixed → PhasePoint d)) :=
  (measurePreserving_untouchedPhaseSplit data wellFormed selection d).map_eq

/-- The SAME joint test function is integrated first against actual fixed
output volume, then actual free output volume. There is no assumed product
law: the preceding native-volume theorem constructs the exact equality. -/
theorem lintegral_untouchedPhaseSplit
    {Q : ((Free → PhasePoint d) × (Fixed → PhasePoint d)) → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ phases, Q (untouchedPhaseSplit data wellFormed selection d phases)
        ∂(volume : Measure (Untouched → PhasePoint d)) =
      ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂(volume : Measure (Fixed → PhasePoint d))
        ∂(volume : Measure (Free → PhasePoint d)) := by
  exact (measurePreserving_untouchedPhaseSplit data wellFormed selection d).lintegral_comp hQ
    |>.trans (lintegral_prod Q hQ.aemeasurable)

/-- The original tuple test can equivalently be evaluated on the exact
reassembled source tuple, retaining every original integrated label. -/
theorem lintegral_untouchedPhaseSplit_symm
    {F : (Untouched → PhasePoint d) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ phases, F phases ∂(volume : Measure (Untouched → PhasePoint d)) =
      ∫⁻ free, ∫⁻ fixed,
        F ((untouchedPhaseSplit data wellFormed selection d).symm (free, fixed))
        ∂(volume : Measure (Fixed → PhasePoint d))
        ∂(volume : Measure (Free → PhasePoint d)) := by
  simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using
    lintegral_untouchedPhaseSplit data wellFormed selection d
      (hF.comp (untouchedPhaseSplit data wellFormed selection d).symm.measurable)

end

end Boltzmann.Molecule.UntouchedStarVolumeSplit
