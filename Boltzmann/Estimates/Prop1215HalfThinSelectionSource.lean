module

public import Boltzmann.Estimates.Prop1215ThinSelectionCountingCore

/-!
# Actual half selection supplies the thin combinatorial inputs

The same positive physical boundary and actual selected lines supply every
(12.24)-(12.25) field used in S1/S2/S3 counting. The lower choice, upper
fiber, selected lines, boundary lines and rhoThird are all unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- In the present lower branch, the actual half-selector supplies the
thin hypotheses of the existing combinatorial counting proof, with exact
readers for every original set and density consumed downstream. -/
theorem q1215_actual_half_thin_choice
    {N : LabeledMolecule} {R : N.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    (upper : q1213OriginalHalfUpper N R gamma K) (choice : q1213OriginalHalfLower upper)
    (six : 2 ≤ K.cSix) (cap : ∀ atom, R.index atom ≤ gamma + 1)
    (lower : ThinLayer N.data.layers.bounds) (selected : choice.zetaD = some lower) :
    ∃ sel : q1215ThinChoice N.data.layers N.wellFormed.bondOrientation R gamma K,
      sel.zetaD = some lower ∧ sel.upper.zetaU = upper.zetaU ∧
      sel.upper.lineSet = upper.lineSet ∧
      N.data.layers.linesCrossingAt sel.upper.layerBelow = q1213BoundaryLines N upper.boundary ∧
      sel.rhoThird = choice.rhoThird := by
  obtain ⟨below, boundary, adjacent, lines, _shift, _third, _physical⟩ :=
    q1213_half_some_original_boundary upper choice six cap lower selected
  let up : q1215ThinUpper N.data.layers N.wellFormed.bondOrientation R gamma K := {
    layerBelow := below
    layerOne := upper.layerOne
    layerBelow_succ := adjacent
    thinIndex := upper.thinIndex
    thinIndex_le := upper.thinIndex_le
    u_ge := by
      have bound := upper.u_ge
      simpa only [boundary, q1213BoundaryUShift, q1213BoundaryCount, q1213BoundaryLines,
        q1213BoundaryAvoiding, layerSelectionCrossingCount, layerSelectionUShift, layerSelectionAvoiding] using bound
    u_lt := by
      have bound := upper.u_lt
      simpa only [boundary, q1213BoundaryUShift, q1213BoundaryCount, q1213BoundaryLines,
        q1213BoundaryAvoiding, layerSelectionCrossingCount, layerSelectionUShift, layerSelectionAvoiding] using bound }
  have upperReader : up.zetaU = upper.zetaU := rfl
  have lineReader : up.lineSet = upper.lineSet := lines.symm
  have secondReader : up.rhoSecond = upper.rhoSecond := congrArg Finset.card lineReader
  have starReader (z : ThinLayer N.data.layers.bounds) : up.vStar z = q1213HalfVStar upper z := by
    change definition1212VStar R N.wellFormed.bondOrientation up.lineSet
      (N.data.layers.linesCrossingAt below) z (layerSelectionZetaZero gamma below up.zetaU) = _
    rw [lineReader, upperReader]
    exact (q1213_half_vStar_original upper below boundary cap z).symm
  let sel : q1215ThinChoice N.data.layers N.wellFormed.bondOrientation R gamma K := {
    upper := up
    zetaD := choice.zetaD
    zetaD_index_lt := choice.index_lt
    zetaD_le := by
      intro z chosen
      exact layerSelection_le_zetaZero_of_lt adjacent (choice.index_lt z chosen) (choice.below z chosen)
    v_ge := by
      intro z chosen
      rw [secondReader, starReader]
      exact choice.v_ge z chosen
    v_lt := by
      intro z chosen xi index after before
      rw [secondReader, starReader]
      exact choice.v_lt z chosen xi index after (ThinLayer.lt_of_le_of_lt before up.zetaZero_lt) }
  refine ⟨sel, selected, upperReader, lineReader, ?_, ?_⟩
  · change N.data.layers.linesCrossingAt below = _
    rw [boundary]
    rfl
  · dsimp only [q1215ThinChoice.rhoThird, sel]
    rw [q1213OriginalHalfLower.rhoThird, selected]
    exact starReader lower

end Boltzmann.HardSphere
