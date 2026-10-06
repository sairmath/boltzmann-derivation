module

public import Boltzmann.Estimates.Prop1213OriginalHalfDensity

/-!
# The present lower choice has its original physical boundary readers

Selected lines avoid every earlier thin fiber in the selected upper
physical layer. Hence the connected-line count vanishes above its zero
fiber, and the positive lower threshold forces zD strictly below it.
The present branch has a genuine positive physical predecessor, whose
line set, avoidance count and vStar are the existing original readers.
No legacy Definition1212 selector is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem not_intersects {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper M R gamma K)
    (z : ThinLayer M.data.layers.bounds) (above : (ThinLayer.mk upper.layerOne 0).Le z)
    (p : M.data.incidence.Line) (selected : p ∈ upper.lineSet) :
    ¬ M.data.incidence.LineIntersectsAtomSet (q1213HalfLowerRegion R z upper.zetaU) p := by
  rintro ⟨a, member, onLine⟩
  obtain ⟨below, low⟩ := Finset.mem_filter.mp member
  obtain ⟨retained, high⟩ := (R.mem_atomsThinIio upper.zetaU a).mp below
  have low := ThinLayer.le_trans above low
  have lowLayer : upper.layerOne.val < (M.data.layers.atomLayer a).val ∨
      (upper.layerOne.val = (M.data.layers.atomLayer a).val ∧ 0 ≤ R.index a) := low
  have highLayer : (M.data.layers.atomLayer a).val < upper.layerOne.val ∨
      ((M.data.layers.atomLayer a).val = upper.layerOne.val ∧ R.index a < upper.thinIndex) := high
  have same : M.data.layers.atomLayer a = upper.layerOne := Subtype.ext (by omega)
  have index : R.index a < upper.thinIndex := by omega
  have avoided : ∀ k < upper.thinIndex,
      ¬ M.data.incidence.LineIntersectsAtomSet (R.atomsAtThin ⟨upper.layerOne, k⟩) p :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp selected).1).2
  apply avoided (R.index a) index
  refine ⟨a, (R.mem_atomsAtThin _ a).mpr ⟨retained, ?_⟩, onLine⟩
  change ThinLayer.mk (M.data.layers.atomLayer a) (R.index a) = _
  rw [same]

/-- A positive actual vStar threshold puts the present lower choice
strictly below the upper physical layer, without an old selector premise. -/
theorem q1213_half_some_below_physical_upper {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper M R gamma K)
    (lower : q1213OriginalHalfLower upper) (six : 2 ≤ K.cSix)
    (z : ThinLayer M.data.layers.bounds) (chosen : lower.zetaD = some z) :
    z.Lt (ThinLayer.mk upper.layerOne 0) := by
  by_contra absent
  rw [ThinLayer.not_lt_iff_le] at absent
  have above := absent
  have zero : q1213HalfVStar upper z = 0 := by
    rw [q1213HalfVStar, q1213HalfConnectedLines, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p selected bad
    apply not_intersects upper z above p selected
    rcases bad with cyclic | ⟨q, _, _, connected⟩
    · exact ⟨cyclic.choose.val, cyclic.choose.property, cyclic.choose_spec.1⟩
    · exact LinesConnectedVia.first_intersects M.data.incidence _ connected
  have countPositive := (q1213_half_lower_density lower six).2.1
  have third : lower.rhoThird = q1213HalfVStar upper z := by
    rw [q1213OriginalHalfLower.rhoThird, chosen]
  rw [third, zero] at countPositive
  omega

/-- The present corrected-half branch uses exactly the same physical
predecessor, selected lines, avoidance and connected-line count as the
original combinatorial constructions. Their threshold record is not reused. -/
theorem q1213_half_some_original_boundary {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper M R gamma K)
    (lower : q1213OriginalHalfLower upper) (six : 2 ≤ K.cSix)
    (cap : ∀ atom, R.index atom ≤ gamma + 1)
    (z : ThinLayer M.data.layers.bounds) (chosen : lower.zetaD = some z) :
    ∃ below : AtomLayer M.data.layers.bounds,
      upper.boundary = some below ∧ below.val + 1 = upper.layerOne.val ∧
      upper.lineSet = definition1212LineSet M.data.layers R below upper.layerOne upper.thinIndex ∧
      q1213BoundaryUShift M R upper.boundary upper.layerOne (upper.thinIndex + 1) =
        layerSelectionUShift M.data.layers R below upper.layerOne (upper.thinIndex + 1) ∧
      lower.rhoThird = definition1212VStar R M.wellFormed.bondOrientation upper.lineSet
        (M.data.layers.linesCrossingAt below) z (layerSelectionZetaZero gamma below upper.zetaU) ∧
      z.Lt (ThinLayer.mk upper.layerOne 0) := by
  have boundary : ∃ below, upper.boundary = some below := by
    cases choice : upper.boundary with
    | none =>
      have adjacent := upper.adjacent
      rw [choice] at adjacent
      have first : upper.layerOne.val = 1 := by
        change 0 + 1 = upper.layerOne.val at adjacent
        omega
      have stopped := lower.stopping.mpr (Or.inl first)
      rw [chosen] at stopped
      cases stopped
    | some below => exact ⟨below, rfl⟩
  obtain ⟨below, boundary⟩ := boundary
  have adjacent : below.val + 1 = upper.layerOne.val := by
    have h := upper.adjacent
    rw [boundary] at h
    exact h
  refine ⟨below, boundary, adjacent, ?_, ?_, ?_, q1213_half_some_below_physical_upper upper lower six z chosen⟩
  · change q1213BoundaryLineSet M R upper.boundary upper.layerOne upper.thinIndex = _
    rw [boundary]
    rfl
  · rw [boundary]
    rfl
  · rw [q1213OriginalHalfLower.rhoThird, chosen]
    exact q1213_half_vStar_original upper below boundary cap z

end Boltzmann.HardSphere
