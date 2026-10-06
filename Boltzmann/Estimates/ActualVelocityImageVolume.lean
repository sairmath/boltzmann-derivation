module

public import Boltzmann.Estimates.ActualVelocityBoxCover
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Measurable velocity-image sets with the actual P9.9 volume budget


The finite cover is converted to an actual measurable subset of Euclidean
output space, not a box-count record. Each coordinate cube has Euclidean
volume one by the volume-preserving PiLp coordinate equivalence. Finite
subadditivity gives the original anisotropic product and logarithmic K
loss. The measurable set is chosen before concrete velocities.

The actual tagged input carrier and the displayed contraction are retained.
This does not construct the global selected-slot exploration map or identify
tagged repeated inputs with the paper's union G. All terminal components,
including empty ones, are kept. Both Euclidean dimensions may be zero.
-/

@[expose] public section

set_option autoImplicit false

namespace Boltzmann.Molecule.ActualVelocityImageVolume

open MeasureTheory Set Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open scoped BigOperators ENNReal

noncomputable section

private theorem finite_boxes_measurable_enclosure (F : ℕ)
    (boxes : Finset (Fin F → ℝ)) :
    ∃ Y : Set (EuclideanSpace ℝ (Fin F)), MeasurableSet Y ∧
      volume Y ≤ (boxes.card : ℝ≥0∞) ∧
      ∀ y : EuclideanSpace ℝ (Fin F),
        (∃ lower ∈ boxes, ∀ i, lower i ≤ y i ∧ y i < lower i + 1) → y ∈ Y := by
  let cube (lower : Fin F → ℝ) : Set (EuclideanSpace ℝ (Fin F)) :=
    WithLp.ofLp ⁻¹' Set.Icc lower (fun i => lower i + 1)
  have measurableCube (lower : Fin F → ℝ) : MeasurableSet (cube lower) :=
    measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin F)).measurable
  have volumeCube (lower : Fin F → ℝ) : volume (cube lower) = 1 := by
    dsimp only [cube]
    rw [(PiLp.volume_preserving_ofLp (Fin F)).measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi]
    simp only [add_sub_cancel_left, ENNReal.ofReal_one, Finset.prod_const_one]
  refine ⟨⋃ lower ∈ boxes, cube lower, ?_, ?_, ?_⟩
  · exact boxes.finite_toSet.measurableSet_biUnion (fun lower _ => measurableCube lower)
  · calc
      volume (⋃ lower ∈ boxes, cube lower) ≤ ∑ lower ∈ boxes, volume (cube lower) :=
        measure_biUnion_finset_le boxes cube
      _ = (boxes.card : ℝ≥0∞) := by simp only [volumeCube, Finset.sum_const, nsmul_one]
  · intro y covered
    obtain ⟨lower, member, inside⟩ := covered
    exact Set.mem_iUnion.mpr ⟨lower, Set.mem_iUnion.mpr ⟨member,
      ⟨fun i => (inside i).1, fun i => (inside i).2.le⟩⟩⟩

/-- An actual measurable Euclidean velocity-image set, with the original
radius product and unselected-component loss. Its construction is uniform
in all concrete input vectors for the displayed fixed contraction. -/
theorem exists_actual_tagged_velocity_image_volume
    (d : ℕ) (Cv L : ℝ) (large : 3 ≤ L)
    (threshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ L)
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))
    (positive : ∀ terminal ∈ selected,
      0 < (terminalData tree terminal).incidence.atomCount)
    (shapes : ∀ terminal : TerminalComponent tree, terminal ∉ selected →
      (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
        (terminalData tree terminal).incidence.atomCount = 0)
    (X : ↥data.incidence.endEdges → ℝ) (radiusOne : ∀ e, 1 ≤ X e) :
    let Bad := Σ terminal : ↥(Finset.univ \ selected),
      (terminalData tree terminal.1).incidence.Edge
    let Input := Fin d × (↥data.incidence.endEdges ⊕ Bad)
    let name := Fintype.equivFin Input
    ∀ P : EuclideanSpace ℝ (Fin (Fintype.card Input)) →L[ℝ]
        EuclideanSpace ℝ (Fin (d * selected.card)), ‖P‖ ≤ 1 →
      ∃ Y : Set (EuclideanSpace ℝ (Fin (d * selected.card))), MeasurableSet Y ∧
        volume Y ≤ ENNReal.ofReal
          (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ data.incidence.atomCount *
            L ^ ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
            ∏ e : ↥data.incidence.endEdges, X e ^ d) ∧
        ∀ x : EuclideanSpace ℝ (Fin (Fintype.card Input)),
          (∀ z : Input, |x (name z)| ≤ Sum.elim X (fun _ : Bad => L ^ Cv) z.2) →
          P x ∈ Y := by
  dsimp only
  intro P contractive
  obtain ⟨boxes, count, cover⟩ :=
    ActualVelocityBoxCover.exists_actual_tagged_velocity_box_cover d Cv L large threshold
      tree selected positive shapes X radiusOne P contractive
  obtain ⟨Y, measurableY, measureY, includes⟩ :=
    finite_boxes_measurable_enclosure (d * selected.card) boxes
  refine ⟨Y, measurableY, measureY.trans ?_, ?_⟩
  · exact_mod_cast ENNReal.ofReal_le_ofReal count
  · intro x bounds
    exact includes (P x) (cover x bounds)

end

end Boltzmann.Molecule.ActualVelocityImageVolume
