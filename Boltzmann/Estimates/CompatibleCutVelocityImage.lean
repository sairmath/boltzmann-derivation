module

public import Boltzmann.Estimates.ActualVelocityImageVolume

/-!
# Measurable velocity images on the compatible-contraction input carrier


The actual contraction uses every edge of terminals satisfying `t ∉ selected`.
The existing image theorem uses the definitionally different finite carrier
`univ \ selected`. An explicit dependent equivalence retains the terminal
and edge names. Its finite-coordinate permutation is a linear isometry,
so precomposing the supplied contraction preserves its operator-norm bound.

The measurable output set and its quantitative volume bound are unchanged.
Original end radii and all bad-edge bounds are transported pointwise. No
bad or empty terminal is discarded, and no equality with the paper's
untagged input union is asserted. Both Euclidean dimensions may be zero.
This adapter does not assume or prove actual-source compatibility.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompatibleCutVelocityImage

open MeasureTheory Set Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open scoped BigOperators ENNReal

noncomputable section

/-- The actual measurable velocity-image bound on precisely the input
carrier used by the compatible selected contraction. The set is chosen
before concrete input vectors, with the original radius product and loss. -/
theorem exists_compatible_tagged_velocity_image_volume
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
    let Bad := Σ terminal : {t : TerminalComponent tree // t ∉ selected},
      (terminalData tree terminal.val).incidence.Edge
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
  classical
  dsimp only
  intro P contractive
  let OldBad := Σ terminal : ↥(Finset.univ \ selected),
    (terminalData tree terminal.val).incidence.Edge
  let Bad := Σ terminal : {t : TerminalComponent tree // t ∉ selected},
    (terminalData tree terminal.val).incidence.Edge
  let oldInput := Fin d × (↥data.incidence.endEdges ⊕ OldBad)
  let Input := Fin d × (↥data.incidence.endEdges ⊕ Bad)
  let oldName := Fintype.equivFin oldInput
  let name := Fintype.equivFin Input
  let badEquiv : OldBad ≃ Bad :=
    { toFun := fun z => ⟨⟨z.1.val, (Finset.mem_sdiff.mp z.1.property).2⟩, z.2⟩
      invFun := fun z =>
        ⟨⟨z.1.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, z.1.property⟩⟩, z.2⟩
      left_inv := by rintro ⟨⟨t, ht⟩, e⟩; rfl
      right_inv := by rintro ⟨⟨t, ht⟩, e⟩; rfl }
  let inputEquiv : oldInput ≃ Input :=
    Equiv.prodCongr (Equiv.refl (Fin d))
      (Equiv.sumCongr (Equiv.refl ↥data.incidence.endEdges) badEquiv)
  let finEquiv : Fin (Fintype.card oldInput) ≃ Fin (Fintype.card Input) :=
    oldName.symm.trans (inputEquiv.trans name)
  let U : EuclideanSpace ℝ (Fin (Fintype.card oldInput)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Fintype.card Input)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finEquiv
  have pulledContractive : ‖P.comp U.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖P (U x)‖ ≤ 1 * ‖x‖
    calc
      ‖P (U x)‖ ≤ ‖P‖ * ‖U x‖ := P.le_opNorm (U x)
      _ ≤ 1 * ‖U x‖ := mul_le_mul_of_nonneg_right contractive (norm_nonneg _)
      _ = 1 * ‖x‖ := by rw [U.norm_map]
  obtain ⟨Y, measurableY, volumeY, includes⟩ :=
    ActualVelocityImageVolume.exists_actual_tagged_velocity_image_volume
      d Cv L large threshold tree selected positive shapes X radiusOne
        (P.comp U.toContinuousLinearMap) pulledContractive
  refine ⟨Y, measurableY, volumeY, ?_⟩
  intro x bounds
  have coordinate (z : oldInput) :
      (U.symm x) (oldName z) = x (name (inputEquiv z)) := by
    change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finEquiv).symm x (oldName z) = _
    rw [LinearIsometryEquiv.piLpCongrLeft_symm]
    change x (name (inputEquiv (oldName.symm (oldName z)))) = _
    rw [oldName.symm_apply_apply]
  have sameRadius (z : oldInput) :
      Sum.elim X (fun _ : Bad => L ^ Cv) (inputEquiv z).2 =
        Sum.elim X (fun _ : OldBad => L ^ Cv) z.2 := by
    rcases z with ⟨i, e | bad⟩ <;> rfl
  have oldBounds : ∀ z : oldInput,
      |(U.symm x) (oldName z)| ≤ Sum.elim X (fun _ : OldBad => L ^ Cv) z.2 := by
    intro z
    rw [coordinate]
    exact (bounds (inputEquiv z)).trans_eq (sameRadius z)
  have covered := includes (U.symm x) oldBounds
  change P (U (U.symm x)) ∈ Y at covered
  simpa only [U.apply_symm_apply] using covered

end

end Boltzmann.Molecule.CompatibleCutVelocityImage
