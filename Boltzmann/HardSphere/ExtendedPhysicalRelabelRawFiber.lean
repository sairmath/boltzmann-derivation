module

public import Boltzmann.HardSphere.ExtendedAESelectionIndependence

/-!
# Conjugacy on literal raw fibers from two null-image laws

The input-AE conjugacy of two maps does not by itself identify their
raw fibers. This module invokes `ae_rawFiber_equiv_of_nullImages` for the
map and its conjugate. Both forward null-image laws discard the images
of every exceptional original input. The resulting equivalence retains
the exact relabeling of each original point in both directions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set

noncomputable section

/-- An exact conjugate fiber is the original fiber at the relabeled
output; the forward and inverse maps are the original relabeling. -/
def conjugatedRawFiberEquiv
    {α : Type*} (selected : α → α) (relabel : α ≃ α) (output : α) :
    {initial // relabel.symm (selected (relabel initial)) = output} ≃
      {initial // selected initial = relabel output} where
  toFun initial := ⟨relabel initial.1, by
    have equal := congrArg relabel initial.property
    simpa only [Equiv.apply_symm_apply] using equal⟩
  invFun initial := ⟨relabel.symm initial.1, by
    simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
      congrArg relabel.symm initial.property⟩
  left_inv initial := Subtype.ext (relabel.symm_apply_apply initial.1)
  right_inv initial := Subtype.ext (relabel.apply_symm_apply initial.1)

/-- AE conjugacy gives an actual relabeling equivalence of the raw
fibers after BOTH maps' null images have been removed. The conclusion
controls every original preimage, including any exceptional input. -/
theorem ae_rawFiber_equiv_of_ae_conjugacy
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (selected : α → α) (relabel : α ≃ α)
    (commutes : ∀ᵐ initial ∂μ,
      selected (relabel initial) = relabel (selected initial))
    (selectedNull : ∀ exceptional : Set α, μ exceptional = 0 →
      μ (selected '' exceptional) = 0)
    (relabelNull : ∀ exceptional : Set α, μ exceptional = 0 →
      μ (relabel '' exceptional) = 0)
    (inverseNull : ∀ exceptional : Set α, μ exceptional = 0 →
      μ (relabel.symm '' exceptional) = 0) :
    ∀ᵐ output ∂μ, ∃ equiv :
      {initial // selected initial = output} ≃
        {initial // selected initial = relabel output},
      (∀ initial, (equiv initial).1 = relabel initial.1) ∧
        (∀ initial, (equiv.symm initial).1 = relabel.symm initial.1) := by
  let conjugate : α → α := fun initial => relabel.symm (selected (relabel initial))
  have equal : selected =ᵐ[μ] conjugate := by
    filter_upwards [commutes] with initial agrees
    simpa only [conjugate, Equiv.symm_apply_apply] using
      (congrArg relabel.symm agrees).symm
  have conjugateNull (exceptional : Set α) (null : μ exceptional = 0) :
      μ (conjugate '' exceptional) = 0 := by
    have result := inverseNull (selected '' (relabel '' exceptional))
      (selectedNull (relabel '' exceptional) (relabelNull exceptional null))
    simpa only [Set.image_image, Function.comp_def] using result
  filter_upwards [ae_rawFiber_equiv_of_nullImages μ μ selected conjugate
    equal selectedNull conjugateNull] with output original
  obtain ⟨same, forward, inverse⟩ := original
  let relabeled := conjugatedRawFiberEquiv selected relabel output
  refine ⟨same.trans relabeled, ?_, ?_⟩
  · intro initial
    exact congrArg relabel (forward initial)
  · intro initial
    exact inverse (relabeled.symm initial)

end

end Boltzmann.Molecule
