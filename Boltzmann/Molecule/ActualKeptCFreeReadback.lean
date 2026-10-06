module

public import Boltzmann.Molecule.ActualNormalCRecoveredStep
public import Boltzmann.Molecule.ActualNativeKeptFreeReadback

/-!
# Complete free-state retention on the actual kept-C native fiber

The mixed selected-word consumer must read every later selected flux from
the SAME current free state after a kept C step. The actual id/product/map
kernel supplies this retention, including all empty edges and real clocks.
Its mass is not divided out or assumed one; no ambient AE fact is moved to
a contact measure. This is the C counterpart of the existing O fiber laws.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualKeptCFreeReadback

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery ActualNativeKeptFreeReadback
open ActualNormalCRecoveredStep ActualMixedNormalAngularPrefix
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem ae_recovered_free
    (source : MoleculeData) (wf : source.WellFormed)
    (cut : Finset source.incidence.Atom) (full : source.IsFull) (d : ℕ)
    (native : Kernel
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf cut true).incidence)
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf cut false).incidence))
    [IsSFiniteKernel native]
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf cut true).incidence) :
    ∀ᵐ output ∂((Kernel.id.prod native).map
      (recoverOriginalCutPair source wf cut d)) state,
      freeReader source wf cut d output = state := by
  have bad : MeasurableSet {output :
      Definition73AllEdgeRealAssociatedVariables d source.incidence |
      ¬ freeReader source wf cut d output = state} :=
    (measurableSet_eq_fun (measurable_freeReader source wf cut d)
      measurable_const).compl
  rw [ae_iff, Kernel.map_apply' _
    (measurable_recoverOriginalCutPair source wf cut d) state bad,
    Kernel.id_prod_apply' native state
      (bad.preimage (measurable_recoverOriginalCutPair source wf cut d))]
  have empty : (Prod.mk state) ⁻¹'
      ((recoverOriginalCutPair source wf cut d) ⁻¹'
        {output | ¬ freeReader source wf cut d output = state}) = ∅ := by
    ext fixed
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      freeReader_recover_of_full source wf cut d full, not_true_eq_false]
  rw [empty, measure_empty]

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
  (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
  (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
    Finset.univ Finset.univ) (geometry : CGeometry source site) (d : ℕ) (epsilon : ℝ)

/-- Every actual kept TOP/FIRST or BOTTOM/LAST C fiber retains its complete
free input. This is a native-fiber assertion for every supplied free state. -/
theorem ae_stepKernel_freeReader
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence) :
    ∀ᵐ output ∂stepKernel source wf site full kind shape geometry d epsilon state,
      freeReader source wf (Finset.univ.erase site) d output = state := by
  unfold stepKernel
  exact ae_recovered_free source wf (Finset.univ.erase site) full d _ state

/-- An arbitrary joint downstream observation sees that SAME free input
inside the kept C kernel. In particular, a later selected weight may use
the free input without assuming that the current C fiber has unit mass. -/
theorem lintegral_stepKernel_joint_readback
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence)
    (F : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf (Finset.univ.erase site) true).incidence ×
      Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞) :
    (∫⁻ output, F (freeReader source wf (Finset.univ.erase site) d output, output)
      ∂stepKernel source wf site full kind shape geometry d epsilon state) =
      ∫⁻ output, F (state, output)
        ∂stepKernel source wf site full kind shape geometry d epsilon state := by
  apply lintegral_congr_ae
  filter_upwards [ae_stepKernel_freeReader source wf site full kind shape geometry d epsilon state]
    with output readback
  rw [readback]

end

end Boltzmann.Molecule.ActualKeptCFreeReadback
