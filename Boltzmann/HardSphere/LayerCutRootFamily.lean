module

public import Boltzmann.HardSphere.LayerCutFQualification
public import Boltzmann.HardSphere.Equation588ExactRegularPregluingData

/-!
# Literal physical indices and root family of the actual temporal cuts

A supplied source-exact regular representative on [1, ell] determines the
entire positive physical-layer carrier by an explicit equivalence. At zero,
the root family is exactly the labels of original initial-linked lines;
at positive indices it is the exact original crossing-label image. Its
terminal value is the original root-label set, without relabeling.

The actual qualified pieces use the identical absolute cap pair from
Proposition 3.25. Source: Definitions 3.18--3.20, printed pages 31--32,
Definition 5.7, pages 40--42, and (5.87)--(5.88), pages 57--58. No root
descent, coherent sequence, gluing inverse or quotient descent is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- A positive local index names the identical original physical layer. -/
def layerCutSourcePhysicalLayer (k : PositiveCumulantLayerIndex ell.1) :
    AtomLayer M.data.layers.bounds :=
  ⟨k.1, by
    rw [representative.1, representative.2.1]
    exact k.2⟩

@[simp] theorem layerCutSourcePhysicalLayer_val
    (k : PositiveCumulantLayerIndex ell.1) :
    (layerCutSourcePhysicalLayer parameters ell M representative k).1 = k.1 := rfl

/-- Complete equivalence of the positive paper index and original physical
layers; both directions preserve the actual natural-number index. -/
def layerCutPhysicalLayerEquiv :
    PositiveCumulantLayerIndex ell.1 ≃ AtomLayer M.data.layers.bounds where
  toFun := layerCutSourcePhysicalLayer parameters ell M representative
  invFun := fun layer => ⟨layer.1, by
    exact Finset.mem_Icc.mpr
      ⟨representative.1.symm.trans_le layer.lower_le,
        layer.le_upper.trans_eq representative.2.1⟩⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => Subtype.ext rfl

@[simp] theorem layerCutPhysicalLayerEquiv_apply
    (k : PositiveCumulantLayerIndex ell.1) :
    layerCutPhysicalLayerEquiv parameters ell M representative k =
      layerCutSourcePhysicalLayer parameters ell M representative k := rfl

@[simp] theorem layerCutPhysicalLayerEquiv_symm_val
    (layer : AtomLayer M.data.layers.bounds) :
    ((layerCutPhysicalLayerEquiv parameters ell M representative).symm layer).1 =
      layer.1 := rfl

/-- The terminal positive index names the actual original top physical layer. -/
@[simp] theorem layerCutSourcePhysicalLayer_terminal :
    layerCutSourcePhysicalLayer parameters ell M representative
        (equation587TerminalPositiveLayer ell) = M.data.layers.bounds.top := by
  apply Subtype.ext
  exact representative.2.1.symm

/-- The first positive index names the actual original bottom physical layer. -/
@[simp] theorem layerCutSourcePhysicalLayer_first :
    layerCutSourcePhysicalLayer parameters ell M representative
        (equation588FirstPositiveLayer ell) = M.data.layers.bounds.bottom := by
  apply Subtype.ext
  exact representative.1.symm

/-- A selected physical layer is the original bottom exactly at index one. -/
theorem layerCutSourcePhysicalLayer_eq_bottom_iff
    (k : PositiveCumulantLayerIndex ell.1) :
    layerCutSourcePhysicalLayer parameters ell M representative k =
        M.data.layers.bounds.bottom ↔ k.1 = 1 := by
  constructor
  · intro equal
    exact (congrArg Subtype.val equal).trans representative.1
  · intro one
    apply Subtype.ext
    exact one.trans representative.1.symm

/-- The literal family H0,...,H_ell, including exactly original initial-link
support at zero and all original crossing labels at positive layers. -/
def layerCutRootFamily (k : CumulantLayerIndex ell.1) : Finset ℕ :=
  if positive : 1 ≤ k.1 then
    (M.data.layers.linesCrossingAt
      (layerCutSourcePhysicalLayer parameters ell M representative
        ⟨k.1, Finset.mem_Icc.mpr ⟨positive, (Finset.mem_Icc.mp k.2).2⟩⟩)).image M.labels
  else initialLinkLabelSet M

/-- The original initial links determine the literal zero-index root set. -/
@[simp] theorem layerCutRootFamily_zero :
    layerCutRootFamily parameters ell M representative
        (equation588ZeroRootIndex ell) = initialLinkLabelSet M := by
  simp [layerCutRootFamily, equation588ZeroRootIndex]

/-- At every positive index the family keeps exactly the full crossing image. -/
theorem layerCutRootFamily_of_pos (k : CumulantLayerIndex ell.1)
    (positive : 1 ≤ k.1) :
    layerCutRootFamily parameters ell M representative k =
      (M.data.layers.linesCrossingAt
        (layerCutSourcePhysicalLayer parameters ell M representative
          ⟨k.1, Finset.mem_Icc.mpr ⟨positive, (Finset.mem_Icc.mp k.2).2⟩⟩)).image M.labels := by
  simp only [layerCutRootFamily, dite_eq_left positive]

/-- The root index attached to an actual piece has its original crossing labels. -/
@[simp] theorem layerCutRootFamily_current
    (k : PositiveCumulantLayerIndex ell.1) :
    layerCutRootFamily parameters ell M representative
        (equation587CurrentRootIndex k) =
      (M.data.layers.linesCrossingAt
        (layerCutSourcePhysicalLayer parameters ell M representative k)).image M.labels := by
  exact layerCutRootFamily_of_pos parameters ell M representative
    (equation587CurrentRootIndex k) (Finset.mem_Icc.mp k.2).1

/-- The terminal family value is the source's actual root-label set. -/
@[simp] theorem layerCutRootFamily_terminal :
    layerCutRootFamily parameters ell M representative
        (equation587TerminalRootIndex ell) = M.labels.rootLabelSet M.data.layers := by
  rw [← equation587CurrentRootIndex_terminal, layerCutRootFamily_current,
    layerCutSourcePhysicalLayer_terminal,
    M.data.layers.linesCrossingAt_top_eq_rootLines]
  rfl

/-- The actual cut parameter adapter is exactly the existing source cap pair. -/
@[simp] theorem layerCutDefinition57Parameters_eq
    (k : PositiveCumulantLayerIndex ell.1) :
    layerCutDefinition57Parameters (parameters.fParameters ell) k.1 =
      parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell k) := rfl

/-- Each actual cut is qualified at the literal current root-family value,
with exactly the source absolute-layer parameter pair. -/
def layerCutQualifiedPiece (k : PositiveCumulantLayerIndex ell.1) :
    Definition57ExactFAtRoot
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell k))
      k.1 (layerCutRootFamily parameters ell M representative
        (equation587CurrentRootIndex k)) :=
  ⟨M.layerCut (layerCutSourcePhysicalLayer parameters ell M representative k), by
    rw [layerCutRootFamily_current]
    exact layerCut_isDefinition57ExactFAtRoot_of_exactF M representative
      (layerCutSourcePhysicalLayer parameters ell M representative k)⟩

/-- Qualification preserves the actual constructed molecule and every physical label. -/
@[simp] theorem layerCutQualifiedPiece_val
    (k : PositiveCumulantLayerIndex ell.1) :
    (layerCutQualifiedPiece parameters ell M representative k).1 =
      M.layerCut (layerCutSourcePhysicalLayer parameters ell M representative k) := rfl

end

end Boltzmann.HardSphere
