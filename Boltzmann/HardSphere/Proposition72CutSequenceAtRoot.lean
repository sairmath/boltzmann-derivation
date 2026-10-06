module

public import Boltzmann.HardSphere.LayerCutCandidateIsomorphism

/-!
# Existing actual-cut sequences in a fixed original root-label fiber

Only the terminal root-set certificate is presented in the given literal
fiber H. Every root family, actual piece and interface map remains the
existing one. The original full reassembly theorem applies by equality
elimination, with no additional structural or labeling premise.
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
variable {H : Finset ℕ} (rootSet : M.labels.rootLabelSet M.data.layers = H)

/-- The original actual-cut sequence with its given literal terminal root
fiber; the original roots and actual pieces are unchanged. -/
def proposition72CutSequenceAtRoot : Equation587ExactRegularRepresentativeSequence parameters ell H where
  roots := (layerCutExactRegularSequence parameters ell M representative).roots
  pieces := (layerCutExactRegularSequence parameters ell M representative).pieces
  rootDescends := (layerCutExactRegularSequence parameters ell M representative).rootDescends
  terminalRoot_eq :=
    (layerCutExactRegularSequence parameters ell M representative).terminalRoot_eq.trans rootSet

/-- Every piece is still the exact actual temporal cut of the original. -/
theorem proposition72CutSequenceAtRoot_piece (k : PositiveCumulantLayerIndex ell.1) :
    ((proposition72CutSequenceAtRoot parameters ell M representative rootSet).pieces k).1 =
      M.layerCut (layerCutSourcePhysicalLayer parameters ell M representative k) := rfl

/-- The actual source-derived interface is unchanged by exposing the fixed
terminal root fiber; no new matching is selected. -/
theorem proposition72CutSequenceAtRoot_interface
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    (line : RootLine ((layerCutExactRegularSequence parameters ell M representative).pieces current).1.data.layers) :
    ((proposition72CutSequenceAtRoot parameters ell M representative rootSet).interfaceLineEquiv
      current next adjacent line).1 =
      ((layerCutExactRegularSequence parameters ell M representative).interfaceLineEquiv
        current next adjacent line).1 := rfl

/-- The unchanged existing cut/reassembly recovers every original stored
molecule field in the explicitly given terminal root fiber. -/
def proposition72CutSequenceAtRoot_candidateIso :
    MoleculeDataIso (equation588CandidateMoleculeData
      (proposition72CutSequenceAtRoot parameters ell M representative rootSet)) M.data := by
  subst H
  exact layerCutCandidateMoleculeDataIso parameters ell M representative

/-- Its inherited-label kernel is still derived from the actual original
cut source, not supplied as an extra assumption. -/
theorem proposition72CutSequenceAtRoot_kernel :
    Equation588InheritedLabelKernelExact
      (proposition72CutSequenceAtRoot parameters ell M representative rootSet) := by
  subst H
  exact layerCutExactRegularSequence_inheritedLabelKernelExact parameters ell M representative

/-- Complete physical labels recover the original in the same literal root
fiber, using the original full reassembly and its source-derived kernel. -/
def proposition72CutSequenceAtRoot_candidatePhysicalIso :
    PhysicalLabeledMoleculeIso
      (equation588CandidateLabeledMolecule
        (proposition72CutSequenceAtRoot parameters ell M representative rootSet)
        (proposition72CutSequenceAtRoot_kernel parameters ell M representative rootSet)) M := by
  subst H
  exact layerCutCandidatePhysicalLabeledMoleculeIso parameters ell M representative

end
end Boltzmann.HardSphere
