module

public import Boltzmann.HardSphere.LayerCutRootFamily
public import Boltzmann.Molecule.LayerCutRootDescent

/-!
# Actual cut representatives form the literal equation-(5.87) sequence

Starting from one supplied source-exact regular representative, every
piece is its actual temporal cut. The complete root family and cap pair
are unchanged; the original Clause (1d) proves the required root descent
with its distinct bottom and predecessor branches. This constructs the
representative-level sequence, not a quotient of sequences or a gluing
inverse. Source: Definition 3.20, printed pages 31--32; Definition 5.14
and Remark 5.15, page 49; and (5.87)--(5.88), pages 57--58.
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

/-- Original Clause (1d) gives the actual qualified cut's full label-level
descent into the previous root set, including the printed support subset.
The original bottom branch is used exactly at physical index one. -/
theorem layerCutQualifiedPiece_rootDescends
    (k : PositiveCumulantLayerIndex ell.1) :
    Definition514RootDescendsIntoLabels
      (layerCutQualifiedPiece parameters ell M representative k).1
      (layerCutRootFamily parameters ell M representative
        (equation587PreviousRootIndex k)) := by
  let physical := layerCutSourcePhysicalLayer parameters ell M representative k
  change Definition514RootDescendsIntoLabels (M.layerCut physical) _
  have clause := representative.2.2.2.2.2.2 physical
  by_cases bottom : physical = M.data.layers.bounds.bottom
  · have one : k.1 = 1 :=
      (layerCutSourcePhysicalLayer_eq_bottom_iff parameters ell M representative k).mp bottom
    have previousZero : equation587PreviousRootIndex k = equation588ZeroRootIndex ell := by
      apply Subtype.ext
      simp only [equation587PreviousRootIndex_value, equation588ZeroRootIndex_value, one]
    rw [previousZero, layerCutRootFamily_zero, bottom]
    apply (layerCutRootDescendsIntoLabels_initial_iff M).mpr
    simpa only [MoleculeData.Definition320ClauseDAt, ite_eq_left bottom] using clause
  · have previousClause : ∃ previous : AtomLayer M.data.layers.bounds,
        M.data.Definition320ClauseDAbove physical previous := by
      simpa only [MoleculeData.Definition320ClauseDAt, ite_eq_right bottom] using clause
    obtain ⟨previous, above⟩ := previousClause
    let previousIndex := (layerCutPhysicalLayerEquiv parameters ell M representative).symm previous
    have physicalPrevious :
        layerCutSourcePhysicalLayer parameters ell M representative previousIndex = previous :=
      (layerCutPhysicalLayerEquiv parameters ell M representative).apply_symm_apply previous
    have previousRoot : equation587PreviousRootIndex k =
        equation587CurrentRootIndex previousIndex := by
      apply Subtype.ext
      change k.1 - 1 = previous.1
      have successor : previous.1 + 1 = k.1 := above.1
      omega
    rw [previousRoot, layerCutRootFamily_current, physicalPrevious]
    exact (layerCutRootDescendsIntoLabels_previous_iff M physical previous above.1).mpr above

/-- Every supplied original source-exact regular molecule has an actual
coherent sequence of fully qualifying cuts, with its own literal terminal
root-label set. No sequence or root-descent certificate is assumed. -/
def layerCutExactRegularSequence :
    Equation587ExactRegularRepresentativeSequence parameters ell
      (M.labels.rootLabelSet M.data.layers) where
  roots := layerCutRootFamily parameters ell M representative
  pieces := layerCutQualifiedPiece parameters ell M representative
  rootDescends := layerCutQualifiedPiece_rootDescends parameters ell M representative
  terminalRoot_eq := layerCutRootFamily_terminal parameters ell M representative

/-- The constructed sequence uses exactly the original physical root family. -/
@[simp] theorem layerCutExactRegularSequence_roots
    (k : CumulantLayerIndex ell.1) :
    (layerCutExactRegularSequence parameters ell M representative).roots k =
      layerCutRootFamily parameters ell M representative k := rfl

/-- Every stored piece is the actual labeled cut, with no quotient choice
or relabeling between qualification and assembly. -/
@[simp] theorem layerCutExactRegularSequence_piece
    (k : PositiveCumulantLayerIndex ell.1) :
    ((layerCutExactRegularSequence parameters ell M representative).pieces k).1 =
      M.layerCut (layerCutSourcePhysicalLayer parameters ell M representative k) := rfl

end

end Boltzmann.HardSphere
