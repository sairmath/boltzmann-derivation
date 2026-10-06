module

public import Boltzmann.HardSphere.LayerCutCandidateLinkRecovery
public import Boltzmann.HardSphere.Equation588CandidateLabeledMolecule

/-!
# Exact bounds and inherited labels of the actual reassembled candidate

The source ExactF endpoints identify the whole stored physical interval.
Every actual candidate raw line decodes through its genuine quotient
representative to the same original raw line, so its label is the literal
original label. The exact kernel is DERIVED for these actual cuts, not
introduced as another premise.

Source: Definitions 3.1 and 3.20, printed pages 25--27 and 31--32, and
the literal labeled merge (5.87)--(5.88), pages 57--58. These two fields
do not assert an edge recovery, complete labeled isomorphism or class inverse.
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

/-- The actual candidate retains the original complete stored layer bounds. -/
theorem layerCutCandidate_bounds :
    (equation588CandidateMoleculeData
      (layerCutExactRegularSequence parameters ell M representative)).layers.bounds =
        M.data.layers.bounds := by
  cases boundsEq : M.data.layers.bounds with
  | mk lower upper interval =>
      have lowerEq : lower = 1 := by simpa only [boundsEq] using representative.1
      have originalUpper : M.data.layers.bounds.ellHi = ell.1 := representative.2.1
      have upperEq : upper = ell.1 := by simpa only [boundsEq] using originalUpper
      subst lower
      subst upper
      rfl

/-- Every actual candidate raw line retains its literal original label
through the complete raw-line equivalence and the source-derived kernel. -/
theorem layerCutCandidate_label
    (line : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Line) :
    M.labels (layerCutCandidateRawLineEquiv parameters ell M representative line) =
      (equation588CandidateLabeledMolecule
        (layerCutExactRegularSequence parameters ell M representative)
        (layerCutExactRegularSequence_inheritedLabelKernelExact
          parameters ell M representative)).labels line := by
  obtain ⟨owner, rfl⟩ := (equation588PushoutLineEquivIdentity
    (layerCutExactRegularSequence parameters ell M representative)).surjective line
  refine Quotient.inductionOn owner ?_
  intro tagged
  change M.labels (layerCutCandidateRawLineEquiv parameters ell M representative
      (equation588PushoutLineEquivIdentity _
        (equation588PushoutLineMk _ tagged))) =
    equation588CandidateLineLabeling _ _ (equation588PushoutLineEquivIdentity _
      (equation588PushoutLineMk _ tagged))
  rw [layerCutCandidateRawLineEquiv_identity, equation588CandidateLineLabeling_mk]
  exact (layerCutTaggedLineEquivOccurrence_label parameters ell M representative tagged).symm

end

end Boltzmann.HardSphere
