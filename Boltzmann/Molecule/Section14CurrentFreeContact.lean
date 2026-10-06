module

public import Boltzmann.Molecule.Definition814GeneralCutRegularKernelReconstruction
public import Boltzmann.Molecule.Definition812GeneralCutOutputFactors
public import Boltzmann.Molecule.ComponentRestrictionContactCovariance

/-!
# Regular contact on the actual current cluster free output

Read the original state through the literal fixed output for the current
state, then its selected free output. Both contact transports reuse the
existing general-cut prescription and actual output realization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14CurrentFreeContact
open Classical
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
noncomputable section

private def outputReader (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf selection side).incidence :=
  generalCutOutputState data wf selection side
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)

private theorem output_contact (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (child : (generalCutOutputData data wf selection side).incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, outputReader data wf selection side d state ∈
      (child atom).definition73RegularContactStateSet epsilon := by
  intro atom
  let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
    wf.parentAcyclic selection presentations
  let wholeState := generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state
  let restriction := generalCutOutputRealization data wf selection side
  have contact := generalCutOriginalState_regularContact wf.linePathWellFormed
    wf.parentAcyclic selection d presentations epsilon state regular
  exact (restriction.definition73RegularContactStateSet_pullback_iff
    (child atom) (whole (restriction.atomEquiv.symm atom).val) wholeState epsilon).mpr (contact _)

/-- The literal fixed-then-free state reader of a current cluster piece. -/
def currentFreeReader (data : MoleculeData) (wf : data.WellFormed)
    (S A : Finset data.incidence.Atom) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ A)
    Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData fixed wfFixed B true).incidence :=
  let fixed := generalCutOutputData data wf Sᶜ false
  let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
  let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
  let B := Finset.univ.filter (fun a => (atoms a).val ∈ A)
  outputReader fixed wfFixed B true d (outputReader data wf Sᶜ false d state)

/-- Original regular contact supplies every native contact equation on
that same twice-read state, for genuine child presentations. -/
theorem currentFreeReader_regularContact (data : MoleculeData) (wf : data.WellFormed)
    (S A : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    ∀ (child : free.incidence.Definition73AtomBranchPresentationFamily) (atom : free.incidence.Atom),
      currentFreeReader data wf S A d state ∈ (child atom).definition73RegularContactStateSet epsilon := by
  intro fixed wfFixed atoms B free child atom
  let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
    wf.parentAcyclic Sᶜ presentations
  let middle := generalCutOutputBranchPresentationFamily data wf Sᶜ false whole
  have fixedContact := output_contact data wf Sᶜ false d epsilon state presentations middle regular
  exact output_contact fixed wfFixed B true d epsilon
    (outputReader data wf Sᶜ false d state) middle child fixedContact atom


/-- The existing original-contact reader on the actual fixed output,
used by the Section 14 recursive good-pair support transport. -/
theorem fixedReader_regularContact (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (child : (generalCutOutputData data wf selection false).incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, generalCutOutputState data wf selection false
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state) ∈
      (child atom).definition73RegularContactStateSet epsilon :=
  output_contact data wf selection false d epsilon state presentations child regular

end
end Boltzmann.Molecule.Section14CurrentFreeContact
