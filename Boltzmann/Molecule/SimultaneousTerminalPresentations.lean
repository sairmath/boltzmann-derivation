module

public import Boltzmann.Molecule.ActualTerminalPresentationLift

/-!
# One original family for all selected actual terminal presentations

The actual terminal-atom sigma equivalence assigns each original atom to
exactly one terminal atom. Use the existing genuine single-atom lift at
each selected atom, and read only its value at that same original label.
The resulting single original family induces every requested presentation
simultaneously. Unselected original atoms keep the supplied family value.

The private locality lemma follows the actual cut constructors and complete
component restriction. It introduces no compatibility or alignment input.
All terminal components remain, including components with no atoms. This
finite choice is made before any observable Q, for the simultaneous normal
{3} orientations in (9.65)--(9.66). No source measure, contact factorization,
independence, or simultaneous angular-extraction claim is made here.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SimultaneousTerminalPresentations

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalLocalLaws ActualTerminalPresentationLift
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.Definition73AtomBranchPresentation

noncomputable section

private theorem terminalPresentations_eq_of_original_value
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ (first second : data.incidence.Definition73AtomBranchPresentationFamily)
      (terminal : TerminalComponent tree)
      (atom : (terminalData tree terminal).incidence.Atom),
      first (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) =
          second (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) →
        terminalPresentations tree first terminal atom =
          terminalPresentations tree second terminal atom := by
  induction tree with
  | leaf data wf =>
      intro first second terminal atom same
      let restriction :=
        ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf {terminal}
      exact congrArg (fun q => restriction.targetAtomBranchPresentation (atom := atom) q) same
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro first second terminal atom same
      cases terminal with
      | inl terminal =>
          apply ihFree
            (generalCutOutputBranchPresentationFamily data wf selection true
              (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
                wf.parentAcyclic selection first))
            (generalCutOutputBranchPresentationFamily data wf selection true
              (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
                wf.parentAcyclic selection second)) terminal atom
          exact congrArg (fun q =>
            (generalCutOutputRealization data wf selection true).targetAtomBranchPresentation
              (atom := terminalAtomSigmaEquiv free ⟨terminal, atom⟩)
              (generalCutOriginalBranchPresentation wf.linePathWellFormed
                wf.parentAcyclic selection q)) same
      | inr terminal =>
          apply ihFixed
            (generalCutOutputBranchPresentationFamily data wf selection false
              (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
                wf.parentAcyclic selection first))
            (generalCutOutputBranchPresentationFamily data wf selection false
              (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
                wf.parentAcyclic selection second)) terminal atom
          exact congrArg (fun q =>
            (generalCutOutputRealization data wf selection false).targetAtomBranchPresentation
              (atom := terminalAtomSigmaEquiv fixed ⟨terminal, atom⟩)
              (generalCutOriginalBranchPresentation wf.linePathWellFormed
                wf.parentAcyclic selection q)) same

/-- All selected genuine native presentations are induced by ONE original
family, chosen independently of Q. No original atom outside the literal
selected terminal-atom carrier is modified. Empty terminal components are
not removed from the indexing type. -/
theorem exists_simultaneous_terminal_presentations
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf)
    (original : data.incidence.Definition73AtomBranchPresentationFamily)
    (selected : Finset (Σ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.Atom))
    (prescribed : (located : ↥selected) →
      (terminalData tree located.val.1).incidence.Definition73AtomBranchPresentation located.val.2) :
    ∃ lifted : data.incidence.Definition73AtomBranchPresentationFamily,
      (∀ located : ↥selected,
        Direct (terminalPresentations tree lifted located.val.1 located.val.2)
          (prescribed located)) ∧
      (∀ atom : data.incidence.Atom,
        (terminalAtomSigmaEquiv tree).symm atom ∉ selected → lifted atom = original atom) := by
  classical
  let localLift (located : ↥selected) :
      data.incidence.Definition73AtomBranchPresentationFamily :=
    (exists_terminal_presentation_lift tree original located.val.1 located.val.2
      (prescribed located)).choose
  have localDirect (located : ↥selected) :
      Direct (terminalPresentations tree (localLift located) located.val.1 located.val.2)
        (prescribed located) :=
    (exists_terminal_presentation_lift tree original located.val.1 located.val.2
      (prescribed located)).choose_spec
  let liftAt (located : Σ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.Atom) :
      data.incidence.Definition73AtomBranchPresentationFamily :=
    if member : located ∈ selected then localLift ⟨located, member⟩ else original
  let lifted : data.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => liftAt ((terminalAtomSigmaEquiv tree).symm atom) atom
  refine ⟨lifted, ?_, ?_⟩
  · intro located
    have same : lifted (terminalAtomSigmaEquiv tree located.val) =
        localLift located (terminalAtomSigmaEquiv tree located.val) := by
      dsimp only [lifted]
      rw [(terminalAtomSigmaEquiv tree).symm_apply_apply]
      simp only [liftAt, dite_eq_left located.property]
    have nativeSame := terminalPresentations_eq_of_original_value tree lifted
      (localLift located) located.val.1 located.val.2 same
    rw [nativeSame]
    exact localDirect located
  · intro atom outside
    simp only [lifted, liftAt, dite_eq_right outside]

end

end Boltzmann.Molecule.SimultaneousTerminalPresentations
