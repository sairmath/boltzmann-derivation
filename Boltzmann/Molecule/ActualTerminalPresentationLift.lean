module

public import Boltzmann.Molecule.ActualTerminalAtomPartition

/-!
# A genuine terminal branch presentation lifts to the original family

Only the presentation at the terminal atom's literal original label is
changed. Complete-component restriction decodes all four native ports;
the existing forward constructor then recovers those same ports. At a
cut, the reverse same-port serial equivalence supplies the two original
serial witnesses. The induction follows only the selected actual child.

This finite producer supplies the presentation choice required for the
existing scheduled regular joint measure choice-independence theorem.
It does not identify unswapped ordered fibers by symmetry, change any
carrier, erase other components, or assert a new source/measure law.
Ignored draft, uncompiled; ROOT alone compiles and promotes it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalPresentationLift

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalLocalLaws
open ActualComponentProfileDensity ActualComponentCarrierPartition
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.Definition73AtomBranchPresentation

noncomputable section

private theorem presentation_eq_of_direct
    {M : RawIncidence} {atom : M.Atom}
    {first second : M.Definition73AtomBranchPresentation atom}
    (direct : Direct first second) : first = second := by
  cases first
  cases second
  simp_all [Direct]

private theorem component_target_source
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    {atom : target.incidence.Atom}
    (p : target.incidence.Definition73AtomBranchPresentation atom) :
    restriction.targetAtomBranchPresentation (restriction.sourceAtomBranchPresentation p) = p := by
  apply presentation_eq_of_direct
  have direct := restriction.targetAtomBranchPresentation_source_direct
    (restriction.sourceAtomBranchPresentation p)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply restriction.portEquiv.symm.injective
    apply Subtype.ext
    exact direct.1
  · apply restriction.portEquiv.symm.injective
    apply Subtype.ext
    exact direct.2.1
  · apply restriction.portEquiv.symm.injective
    apply Subtype.ext
    exact direct.2.2.1
  · apply restriction.portEquiv.symm.injective
    apply Subtype.ext
    exact direct.2.2.2

private def originalFromWhole
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) {atom : M.Atom}
    (p : (RawIncidence.OvSegment.GeneralCutLinePath.generalCutIncidence
      path acyclic selection).Definition73AtomBranchPresentation atom) :
    M.Definition73AtomBranchPresentation atom where
  bottomFirst := p.bottomFirst
  bottomSecond := p.bottomSecond
  topFirst := p.topFirst
  topSecond := p.topSecond
  bottomFirst_mem := p.bottomFirst_mem
  bottomSecond_mem := p.bottomSecond_mem
  topFirst_mem := p.topFirst_mem
  topSecond_mem := p.topSecond_mem
  bottomFirst_ne_second := p.bottomFirst_ne_second
  topFirst_ne_second := p.topFirst_ne_second
  first_serial := (generalCut_definition73SerialPairAt_iff path acyclic selection atom
    p.bottomFirst p.topFirst).mp p.first_serial
  second_serial := (generalCut_definition73SerialPairAt_iff path acyclic selection atom
    p.bottomSecond p.topSecond).mp p.second_serial
  bottom_exhaustive := p.bottom_exhaustive
  top_exhaustive := p.top_exhaustive

private theorem exists_local_lift
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ (terminal : TerminalComponent tree)
      (atom : (terminalData tree terminal).incidence.Atom)
      (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom),
      ∃ q : data.incidence.Definition73AtomBranchPresentation
          (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩),
        ∀ family : data.incidence.Definition73AtomBranchPresentationFamily,
          family (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) = q →
            terminalPresentations tree family terminal atom = p := by
  induction tree with
  | leaf data wf =>
      intro terminal atom p
      let restriction :=
        ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf {terminal}
      refine ⟨restriction.sourceAtomBranchPresentation p, ?_⟩
      intro family atOriginal
      change restriction.targetAtomBranchPresentation
        (family (terminalAtomSigmaEquiv (.leaf data wf) ⟨terminal, atom⟩)) = p
      rw [atOriginal]
      exact component_target_source restriction p
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro terminal atom p
      cases terminal with
      | inl terminal =>
          obtain ⟨child, recover⟩ := ihFree terminal atom p
          let restriction := generalCutOutputRealization data wf selection true
          let whole := restriction.sourceAtomBranchPresentation child
          let original := originalFromWhole wf.linePathWellFormed wf.parentAcyclic selection whole
          refine ⟨original, ?_⟩
          intro family atOriginal
          apply recover (generalCutOutputBranchPresentationFamily data wf selection true
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
              wf.parentAcyclic selection family))
          change restriction.targetAtomBranchPresentation
            (generalCutOriginalBranchPresentation wf.linePathWellFormed wf.parentAcyclic
              selection (family (terminalAtomSigmaEquiv (.cut selection free fixed)
                ⟨Sum.inl terminal, atom⟩))) = child
          rw [atOriginal]
          have wholeRead : generalCutOriginalBranchPresentation wf.linePathWellFormed
              wf.parentAcyclic selection original = whole :=
            presentation_eq_of_direct ⟨rfl, rfl, rfl, rfl⟩
          exact (congrArg (fun q => restriction.targetAtomBranchPresentation q) wholeRead).trans
            (component_target_source restriction child)
      | inr terminal =>
          obtain ⟨child, recover⟩ := ihFixed terminal atom p
          let restriction := generalCutOutputRealization data wf selection false
          let whole := restriction.sourceAtomBranchPresentation child
          let original := originalFromWhole wf.linePathWellFormed wf.parentAcyclic selection whole
          refine ⟨original, ?_⟩
          intro family atOriginal
          apply recover (generalCutOutputBranchPresentationFamily data wf selection false
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
              wf.parentAcyclic selection family))
          change restriction.targetAtomBranchPresentation
            (generalCutOriginalBranchPresentation wf.linePathWellFormed wf.parentAcyclic
              selection (family (terminalAtomSigmaEquiv (.cut selection free fixed)
                ⟨Sum.inr terminal, atom⟩))) = child
          rw [atOriginal]
          have wholeRead : generalCutOriginalBranchPresentation wf.linePathWellFormed
              wf.parentAcyclic selection original = whole :=
            presentation_eq_of_direct ⟨rfl, rfl, rfl, rfl⟩
          exact (congrArg (fun q => restriction.targetAtomBranchPresentation q) wholeRead).trans
            (component_target_source restriction child)

/-- Every genuine presentation of an actual terminal atom is induced by
a genuine original family. The construction updates only the same original
atom and recovers the displayed four ports in the requested order. -/
theorem exists_terminal_presentation_lift
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (terminal : TerminalComponent tree)
    (atom : (terminalData tree terminal).incidence.Atom)
    (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom) :
    ∃ lifted : data.incidence.Definition73AtomBranchPresentationFamily,
      Direct (terminalPresentations tree lifted terminal atom) p := by
  obtain ⟨q, recover⟩ := exists_local_lift tree terminal atom p
  let originalAtom := terminalAtomSigmaEquiv tree ⟨terminal, atom⟩
  let lifted := Function.update presentations originalAtom q
  refine ⟨lifted, ?_⟩
  have same := recover lifted (Function.update_self originalAtom q presentations)
  rw [same]
  exact ⟨rfl, rfl, rfl, rfl⟩

end

end Boltzmann.Molecule.ActualTerminalPresentationLift
