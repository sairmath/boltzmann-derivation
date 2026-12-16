module

public import Boltzmann.Molecule.ActualDeletedFreeState
public import Boltzmann.Molecule.Definition75RetainedAtomPresentation
public import Boltzmann.Molecule.Definition812GeneralCutOutputFactors
public import Boltzmann.Molecule.Definition814GeneralCutOriginalFactors
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance

/-!
# Actual retained free-output presentations and contact equations

An arbitrary target-free presentation is decoded through the actual component,
reflected through cut relining, pulled back by the certified original deletion,
and restricted to the original free output. Both genuine serial branches and
all four port identities are retained. Their exact phase/clock readers then
give a two-way regular-contact condition on the actual old-plus-empty chart.
No source identity, port alignment, fixed-top law or linked isomorphism is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedFreePresentation

open Classical Set
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.Definition73AtomBranchPresentation
open ActualDeletedCutAtomPortEquiv ActualDeletedFreeEdgeEquiv ActualDeletedFreeState

noncomputable section

private def originalPresentation {data : MoleculeData} (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) {atom : data.incidence.Atom}
    (p : (generalCutData data wf selection).incidence.Definition73AtomBranchPresentation atom) :
    data.incidence.Definition73AtomBranchPresentation atom where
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
  first_serial := (generalCut_definition73SerialPairAt_iff wf.linePathWellFormed
    wf.parentAcyclic selection atom _ _).mp p.first_serial
  second_serial := (generalCut_definition73SerialPairAt_iff wf.linePathWellFormed
    wf.parentAcyclic selection atom _ _).mp p.second_serial
  bottom_exhaustive := p.bottom_exhaustive
  top_exhaustive := p.top_exhaustive

private def changeAtom {M : RawIncidence} {first last : M.Atom} (same : first = last)
    (p : M.Definition73AtomBranchPresentation first) : M.Definition73AtomBranchPresentation last :=
  same ▸ p

private theorem changeAtom_ports {M : RawIncidence} {first last : M.Atom}
    (same : first = last) (p : M.Definition73AtomBranchPresentation first) :
    (changeAtom same p).bottomFirst = p.bottomFirst ∧
      (changeAtom same p).bottomSecond = p.bottomSecond ∧
      (changeAtom same p).topFirst = p.topFirst ∧
      (changeAtom same p).topSecond = p.topSecond := by
  cases same
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A genuine original free-output presentation, with its seriality supplied
by actual deletion, general-cut relining and complete-component restriction. -/
def pullbackFreePresentation {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    {atom : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Atom}
    (p : (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.Definition73AtomBranchPresentation
        (freeCutAtomEquiv deletion selection outside atom)) :
    (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Definition73AtomBranchPresentation atom :=
  (generalCutOutputRealization source deletion.sourceWellFormed selection true).targetAtomBranchPresentation
    (generalCutOriginalBranchPresentation deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic selection
      (changeAtom (freeCutAtomEquiv_original deletion selection outside atom)
        (deletion.pullbackDefinition73AtomBranchPresentation
          (originalPresentation deletion.targetWellFormed (targetSelection deletion selection)
            ((generalCutOutputRealization target deletion.targetWellFormed
              (targetSelection deletion selection) true).sourceAtomBranchPresentation p)))))

private theorem port_readback {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (first : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Port)
    (last : (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.Port)
    (decoded : (generalCutOutputPortEquiv source deletion.sourceWellFormed selection true first).val =
      (deletion.portEquiv.symm (generalCutOutputPortEquiv target deletion.targetWellFormed
        (targetSelection deletion selection) true last).val).val) :
    first = (freeCutPortEquiv deletion selection outside).symm last := by
  apply (freeCutPortEquiv deletion selection outside).injective
  rw [Equiv.apply_symm_apply]
  apply (generalCutOutputPortEquiv target deletion.targetWellFormed
    (targetSelection deletion selection) true).injective
  apply Subtype.ext
  rw [freeCutPortEquiv_decode]
  apply deletion.portEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  exact Subtype.ext decoded

/-- All FOUR literal ports, including their actual serial top partners, are
the inverse of the same actual free-output port equivalence. -/
theorem pullbackFreePresentation_ports {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    {atom : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Atom}
    (p : (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.Definition73AtomBranchPresentation
        (freeCutAtomEquiv deletion selection outside atom)) :
    (pullbackFreePresentation deletion selection outside p).bottomFirst =
        (freeCutPortEquiv deletion selection outside).symm p.bottomFirst ∧
      (pullbackFreePresentation deletion selection outside p).bottomSecond =
        (freeCutPortEquiv deletion selection outside).symm p.bottomSecond ∧
      (pullbackFreePresentation deletion selection outside p).topFirst =
        (freeCutPortEquiv deletion selection outside).symm p.topFirst ∧
      (pullbackFreePresentation deletion selection outside p).topSecond =
        (freeCutPortEquiv deletion selection outside).symm p.topSecond := by
  let original := deletion.pullbackDefinition73AtomBranchPresentation
    (originalPresentation deletion.targetWellFormed (targetSelection deletion selection)
      ((generalCutOutputRealization target deletion.targetWellFormed
        (targetSelection deletion selection) true).sourceAtomBranchPresentation p))
  have direct := (generalCutOutputRealization source deletion.sourceWellFormed selection true).targetAtomBranchPresentation_source_direct
      (generalCutOriginalBranchPresentation deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic selection
        (changeAtom (freeCutAtomEquiv_original deletion selection outside atom) original))
  have ports := changeAtom_ports (freeCutAtomEquiv_original deletion selection outside atom) original
  exact ⟨port_readback deletion selection outside _ _ (direct.1.trans ports.1),
    port_readback deletion selection outside _ _ (direct.2.1.trans ports.2.1),
    port_readback deletion selection outside _ _ (direct.2.2.1.trans ports.2.2.1),
    port_readback deletion selection outside _ _ (direct.2.2.2.trans ports.2.2.2)⟩

/-- Pointwise two-way contact transport on the ACTUAL old-plus-empty state
chart. Both branches, all signed clocks and arbitrary O/C atoms are retained;
independently chosen genuine presentations need no alignment hypothesis. -/
theorem mem_regularContact_deletedFreeState_iff {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    {atom : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Atom}
    (pA : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Definition73AtomBranchPresentation atom)
    (pB : (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.Definition73AtomBranchPresentation
        (freeCutAtomEquiv deletion selection outside atom))
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence)
    (extra : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd} → PhasePoint d) :
    deletedFreeStateEquiv deletion selection outside d (state, extra) ∈
        pB.definition73RegularContactStateSet epsilon ↔
      state ∈ pA.definition73RegularContactStateSet epsilon := by
  let p := pullbackFreePresentation deletion selection outside pB
  rw [definition73RegularContactStateSet_eq_of_presentation
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed selection true).linePathWellFormed
    pA p epsilon]
  have portPhase (port : (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.Port) :
      state.1 ((generalCutOutputData source deletion.sourceWellFormed selection true).incidence.portEdge
        ((freeCutPortEquiv deletion selection outside).symm port)) =
      (deletedFreeStateEquiv deletion selection outside d (state, extra)).1
        ((generalCutOutputData target deletion.targetWellFormed
          (targetSelection deletion selection) true).incidence.portEdge port) := by
    have edge := deletedFreeCutEdgeEquiv_portEdge deletion selection outside
      ((freeCutPortEquiv deletion selection outside).symm port)
    rw [Equiv.apply_symm_apply] at edge
    rw [← edge]
    exact (deletedFreeStateEquiv_phase_old deletion selection outside state extra _).symm
  have ports := pullbackFreePresentation_ports deletion selection outside pB
  have incoming : p.incomingPhasePair state.1 = pB.incomingPhasePair
      (deletedFreeStateEquiv deletion selection outside d (state, extra)).1 := by
    change (state.1 ((generalCutOutputData source deletion.sourceWellFormed selection true).incidence.portEdge p.bottomFirst),
      state.1 ((generalCutOutputData source deletion.sourceWellFormed selection true).incidence.portEdge p.bottomSecond)) = _
    rw [ports.1, ports.2.1]
    exact Prod.ext (portPhase pB.bottomFirst) (portPhase pB.bottomSecond)
  have outgoing : p.outgoingPhasePair state.1 = pB.outgoingPhasePair
      (deletedFreeStateEquiv deletion selection outside d (state, extra)).1 := by
    change (state.1 ((generalCutOutputData source deletion.sourceWellFormed selection true).incidence.portEdge p.topFirst),
      state.1 ((generalCutOutputData source deletion.sourceWellFormed selection true).incidence.portEdge p.topSecond)) = _
    rw [ports.2.2.1, ports.2.2.2]
    exact Prod.ext (portPhase pB.topFirst) (portPhase pB.topSecond)
  have kind : (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.atomKind
        (freeCutAtomEquiv deletion selection outside atom) =
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.atomKind atom := by
    rw [generalCutOutput_atomKind, generalCutOutput_atomKind]
    have mapped := deletion.atomKind_map (deletion.atomEquiv.symm
      (generalCutOutputAtomEquiv target deletion.targetWellFormed
        (targetSelection deletion selection) true (freeCutAtomEquiv deletion selection outside atom)).val)
    rw [Equiv.apply_symm_apply, freeCutAtomEquiv_original] at mapped
    exact mapped
  simp only [definition73RegularContactStateSet, mem_ofPred_eq,
    deletedFreeStateEquiv_time, ← incoming, ← outgoing, kind]

end

end Boltzmann.Molecule.ActualDeletedFreePresentation
