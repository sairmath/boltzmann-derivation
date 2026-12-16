module

public import Boltzmann.Molecule.ActualNormalCNativeState
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration

/-!
# The actual transported top-first C native geometry

Firstness of the selected original site forces each incident bond onto
its top side. The actual fixed output has one atom and no empty edges,
as already proved without an orientation hypothesis. Its SAME transported
chosen source presentation has precisely two top ends, and the unique
fixed edge is its first top. No presentation swap, side premise, reader
identity or source law is introduced. All free empty components remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCNativeGeometry

open Classical
open RawIncidence.OvSegment GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open ActualNormalCSourceReadback ActualNormalCPhaseSplit ActualNormalCBottomAngular
open ActualNormalCFixedReadback ActualNormalCNativeState RetainedFixedTopDisintegration

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "fixedWF" => generalCutOutputData_wellFormed source wf S false
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed fixedWF

include wf in
/-- The actual first-site order derives the top side of each original
incident bond. This is not an extra orientation assumption. -/
theorem site_bond_top
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (port : (M).Port) (atSite : (M).portAtom port = site)
    (bond : (M).edgeForm ((M).portEdge port) = .bond) :
    (M).portSide port = .top := by
  cases atSide : (M).portSide port with
  | top => rfl
  | bottom =>
      let edge : (M).BondEdge := ⟨(M).portEdge port, bond⟩
      let other := wf.linePathWellFormed.bondOrientation.portOnSide edge .top
      have otherSide : (M).portSide other = .top :=
        wf.linePathWellFormed.bondOrientation.portSide_portOnSide edge .top
      have otherEdge : (M).portEdge other = (M).portEdge port :=
        wf.linePathWellFormed.bondOrientation.portEdge_portOnSide edge .top
      have parent : (M).Parent site ((M).portAtom other) := by
        refine ⟨(M).portEdge port, bond, ?_, ?_⟩
        · exact ((M).edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, atSite, atSide, rfl⟩
        · exact ((M).edgeAtAtomOnSide_iff _ _ _).mpr ⟨other, rfl, otherSide, otherEdge⟩
      have ordered : (schedule.indexOf ((M).portAtom other)).val <
          (schedule.indexOf site).val := schedule.indexOf_lt_of_parent parent
      omega

/-- The actual two-top carrier for the existing transported chosen family.
The one-atom/no-empty facts are reused, with no condition on free empty lines. -/
theorem topShape
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (atom : (Fixed).Atom)
    (edge : (Fixed).Edge) :
    (Fixed).IsTopEnd edge ↔
      edge = (nativePresentations source wf site full kind shape presentations atom).topEdgeAtSlot 0 ∨
      edge = (nativePresentations source wf site full kind shape presentations atom).topEdgeAtSlot 1 := by
  let p := nativePresentations source wf site full kind shape presentations atom
  have only := fixed_onlyAtom source wf site shape atom
  have notBond (other : (Fixed).Edge) : (Fixed).edgeForm other ≠ .bond := by
    intro form
    let bond : (Fixed).BondEdge := ⟨other, form⟩
    have parent : (Fixed).Parent ((fixedPath).bondOrientation.parentAtom bond)
        ((fixedPath).bondOrientation.childAtom bond) :=
      ⟨other, (fixedPath).bondOrientation.parentVia_endpoints bond⟩
    exact (fixedWF).parentAcyclic.parent_ne parent ((only _).trans (only _).symm)
  have endMember (other : (Fixed).Edge) : other ∈ (Fixed).endEdges := by
    rw [(Fixed).mem_endEdges]
    cases form : (Fixed).edgeForm other with
    | bond => exact False.elim (notBond other form)
    | nonemptyEnd status => cases status <;> simp
    | emptyEnd => simp
  constructor
  · intro top
    rcases (((Fixed).isTopEnd_iff edge).mp top).2 with empty | ⟨port, member, side⟩
    · exact False.elim (fixed_noEmpty source wf site edge empty)
    · have portMember := ((Fixed).mem_topPortsAt atom port).mpr ⟨only _, side⟩
      have incident := ((Fixed).mem_portsOfEdge edge port).mp member
      rcases p.top_exhaustive port portMember with first | second
      · exact Or.inl (incident.symm.trans (congrArg (Fixed).portEdge first))
      · exact Or.inr (incident.symm.trans (congrArg (Fixed).portEdge second))
  · rintro (rfl | rfl)
    · exact ((Fixed).isTopEnd_iff _).mpr
        ⟨endMember _, Or.inr ⟨p.topPortAtSlot 0,
          ((Fixed).mem_portsOfEdge _ _).mpr rfl,
          (((Fixed).mem_topPortsAt atom _).mp (p.topPortAtSlot_mem 0)).2⟩⟩
    · exact ((Fixed).isTopEnd_iff _).mpr
        ⟨endMember _, Or.inr ⟨p.topPortAtSlot 1,
          ((Fixed).mem_portsOfEdge _ _).mpr rfl,
          (((Fixed).mem_topPortsAt atom _).mp (p.topPortAtSlot_mem 1)).2⟩⟩

private theorem native_second_original
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (atom : (Fixed).Atom) :
    (generalCutOutputPortEquiv source wf S false
      (nativePresentations source wf site full kind shape presentations atom).topSecond).val =
      (sitePresentation source wf site full kind shape).topSecond := by
  let P := chosenPresentations source wf site full kind shape presentations
  let original := (generalCutOutputAtomEquiv source wf S false atom).val
  let restriction := generalCutOutputRealization source wf S false
  have direct := restriction.targetAtomBranchPresentation_source_direct
    (generalCutOriginalBranchPresentation wf.linePathWellFormed wf.parentAcyclic S (P original))
  have read := direct.2.2.2
  change (generalCutOutputPortEquiv source wf S false
      (nativePresentations source wf site full kind shape presentations atom).topSecond).val =
    (P original).topSecond at read
  have atSite := congrArg (fun a : (M).Atom => (P a).topSecond)
    (fixedAtom_original source wf site atom)
  exact read.trans (atSite.trans (congrArg
    RawIncidence.Definition73AtomBranchPresentation.topSecond
      (chosenPresentations_site source wf site full kind shape presentations)))

/-- Firstness and the actual original bond force the fixed edge onto top
slot zero of THIS presentation; topSecond is genuinely originally free. -/
theorem fixedShape
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (atom : (Fixed).Atom)
    (edge : (Fixed).Edge) :
    edge ∈ (Fixed).fixedEndEdges ↔
      edge = (nativePresentations source wf site full kind shape presentations atom).topEdgeAtSlot 0 := by
  let p := nativePresentations source wf site full kind shape presentations atom
  obtain ⟨_, fixedPort, _, _, _, _, _, _, fixedForm, uniqueFixed, _, _, _, portRead⟩ :=
    ActualNormalCCarriers.exists_fixed_family_and_carriers source wf full site kind shape
  have info := portRead fixedPort
  have bond := info.2.2.2.mp fixedForm
  have top : (Fixed).portSide fixedPort = .top :=
    info.2.1.trans (site_bond_top source wf site schedule first _ info.1 bond)
  have member : fixedPort ∈ (Fixed).topPortsAt atom :=
    ((Fixed).mem_topPortsAt _ _).mpr
      ⟨fixed_onlyAtom source wf site shape atom _, top⟩
  have firstPort : fixedPort = p.topFirst := by
    rcases p.top_exhaustive fixedPort member with firstPort | second
    · exact firstPort
    · have free : (M).edgeForm ((M).portEdge
          (generalCutOutputPortEquiv source wf S false fixedPort).val) = .nonemptyEnd .free := by
        rw [second, native_second_original source wf site full kind shape presentations atom]
        exact (lineSumEquiv_spec source wf site full kind shape).2.2.2.1
      rw [free] at bond
      cases bond
  constructor
  · intro member
    have form := ((Fixed).mem_fixedEndEdges edge).mp member
    have arity := (fixedPath).nonemptyEndArity edge .fixed form
    obtain ⟨port, incident⟩ := Finset.card_pos.mp
      (by rw [arity]; exact Nat.zero_lt_one : 0 < ((Fixed).portsOfEdge edge).card)
    have edgeRead := ((Fixed).mem_portsOfEdge edge port).mp incident
    have portForm : (Fixed).edgeForm ((Fixed).portEdge port) = .nonemptyEnd .fixed := by
      rw [edgeRead]
      exact form
    have portEq := (uniqueFixed port).mp portForm
    exact edgeRead.symm.trans (congrArg (Fixed).portEdge (portEq.trans firstPort))
  · intro equal
    apply ((Fixed).mem_fixedEndEdges edge).mpr
    change edge = (Fixed).portEdge p.topFirst at equal
    rw [equal, ← firstPort]
    exact fixedForm

/-- The exact first fixed top carrier for the existing native singleton
top kernel. This finite choice precedes dimension, radius, phases and Q. -/
def firstFixedTop
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (atom : (Fixed).Atom) :
    FixedTopEdge (Fixed) :=
  ⟨⟨(nativePresentations source wf site full kind shape presentations atom).topEdgeAtSlot 0,
    (topShape source wf site full kind shape presentations atom _).mpr (Or.inl rfl)⟩,
    (fixedShape source wf site full kind shape schedule first presentations atom _).mpr rfl⟩

end

end Boltzmann.Molecule.ActualTopCNativeGeometry
