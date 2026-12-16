module

public import Boltzmann.Molecule.ActualNormalCLiveReadback
public import Boltzmann.Molecule.ActualNormalCCarriers
public import Boltzmann.Molecule.Definition73AtomOutputHistoryUpdate

/-!
# Actual bottom-C fixed child equals its native retained-bottom update

The presentation is the literal transport of C2253's chosen original
presentation. Actual fixed-port geometry proves its first bottom is fixed;
all actual empty cut edges belong to the free child. The existing complete
history chart then identifies the actual fixed raw state with the native
bottom-split seed updated by the TRUE C output and the SAME signed clock.

Every support-dependent equality is under C2261's scaled single-flux
weighted source. No C incoming/outgoing equality, supplied cut reader,
native chart identity, or source equality is assumed. The copied boundary
is the genuine Definition 8.12 tuple of the supplied actual free raw state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCNativeState

open Classical MeasureTheory
open RawIncidence.OvSegment GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open ActualNormalCSourceReadback ActualNormalCPhaseSplit ActualNormalCFreeBottom
open ActualNormalCBottomAngular ActualNormalCFreeRawAngular ActualNormalCWeightedSupport
open ActualNormalCFixedReadback ActualNormalCLiveReadback ActualNormalThreeAngularChart
open RetainedFixedBottomDisintegration

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "fixedWF" => generalCutOutputData_wellFormed source wf S false
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed fixedWF

/-- Exactly the existing chosen original family transported to the actual
fixed output. No new family or branch permutation is selected. -/
def nativePresentations
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    (Fixed).Definition73AtomBranchPresentationFamily :=
  fixedPresentations source wf site
    (chosenPresentations source wf site full kind shape presentations)

theorem fixed_onlyAtom (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (atom other : (Fixed).Atom) : other = atom := by
  obtain ⟨witness, atoms, _⟩ := shape
  have every (value : (Fixed).Atom) : value = witness := by
    have member := Finset.mem_univ value
    rw [atoms] at member
    exact Finset.mem_singleton.mp member
  exact (every other).trans (every atom).symm

theorem fixed_one (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) :
    (Fixed).atomCount = 1 := by
  have only := fixed_onlyAtom source wf site shape
  obtain ⟨atom, _, _⟩ := shape
  simpa only [Identity.card] using
    (Fintype.card_eq_one_iff.mpr ⟨atom, only atom⟩)

theorem fixed_kind (kind : (M).atomKind site = .C) (atom : (Fixed).Atom) :
    (Fixed).atomKind atom = .C := by
  have read := generalCutOutput_atomKind source wf S false atom
  change (Fixed).atomKind atom =
    (M).atomKind (generalCutOutputAtomEquiv source wf S false atom).val at read
  exact read.trans ((congrArg (M).atomKind (fixedAtom_original source wf site atom)).trans kind)

/-- Actual empty cut edges are always allocated free. No original
no-empty assumption is made, and original empty components are preserved. -/
theorem fixed_noEmpty (edge : (Fixed).Edge) : (Fixed).edgeForm edge ≠ .emptyEnd := by
  intro empty
  let whole := generalCutOutputEdgeEquiv source wf S false edge
  have wholeEmpty : (generalCutData source wf S).incidence.edgeForm whole.val = .emptyEnd :=
    (generalCutOutputEdgeEquiv_edgeForm source wf S false edge).trans empty
  exact (of_decide_eq_false whole.property)
    (generalCutEdgeFree_of_emptyEnd source wf S whole.val wholeEmpty)

/-- Actual bottom-end carrier of the SAME transported chosen family. -/
theorem bottomShape
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (atom : (Fixed).Atom)
    (edge : (Fixed).Edge) :
    (Fixed).IsBottomEnd edge ↔
      edge = (nativePresentations source wf site full kind shape presentations atom).bottomEdgeAtSlot 0 ∨
      edge = (nativePresentations source wf site full kind shape presentations atom).bottomEdgeAtSlot 1 :=
  OrientedTwoAtomCutCarriers.single_atom_bottom_shape fixedPath (fixedWF).parentAcyclic
    atom (fixed_onlyAtom source wf site shape atom) (fixed_noEmpty source wf site)
    (nativePresentations source wf site full kind shape presentations atom) edge

private theorem native_second_original
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (atom : (Fixed).Atom) :
    (generalCutOutputPortEquiv source wf S false
      (nativePresentations source wf site full kind shape presentations atom).bottomSecond).val =
      (sitePresentation source wf site full kind shape).bottomSecond := by
  let P := chosenPresentations source wf site full kind shape presentations
  let original := (generalCutOutputAtomEquiv source wf S false atom).val
  let restriction := generalCutOutputRealization source wf S false
  have direct := restriction.targetAtomBranchPresentation_source_direct
    (generalCutOriginalBranchPresentation wf.linePathWellFormed wf.parentAcyclic S (P original))
  have read := direct.2.1
  change (generalCutOutputPortEquiv source wf S false
      (nativePresentations source wf site full kind shape presentations atom).bottomSecond).val =
    (P original).bottomSecond at read
  have atSite := congrArg (fun a : (M).Atom => (P a).bottomSecond)
    (fixedAtom_original source wf site atom)
  exact read.trans (atSite.trans (congrArg
    RawIncidence.Definition73AtomBranchPresentation.bottomSecond
      (chosenPresentations_site source wf site full kind shape presentations)))

/-- The actual unique fixed edge is slot zero on the genuine bottom
side. Lastness excludes an original top bond; the chosen second bottom
is originally free, so exhaustivity forces the first bottom. -/
theorem fixedShape
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (atom : (Fixed).Atom)
    (edge : (Fixed).Edge) :
    edge ∈ (Fixed).fixedEndEdges ↔
      edge = (nativePresentations source wf site full kind shape presentations atom).bottomEdgeAtSlot 0 := by
  let p := nativePresentations source wf site full kind shape presentations atom
  obtain ⟨_, fixedPort, _, _, _, _, _, _, fixedForm, uniqueFixed, _, _, _, portRead⟩ :=
    ActualNormalCCarriers.exists_fixed_family_and_carriers source wf full site kind shape
  have info := portRead fixedPort
  have bond := info.2.2.2.mp fixedForm
  have bottom : (Fixed).portSide fixedPort = .bottom :=
    info.2.1.trans (site_bond_bottom source wf site schedule last _ info.1 bond)
  have member : fixedPort ∈ (Fixed).bottomPortsAt atom :=
    ((Fixed).mem_bottomPortsAt _ _).mpr
      ⟨fixed_onlyAtom source wf site shape atom _, bottom⟩
  have first : fixedPort = p.bottomFirst := by
    rcases p.bottom_exhaustive fixedPort member with first | second
    · exact first
    · have free : (M).edgeForm ((M).portEdge
          (generalCutOutputPortEquiv source wf S false fixedPort).val) = .nonemptyEnd .free := by
        rw [second, native_second_original source wf site full kind shape presentations atom]
        exact (lineSumEquiv_spec source wf site full kind shape).2.2.1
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
    exact edgeRead.symm.trans (congrArg (Fixed).portEdge (portEq.trans first))
  · intro equal
    apply ((Fixed).mem_fixedEndEdges edge).mpr
    change edge = (Fixed).portEdge p.bottomFirst at equal
    rw [equal, ← first]
    exact fixedForm

/-- The literal first fixed bottom edge needed by the existing native
one-fixed-bottom angular formula; geometry is independent of d and epsilon. -/
def firstFixedBottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (atom : (Fixed).Atom) :
    FixedBottomEdge (Fixed) :=
  ⟨⟨(nativePresentations source wf site full kind shape presentations atom).bottomEdgeAtSlot 0,
    (bottomShape source wf site full kind shape presentations atom _).mpr (Or.inl rfl)⟩,
    (fixedShape source wf site full kind shape schedule last presentations atom _).mpr rfl⟩

/-- The SAME actual Definition 8.12 copied fixed tuple, derived from the
supplied full free raw state; no replacement boundary tuple is introduced. -/
def copiedParameters (full : source.IsFull) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (Free)) :
    Definition73FixedPhaseConfiguration d (Fixed) :=
  generalCutOutputFixedParameters source wf S d false
    (generalCutAnchoredParameters source wf S d
      (ReviewerP814MixedTwoNativeInsertion.full_original_fixed source full d)
      (definition73RestrictStarPhase d (Free) state.1, state.2))

def copiedBottom (full : source.IsFull) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (Free)) : FixedBottomPhase d (Fixed) :=
  fun edge => copiedParameters source wf site full state ⟨edge.1.val, edge.property⟩

/-- The literal native retained-bottom local update with the actual
copied boundary, partner phase, true ordered C output, and same signed time. -/
def nativeState
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (atom : (Fixed).Atom)
    (pair : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free)) :
    Definition73AllEdgeRealAssociatedVariables d (Fixed) :=
  let fixed := copiedBottom source wf site full pair.2
  let first := firstFixedBottom source wf site full kind shape schedule last presentations atom
  let anchor := fixed first
  let partner : PhasePoint d :=
    (anchor.1 + pair.1.1 • (anchor.2 - pair.1.2.2) -
      epsilon • (pair.1.2.1 : Velocity d), pair.1.2.2)
  (nativePresentations source wf site full kind shape presentations atom).updateAllEdgePhaseTimeState
    (definition73BottomSeed ((bottomSplit d (Fixed)).symm
      (fixed, fun _ : ComplementBottomEdge (Fixed) => partner)))
    (definition73SerialOutput ((Fixed).atomKind atom) epsilon
      (pair.1.1, (anchor, partner)), pair.1.1)

/-- Actual copied-first anchor equality under the SAME weighted source.
This is not asserted pointwise on arbitrary mixed free raw assignments. -/
theorem ae_weightedSource_copied_first_anchor
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ pair ∂weightedSource source wf site full kind shape (d := d) schedule presentations epsilon,
      ∀ atom : (Fixed).Atom,
        copiedBottom source wf site full pair.2
          (firstFixedBottom source wf site full kind shape schedule last presentations atom) =
        rawAnchor source wf site full kind shape pair.2 := by
  filter_upwards [ae_weightedSource_fixedIncoming source wf site full kind shape
    schedule last presentations hd he, ae_weightedSource_copiedFixedTuple source wf site
    full kind shape schedule last presentations hd he] with pair incoming copied
  intro atom
  let first := firstFixedBottom source wf site full kind shape schedule last presentations atom
  have read := congrArg
    (fun tuple : Definition73FixedPhaseConfiguration d (Fixed) =>
      tuple ⟨first.1.val, first.property⟩) copied
  change copiedBottom source wf site full pair.2 first =
    (actualFixedReader source wf site
      (restoration source wf site full kind shape schedule last presentations epsilon pair)).1
      first.1.val at read
  exact read.trans (congrArg Prod.fst (incoming atom))

/-- The complete actual fixed-child raw state equals its native local C
update under one proved weighted event. General atom-output-history
injectivity assembles every edge and clock; outgoing C is never replaced
by incoming C. The source and copied boundary remain the actual ones. -/
theorem ae_weightedSource_fixedState_native
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ pair ∂weightedSource source wf site full kind shape (d := d) schedule presentations epsilon,
      ∀ atom : (Fixed).Atom,
        actualFixedReader source wf site
          (restoration source wf site full kind shape schedule last presentations epsilon pair) =
        nativeState source wf site full kind shape schedule last presentations epsilon atom pair := by
  filter_upwards [ae_weightedSource_fixedIncoming source wf site full kind shape
    schedule last presentations hd he, ae_weightedSource_fixedCoordinates source wf site
    full kind shape schedule last presentations hd he,
    ae_weightedSource_copiedFixedTuple source wf site full kind shape
      schedule last presentations hd he,
    ae_weightedSource_copied_first_anchor source wf site full kind shape
      schedule last presentations hd he] with pair incoming coordinates copied firstAnchor
  intro atom
  let P := nativePresentations source wf site full kind shape presentations
  let state := actualFixedReader source wf site
    (restoration source wf site full kind shape schedule last presentations epsilon pair)
  let partner := partnerPhase source wf site full kind shape epsilon pair
  let output := localAngularOutput source wf site full kind shape epsilon pair
  have inputs : (P atom).incomingPhasePair state.1 =
      (rawAnchor source wf site full kind shape pair.2, partner) := incoming atom
  have outputs : (P atom).kernelOutputCoordinates state = output := (coordinates atom).1
  have bottomRead : (bottomSplit d (Fixed)).symm
      (copiedBottom source wf site full pair.2, fun _ : ComplementBottomEdge (Fixed) => partner) =
      definition73BottomEndPhaseRestriction state.1 := by
    apply (bottomSplit d (Fixed)).injective
    rw [MeasurableEquiv.apply_symm_apply]
    apply Prod.ext
    · funext edge
      exact congrArg (fun tuple : Definition73FixedPhaseConfiguration d (Fixed) =>
        tuple ⟨edge.1.val, edge.property⟩) copied
    · funext edge
      rcases (bottomShape source wf site full kind shape presentations atom edge.1.val).mp
          edge.1.property with first | second
      · exact False.elim (edge.property
          ((fixedShape source wf site full kind shape schedule last presentations atom _).mpr first))
      · change partner = state.1 edge.1.val
        exact (congrArg Prod.snd inputs).symm.trans (congrArg state.1 second.symm)
  dsimp only [nativeState]
  rw [firstAnchor atom, fixed_kind source wf site kind atom]
  change state = (P atom).updateAllEdgePhaseTimeState
    (definition73BottomSeed ((bottomSplit d (Fixed)).symm
      (copiedBottom source wf site full pair.2, fun _ : ComplementBottomEdge (Fixed) => partner))) output
  symm
  rw [bottomRead]
  apply (definition73AtomOutputHistoryMeasurableEquiv fixedPath P).injective
  rw [definition73AtomOutputHistoryMeasurableEquiv_update,
    definition73AtomOutputHistoryMeasurableEquiv_apply]
  apply Prod.ext
  · exact definition73BottomEndPhaseRestriction_bottomSeed _
  · funext other
    rw [fixed_onlyAtom source wf site shape atom other]
    simpa only [Function.update_self, definition73AtomOutputHistoryMeasurableEquiv_apply]
      using outputs.symm

end

end Boltzmann.Molecule.ActualNormalCNativeState
