module

public import Boltzmann.Molecule.ActualFreeConsumedClockPairing
public import Boltzmann.Molecule.ActualCutNativeCopyFactor
public import Boltzmann.Molecule.ActualCutTreeRegularContact
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases

/-!
# Contact compatibility of the actual free/fixed cut

The actual child equations force the original affected-bond diagonal.
Free-chain rows identify all retained class bonds, while each fixed-side
bond reads the fixed copy in its own actual O segment. That copy is the
anchor of the SAME free state. No ambient almost-everywhere assertion is
restricted to a singular boundary. This is a contact compatibility result;
it does not identify the mass or boundary marginal of native kernels.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.OriginalChainBranchResidual
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open ActualFreeConsumedClockPairing ActualFreeSelectedNeighborOrder
open ActualFreeConsumedBranchEquiv ActualMaskedBranchRemainder
open ActualCutStarVectorSplit ActualCutNativeCopyFactor ActualCreatedFixedOrigin
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open MoleculeData.GeneralCutAnchorFree GeneralCutFreeFixedParameters

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "Class" => AffectedOriginalClass wf.linePathWellFormed selection
private abbrev cutFamily (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (side : Bool) : (generalCutOutputData data wf selection side).incidence.Definition73AtomBranchPresentationFamily := generalCutOutputBranchPresentationFamily data wf selection side
  (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection p)

private theorem fin_chain_constant {n : ℕ} {X : Type*} (f : Fin (n + 1) → X)
    (adjacent : ∀ i : Fin n, f i.castSucc = f i.succ) :
    ∀ i j, f i = f j := by
  have zero : ∀ i, f i = f 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (adjacent i).symm.trans ih
  exact fun i j => (zero i).trans (zero j).symm

private theorem free_bonds_equal
    (p : (M).Definition73AtomBranchPresentationFamily) (d : ℕ) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d Free)
    (input : Definition73RealAssociatedVariables d Free)
    (contact : ∀ atom : (Free).Atom,
      (definition73GlueFixedPhase d Free fixed input.1, input.2) ∈
        (cutFamily data wf selection p true atom).definition73RegularContactStateSet epsilon)
    (c : Class) (first second : BondOnSide data wf selection true c) :
    input.1 (starBlocksOutputEquiv data wf selection true (Sum.inr ⟨c, first⟩)) =
      input.1 (starBlocksOutputEquiv data wf selection true (Sum.inr ⟨c, second⟩)) := by
  let order := freeNativeChainOrder data wf selection c
  let value := fun i => input.1
    (starBlocksOutputEquiv data wf selection true (Sum.inr ⟨c, order i⟩))
  have adjacent : ∀ i : Fin ((selectedBondList (canonicalOriginalSegment wf.linePathWellFormed c.val)
      (freeBondFinset data wf selection c)).length - 1), value i.castSucc = value i.succ := by
    intro i
    let row := (freeChainNeighborEquivInheritedRows data wf selection p ⟨c, i⟩).val
    have member := (freeChainNeighborEquivInheritedRows data wf selection p ⟨c, i⟩).property
    have kind : (Free).atomKind row.1 = .O := by
      rw [generalCutOutput_atomKind]
      exact (consumedBranches_spec wf.linePathWellFormed p selection
        ((mem_actualConsumedMask wf.linePathWellFormed p selection _).mp member)).1
    have serial : (cutFamily data wf selection p true row.1).outgoingPhasePair
        (definition73GlueFixedPhase d Free fixed input.1) =
        (cutFamily data wf selection p true row.1).incomingPhasePair
          (definition73GlueFixedPhase d Free fixed input.1) := by
      simpa only [kind, definition73SerialOutput] using (contact row.1).2.2
    have residual := freeNativeChain_row_residual data wf selection p c i d epsilon fixed input
    have zero : branchPrintedResidual (cutFamily data wf selection p true) epsilon
        (definition73GlueFixedPhase d Free fixed input.1, input.2) row = 0 := by
      rw [branchPrintedResidual_of_overlap _ _ _ _ kind]
      have pair := congrArg
        (fun pair : PhasePoint d × PhasePoint d => if row.2 then pair.2 else pair.1) serial
      apply sub_eq_zero.mpr
      cases hbranch : row.2 <;>
        simpa only [branchTopEdge, branchBottomEdge, hbranch, Bool.false_eq_true,
          ite_false, ite_true, RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair,
          RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair] using pair
    change branchPrintedResidual (cutFamily data wf selection p true) epsilon
      (definition73GlueFixedPhase d Free fixed input.1, input.2) row =
        value i.castSucc - value i.succ at residual
    exact sub_eq_zero.mp (residual.symm.trans zero)
  have all := fin_chain_constant value adjacent (order.symm first) (order.symm second)
  simpa only [value, Equiv.apply_symm_apply] using all

private theorem serial_star_fixed {N : RawIncidence} (path : N.LinePathWellFormed)
    (p : N.Definition73AtomBranchPresentationFamily) (d : ℕ) (epsilon : ℝ)
    (boundary : Definition73FixedPhaseConfiguration d N)
    (input : Definition73RealAssociatedVariables d N)
    (contact : ∀ atom, (definition73GlueFixedPhase d N boundary input.1, input.2) ∈
      (p atom).definition73RegularContactStateSet epsilon)
    (star : Definition73StarEdge N) (fixed : Definition73FixedEdge N)
    (segment : N.SameMaximalOvSegment star.val fixed.val) :
    input.1 star = boundary fixed := by
  have same := path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    p epsilon (definition73GlueFixedPhase d N boundary input.1, input.2) contact segment
  change definition73GlueFixedPhase d N boundary input.1 star.val =
    definition73GlueFixedPhase d N boundary input.1 fixed.val at same
  rwa [definition73GlueFixedPhase_apply_star, definition73GlueFixedPhase_apply_fixed] at same

private theorem fixed_bond_eq_free_anchor
    (p : (M).Definition73AtomBranchPresentationFamily) (d : ℕ) (epsilon : ℝ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (outer : Definition73RealAssociatedVariables d Free)
    (inner : Definition73RealAssociatedVariables d Fixed)
    (contact : ∀ atom : (Fixed).Atom,
      generalCutOutputParameterizedState data wf selection d false
        (generalCutAnchoredParameters data wf selection d originalFixed outer) inner ∈
        (cutFamily data wf selection p false atom).definition73RegularContactStateSet epsilon)
    (c : Class) (bond : BondOnSide data wf selection false c) :
    inner.1 (starBlocksOutputEquiv data wf selection false (Sum.inr ⟨c, bond⟩)) =
      outer.1 (generalCutAnchorFreeStar data wf selection c) := by
  have same := serial_star_fixed
    (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
    (cutFamily data wf selection p false) d epsilon
    (generalCutOutputFixedParameters data wf selection d false
      (generalCutAnchoredParameters data wf selection d originalFixed outer))
    inner contact (starBlocksOutputEquiv data wf selection false (Sum.inr ⟨c, bond⟩))
    (createdFixedOutput data wf selection c (pairedCopy data wf selection c bond))
    (pairedCopy_geometry data wf selection c bond).2
  exact same.trans (createdFixedOutput_phase data wf selection c
    (pairedCopy data wf selection c bond) d originalFixed outer)

private theorem original_bond_phase (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M)
    (side : Bool) (c : Class) (bond : BondOnSide data wf selection side c) :
    (generalCutOutputIntegratedInput data wf selection d side
      (RawIncidence.OvSegment.GeneralCutPhaseVolume.generalCutRealAssociatedMeasurableEquiv
        wf.linePathWellFormed wf.parentAcyclic selection d input)).1
        (starBlocksOutputEquiv data wf selection side (Sum.inr ⟨c, bond⟩)) =
      definition73GlueFixedPhase d M originalFixed input.1 bond.val.val.val := by
  cases side <;>
    simp only [generalCutOutputIntegratedInput, generalCutWholeOutputMeasurableEquiv_original,
      generalCutOutputRealAssociatedMeasurableEquiv_free_phase,
      generalCutOutputRealAssociatedMeasurableEquiv_fixed_phase]
  all_goals
    change input.1 (outputOriginalStar data wf selection _
      (starBlocksOutputEquiv data wf selection _ (Sum.inr ⟨c, bond⟩))) = _
    rw [outputOriginalStar_bond]
    exact (definition73GlueFixedPhase_apply_star d M originalFixed input.1
      (RawIncidence.OvSegment.GeneralCutStarData.originalStarBlockEquiv
        wf.linePathWellFormed selection (Sum.inr ⟨c, bond.val⟩))).symm

private theorem original_diagonal_of_child_contacts
    (p : (M).Definition73AtomBranchPresentationFamily) (d : ℕ) (epsilon : ℝ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M)
    (contact : ∀ (side : Bool)
      (atom : (generalCutOutputData data wf selection side).incidence.Atom),
      generalCutOutputParameterizedState data wf selection d side
        (generalCutAnchoredParameters data wf selection d originalFixed
          (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1)
        (generalCutOutputIntegratedInput data wf selection d side
          (RawIncidence.OvSegment.GeneralCutPhaseVolume.generalCutRealAssociatedMeasurableEquiv
            wf.linePathWellFormed wf.parentAcyclic selection d input)) ∈
        (cutFamily data wf selection p side atom).definition73RegularContactStateSet epsilon) :
    OriginalAffectedBondDiagonal wf.linePathWellFormed selection d
      (definition73GlueFixedPhase d M originalFixed input.1) := by
  let outer := (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1
  let inner := (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).2
  have freeContact : ∀ atom : (Free).Atom,
      (definition73GlueFixedPhase d Free
        (generalCutFreeFixedParameters data wf selection d originalFixed) outer.1, outer.2) ∈
        (cutFamily data wf selection p true atom).definition73RegularContactStateSet epsilon := by
    intro atom
    simpa only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
      generalCutWholeOutputMeasurableEquiv_original,
      generalCutOutputFixedParameters_anchored_free] using contact true atom
  have fixedContact : ∀ atom : (Fixed).Atom,
      generalCutOutputParameterizedState data wf selection d false
        (generalCutAnchoredParameters data wf selection d originalFixed outer) inner ∈
        (cutFamily data wf selection p false atom).definition73RegularContactStateSet epsilon := by
    intro atom
    simpa only [generalCutOutputIntegratedInput,
      generalCutWholeOutputMeasurableEquiv_original] using contact false atom
  have anchor (c : Class) (bond : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed c.val)) :
      definition73GlueFixedPhase d M originalFixed input.1 bond.val.val =
        outer.1 (generalCutAnchorFreeStar data wf selection c) := by
    cases allocation : OriginalStarSide data wf selection
        (RawIncidence.OvSegment.GeneralCutStarData.originalStarBlockEquiv
          wf.linePathWellFormed selection (Sum.inr ⟨c, bond⟩)) with
    | false =>
        let fixedBond : BondOnSide data wf selection false c := ⟨bond, allocation⟩
        have copied := fixed_bond_eq_free_anchor data wf selection p d epsilon
          originalFixed outer inner fixedContact c fixedBond
        have read := original_bond_phase data wf selection d originalFixed input false c fixedBond
        simp only [generalCutOutputIntegratedInput, generalCutWholeOutputMeasurableEquiv_original] at read
        exact read.symm.trans copied
    | true =>
        let freeBond : BondOnSide data wf selection true c := ⟨bond, allocation⟩
        have chain := free_bonds_equal data wf selection p d epsilon
          (generalCutFreeFixedParameters data wf selection d originalFixed) outer freeContact
          c freeBond (freeAnchorBond data wf selection c)
        rw [starBlocksOutputEquiv_freeAnchor] at chain
        have read := original_bond_phase data wf selection d originalFixed input true c freeBond
        simp only [generalCutOutputIntegratedInput, generalCutWholeOutputMeasurableEquiv_original] at read
        exact read.symm.trans chain
  intro c first second
  exact (anchor c first).trans (anchor c second).symm

private theorem transfer_contact {N P : RawIncidence} {d : ℕ}
    {a : N.Atom} {b : P.Atom}
    (p : N.Definition73AtomBranchPresentation a)
    (q : P.Definition73AtomBranchPresentation b) (epsilon : ℝ)
    (first : Definition73AllEdgeRealAssociatedVariables d N)
    (second : Definition73AllEdgeRealAssociatedVariables d P)
    (kind : N.atomKind a = P.atomKind b) (time : first.2 a = second.2 b)
    (incoming : p.incomingPhasePair first.1 = q.incomingPhasePair second.1)
    (outgoing : p.outgoingPhasePair first.1 = q.outgoingPhasePair second.1)
    (contact : first ∈ p.definition73RegularContactStateSet epsilon) :
    second ∈ q.definition73RegularContactStateSet epsilon := by
  change first.2 a ∈ definition73IncomingTimes _ _ ∧ _ ∧ _ at contact
  rw [time, incoming, outgoing, kind] at contact
  exact contact

/-- The actual child contact equations are equivalent to the original
ones at the SAME inherited/copied boundary. In particular the reverse
direction produces the affected diagonal; it is not an extra hypothesis. -/
theorem q1217_actual_cut_contact_iff
    (p : (M).Definition73AtomBranchPresentationFamily) (d : ℕ) (epsilon : ℝ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M) :
    (∀ atom : (M).Atom,
      (definition73GlueFixedPhase d M originalFixed input.1, input.2) ∈
        (p atom).definition73RegularContactStateSet epsilon) ↔
    ∀ (side : Bool) (atom : (generalCutOutputData data wf selection side).incidence.Atom),
      generalCutOutputParameterizedState data wf selection d side
        (generalCutAnchoredParameters data wf selection d originalFixed
          (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1)
        (generalCutOutputIntegratedInput data wf selection d side
          (RawIncidence.OvSegment.GeneralCutPhaseVolume.generalCutRealAssociatedMeasurableEquiv
            wf.linePathWellFormed wf.parentAcyclic selection d input)) ∈
        (generalCutOutputBranchPresentationFamily data wf selection side
          (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
            wf.parentAcyclic selection p) atom).definition73RegularContactStateSet epsilon := by
  let source : Definition73AllEdgeRealAssociatedVariables d M :=
    (definition73GlueFixedPhase d M originalFixed input.1, input.2)
  let whole : (MoleculeData.GeneralCutData.generalCutData data wf selection).incidence.Definition73AtomBranchPresentationFamily := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
    wf.parentAcyclic selection p
  let state := generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection source
  constructor
  · intro regular side atom
    have wholeContact := generalCutOriginalState_regularContact wf.linePathWellFormed
      wf.parentAcyclic selection d p epsilon source regular
    have child := ((generalCutOutputRealization data wf selection side).definition73RegularContactStateSet_pullback_iff
      (generalCutOutputBranchPresentationFamily data wf selection side whole atom)
      (whole (generalCutOutputAtomEquiv data wf selection side atom).val)
      state epsilon).mpr (wholeContact _)
    change generalCutOutputState data wf selection side state ∈ _ at child
    exact (congrArg (fun output => output ∈
      (generalCutOutputBranchPresentationFamily data wf selection side whole atom).definition73RegularContactStateSet epsilon)
      (generalCutAnchoredOutputState_eq_phaseReader data wf selection d originalFixed input side)).mp child
  · intro children
    have diagonal := original_diagonal_of_child_contacts data wf selection p d epsilon
      originalFixed input children
    have wholeContact : ∀ atom : (M).Atom,
        state ∈ (whole atom).definition73RegularContactStateSet epsilon := by
      have sideContact (side : Bool)
          (atom : (generalCutOutputData data wf selection side).incidence.Atom) :
          state ∈ (whole (generalCutOutputAtomEquiv data wf selection side atom).val).definition73RegularContactStateSet epsilon := by
        apply ((generalCutOutputRealization data wf selection side).definition73RegularContactStateSet_pullback_iff
          (generalCutOutputBranchPresentationFamily data wf selection side whole atom)
          (whole (generalCutOutputAtomEquiv data wf selection side atom).val)
          state epsilon).mp
        exact (congrArg (fun output => output ∈
          (generalCutOutputBranchPresentationFamily data wf selection side whole atom).definition73RegularContactStateSet epsilon)
          (generalCutAnchoredOutputState_eq_phaseReader data wf selection d originalFixed input side)).mpr
          (children side atom)
      intro atom
      obtain ⟨entry, rfl⟩ := (generalCutOutputAtomSumEquiv data wf selection).surjective atom
      cases entry with
      | inl atom => exact sideContact true atom
      | inr atom => exact sideContact false atom
    intro atom
    have regular := wholeContact atom
    have pairs := generalCutOriginalBranchPresentation_phasePairs wf.linePathWellFormed
      wf.parentAcyclic selection (p atom) source.1 diagonal
    exact transfer_contact (whole atom) (p atom) epsilon state source rfl rfl
      pairs.1 pairs.2 regular

end

end Boltzmann.HardSphere
