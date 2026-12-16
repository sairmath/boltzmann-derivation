module

public import Boltzmann.Estimates.Section92ActualCanonicalOriginalHeadSpeed
public import Boltzmann.Molecule.ActualNormalCCarriers
public import Boltzmann.Molecule.ActualNormalThreeFixedFamily
public import Boltzmann.Molecule.ActualMixedTwoNativeInsertion
public import Boltzmann.Molecule.ActualRegularLocalEnergy
public import Boltzmann.Estimates.ActualWholeEndEnergyBalance
public import Boltzmann.Molecule.MixedFixedRootCompositionDisjoint
public import Boltzmann.Molecule.Definition73EdgeOutputDecomposition
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Original bottom energy along the actual guarded prefix

The original star and atom carriers split signed end energy through both
literal cut readers. Each actual Two or Three fixed leaf pays a zero or
nonnegative signed energy from its genuine contact geometry. An isolated
cut uses its original bottom-end bijection directly. Source and free-child
fullness then give the single-step bottom-energy bound, and the actual
head/state HEq transports it through the original guarded prefix.

Consumer: HUB's same-original-Q Gaussian payment on the actual suffix.
The original state, physical epsilon and prefix guard are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualOriginalPrefixBottomEnergy

open Classical Boltzmann.Molecule HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open ActualNativeKeptFreeReadback ActualNativeFreeSpine
open Section92ActualWordCanonicalThreeFrameReadback
open scoped BigOperators

noncomputable section

private def signedEnergy {M : RawIncidence} {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ :=
  (∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
    ∑ edge ∈ M.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2

private def fixedReader (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection false).incidence :=
  generalCutOutputState data wf selection false
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)

private def energyPotential {M : RawIncidence} {d : ℕ}
    (p : M.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ :=
  (∑ edge : Definition73StarEdge M, ‖(state.1 edge.1).2‖ ^ 2) -
    ∑ atom : M.Atom,
      (‖((p atom).outgoingPhasePair state.1).1.2‖ ^ 2 +
        ‖((p atom).outgoingPhasePair state.1).2.2‖ ^ 2)

-- Necessary internal algebra from the published literal edge equivalence.
-- The same calculation appears privately in TerminalGaussianAllocation;
-- that private theorem cannot be invoked from another module.
private theorem energyPotential_eq_signedEnergy {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (p : M.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    energyPotential p state = signedEnergy state := by
  let energy := fun edge : M.Edge => ‖(state.1 edge).2‖ ^ 2
  letI : Fintype M.BottomEnd := Finset.fintypeCoeSort M.bottomEndEdges
  have reindex := (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots path p).sum_comp energy
  have bottomSum : (∑ edge : M.BottomEnd, energy edge.1) =
      ∑ edge ∈ M.bottomEndEdges, energy edge := Finset.sum_coe_sort _ _
  have outgoing : (∑ edge : M.Edge, energy edge) =
      (∑ edge ∈ M.bottomEndEdges, energy edge) +
        ∑ atom : M.Atom,
          (energy ((p atom).topEdgeAtSlot 0) + energy ((p atom).topEdgeAtSlot 1)) := by
    simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type,
      RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_apply_inl,
      RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_apply_inr,
      Fin.sum_univ_two, bottomSum] using reindex.symm
  have partition := Finset.sum_union (disjoint_starEdges_fixedEndEdges M) (f := energy)
  rw [starEdges_union_fixedEndEdges] at partition
  have starSum : (∑ edge : Definition73StarEdge M, energy edge.1) =
      ∑ edge ∈ M.starEdges, energy edge := Finset.sum_coe_sort _ _
  change (∑ edge : M.Edge, energy edge) = _ at partition
  dsimp only [energyPotential, signedEnergy,
    RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair]
  change (∑ edge : Definition73StarEdge M, energy edge.1) -
    (∑ atom : M.Atom,
      (energy ((p atom).topEdgeAtSlot 0) + energy ((p atom).topEdgeAtSlot 1))) = _
  rw [starSum]
  dsimp only [energy] at *
  linarith

-- The actual original-state prescription and both actual output readers.
-- Regularity produces the original affected-bond diagonal inside this proof.
private theorem actual_cut_signedEnergy_add
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) :
    signedEnergy (ActualNativeKeptFreeReadback.freeReader data wf selection d state) +
      signedEnergy (fixedReader data wf selection d state) =
      signedEnergy state := by
  let wholeState := generalCutOriginalState wf.linePathWellFormed
    wf.parentAcyclic selection state
  let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
    wf.parentAcyclic selection p
  let read := fun side : Bool => generalCutOutputState data wf selection side wholeState
  let child := fun side : Bool =>
    generalCutOutputBranchPresentationFamily data wf selection side whole
  have freeStar (edge : Definition73StarEdge
      (generalCutOutputData data wf selection true).incidence) :
      (read true).1 edge.val =
        state.1 (generalCutOutputOriginalStarSumEquiv data wf selection (Sum.inl edge)).val := by
    have same := generalCutPhaseReader_star wf.linePathWellFormed
      wf.parentAcyclic selection d state.1
      (generalCutOutputStarSumEquiv data wf selection (Sum.inl edge))
    change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d
      state.1 (generalCutOutputEdgeEquiv data wf selection true edge.val).val = _
    rw [generalCutOutputStarSumEquiv_inl_val] at same
    exact same
  have fixedStar (edge : Definition73StarEdge
      (generalCutOutputData data wf selection false).incidence) :
      (read false).1 edge.val =
        state.1 (generalCutOutputOriginalStarSumEquiv data wf selection (Sum.inr edge)).val := by
    have same := generalCutPhaseReader_star wf.linePathWellFormed
      wf.parentAcyclic selection d state.1
      (generalCutOutputStarSumEquiv data wf selection (Sum.inr edge))
    change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d
      state.1 (generalCutOutputEdgeEquiv data wf selection false edge.val).val = _
    rw [generalCutOutputStarSumEquiv_inr_val] at same
    exact same
  have starSum :
      (∑ edge : Definition73StarEdge
        (generalCutOutputData data wf selection true).incidence,
        ‖((read true).1 edge.val).2‖ ^ 2) +
      (∑ edge : Definition73StarEdge
        (generalCutOutputData data wf selection false).incidence,
        ‖((read false).1 edge.val).2‖ ^ 2) =
      ∑ edge : Definition73StarEdge data.incidence, ‖(state.1 edge.val).2‖ ^ 2 := by
    have reindex := (generalCutOutputOriginalStarSumEquiv data wf selection).sum_comp
      (fun edge => ‖(state.1 edge.val).2‖ ^ 2)
    simp only [Fintype.sum_sum_type] at reindex
    simpa only [freeStar, fixedStar] using reindex
  have diagonal := originalAffectedBondDiagonal_of_regularContact
    wf.linePathWellFormed selection d p epsilon state regular
  have outgoingRead (side : Bool)
      (atom : (generalCutOutputData data wf selection side).incidence.Atom) :
      (child side atom).outgoingPhasePair (read side).1 =
        (p (generalCutOutputAtomEquiv data wf selection side atom).val).outgoingPhasePair state.1 := by
    have outputPairs := generalCutOutput_phasePairs data wf selection side whole wholeState atom
    have originalPairs := generalCutOriginalBranchPresentation_phasePairs
      wf.linePathWellFormed wf.parentAcyclic selection
      (p (generalCutOutputAtomEquiv data wf selection side atom).val) state.1 diagonal
    exact outputPairs.2.trans originalPairs.2
  have outgoingSum :
      (∑ atom : (generalCutOutputData data wf selection true).incidence.Atom,
        (‖((child true atom).outgoingPhasePair (read true).1).1.2‖ ^ 2 +
          ‖((child true atom).outgoingPhasePair (read true).1).2.2‖ ^ 2)) +
      (∑ atom : (generalCutOutputData data wf selection false).incidence.Atom,
        (‖((child false atom).outgoingPhasePair (read false).1).1.2‖ ^ 2 +
          ‖((child false atom).outgoingPhasePair (read false).1).2.2‖ ^ 2)) =
      ∑ atom : data.incidence.Atom,
        (‖((p atom).outgoingPhasePair state.1).1.2‖ ^ 2 +
          ‖((p atom).outgoingPhasePair state.1).2.2‖ ^ 2) := by
    have reindex := (generalCutOutputAtomSumEquiv data wf selection).sum_comp
      (fun atom => ‖((p atom).outgoingPhasePair state.1).1.2‖ ^ 2 +
        ‖((p atom).outgoingPhasePair state.1).2.2‖ ^ 2)
    simp only [Fintype.sum_sum_type, generalCutOutputAtomSumEquiv_inl,
      generalCutOutputAtomSumEquiv_inr] at reindex
    simpa only [outgoingRead] using reindex
  have potentials : energyPotential (child true) (read true) +
      energyPotential (child false) (read false) = energyPotential p state := by
    dsimp only [energyPotential]
    linarith [starSum, outgoingSum]
  rw [energyPotential_eq_signedEnergy
      (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed
      (child true) (read true),
    energyPotential_eq_signedEnergy
      (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
      (child false) (read false),
    energyPotential_eq_signedEnergy wf.linePathWellFormed p state] at potentials
  exact potentials


-- Actual fixed-output regularity; this is the side=false instance of the
-- public freeReader_regularContact proof, not a fixed-fiber AE assertion.
private theorem fixedReader_regularContact
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (child : (generalCutOutputData data wf selection false).incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, fixedReader data wf selection d state ∈
      (child atom).definition73RegularContactStateSet epsilon := by
  intro atom
  let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
    wf.parentAcyclic selection presentations
  let wholeState := generalCutOriginalState wf.linePathWellFormed
    wf.parentAcyclic selection state
  let restriction := generalCutOutputRealization data wf selection false
  have contact := generalCutOriginalState_regularContact wf.linePathWellFormed
    wf.parentAcyclic selection d presentations epsilon state regular
  exact (restriction.definition73RegularContactStateSet_pullback_iff
    (child atom) (whole (restriction.atomEquiv.symm atom).val)
    wholeState epsilon).mpr (contact _)

private theorem two_end_energy {M : RawIncidence} {d : ℕ}
    (ends : Finset M.Edge) (first second : M.Edge) (different : first ≠ second)
    (shape : ∀ edge, edge ∈ ends ↔ edge = first ∨ edge = second)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (∑ edge ∈ ends, ‖(state.1 edge).2‖ ^ 2) =
      ‖(state.1 first).2‖ ^ 2 + ‖(state.1 second).2‖ ^ 2 := by
  have equal : ends = {first, second} := by
    ext edge
    simpa only [Finset.mem_insert, Finset.mem_singleton] using shape edge
  rw [equal, Finset.sum_pair different]

private theorem one_fixed_energy {M : RawIncidence} {d : ℕ} (edge : M.Edge)
    (shape : ∀ other, other ∈ M.fixedEndEdges ↔ other = edge)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (∑ other ∈ M.fixedEndEdges, ‖(state.1 other).2‖ ^ 2) =
      ‖(state.1 edge).2‖ ^ 2 := by
  have equal : M.fixedEndEdges = {edge} := by
    ext other
    simpa only [Finset.mem_singleton] using shape other
  rw [equal, Finset.sum_singleton]

-- An internal finite-geometry calculation. All its carrier hypotheses are
-- supplied below by the actual C/O factory theorems, not by the caller of
-- the prefix energy theorem. Contact is supplied by fixedReader_regularContact.
private theorem three_fixed_signed_nonnegative
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : state ∈ presentation.definition73RegularContactStateSet epsilon)
    (bottomShape : ∀ edge, edge ∈ M.bottomEndEdges ↔
      edge = presentation.bottomEdgeAtSlot 0 ∨
        edge = presentation.bottomEdgeAtSlot 1)
    (fixedShape :
      (∀ edge, edge ∈ M.fixedEndEdges ↔ edge = presentation.topEdgeAtSlot 0) ∨
      (∀ edge, edge ∈ M.fixedEndEdges ↔ edge = presentation.bottomEdgeAtSlot 0)) :
    0 ≤ signedEnergy state := by
  have bottomDifferent : presentation.bottomEdgeAtSlot 0 ≠
      presentation.bottomEdgeAtSlot 1 := by
    intro equal
    exact (by decide : (0 : Fin 2) ≠ 1)
      (presentation.bottomEdgeAtSlot_injective hpath equal)
  have bottom := two_end_energy M.bottomEndEdges
    (presentation.bottomEdgeAtSlot 0) (presentation.bottomEdgeAtSlot 1)
    bottomDifferent bottomShape state
  rcases fixedShape with fixedTop | fixedBottom
  · have fixed := one_fixed_energy (presentation.topEdgeAtSlot 0) fixedTop state
    have conserved := ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      presentation epsilon state regular
    unfold signedEnergy
    rw [bottom, conserved, fixed]
    have identity :
        (‖(state.1 (presentation.topEdgeAtSlot 0)).2‖ ^ 2 +
          ‖(state.1 (presentation.topEdgeAtSlot 1)).2‖ ^ 2) -
          ‖(state.1 (presentation.topEdgeAtSlot 0)).2‖ ^ 2 =
        ‖(state.1 (presentation.topEdgeAtSlot 1)).2‖ ^ 2 := by ring
    rw [identity]
    exact sq_nonneg _
  · have fixed := one_fixed_energy (presentation.bottomEdgeAtSlot 0) fixedBottom state
    unfold signedEnergy
    rw [bottom, fixed]
    have identity :
        (‖(state.1 (presentation.bottomEdgeAtSlot 0)).2‖ ^ 2 +
          ‖(state.1 (presentation.bottomEdgeAtSlot 1)).2‖ ^ 2) -
          ‖(state.1 (presentation.bottomEdgeAtSlot 0)).2‖ ^ 2 =
        ‖(state.1 (presentation.bottomEdgeAtSlot 1)).2‖ ^ 2 := by ring
    rw [identity]
    exact sq_nonneg _

-- Both C3 and selectedC3 have the same literal fixed output and reader.
private theorem actual_C_three_signed_nonnegative
    (source : MoleculeData) (wf : source.WellFormed) (full : source.IsFull)
    (site : source.incidence.Atom) (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wf
      (Finset.univ.erase site) false).incidence.PieceIsThree Finset.univ Finset.univ)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    0 ≤ signedEnergy (fixedReader source wf (Finset.univ.erase site) d state) := by
  obtain ⟨atom, _, child, _, _, _, _, _, _, _, side,
      bottomShape, _, _⟩ :=
    ActualNormalCCarriers.exists_fixed_family_and_carriers source wf full site kind shape
  have childRegular := fixedReader_regularContact source wf
    (Finset.univ.erase site) d epsilon state presentations child regular
  have fixedShape :
      (∀ edge, edge ∈ (generalCutOutputData source wf
          (Finset.univ.erase site) false).incidence.fixedEndEdges ↔
        edge = (child atom).topEdgeAtSlot 0) ∨
      (∀ edge, edge ∈ (generalCutOutputData source wf
          (Finset.univ.erase site) false).incidence.fixedEndEdges ↔
        edge = (child atom).bottomEdgeAtSlot 0) := by
    rcases side with top | bottom
    · exact Or.inl top.2.2
    · exact Or.inr bottom.2.2
  exact three_fixed_signed_nonnegative
    (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) false).linePathWellFormed
    (child atom) epsilon (fixedReader source wf (Finset.univ.erase site) d state)
    (childRegular atom) bottomShape fixedShape

-- O3 and selectedO3 use THIS actual O deletion, with its same certified
-- sourceWellFormed and omitted site. The chosen child family need not match
-- the original source family: regularity is presentation invariant.
private theorem actual_O_three_signed_nonnegative
    {source target : MoleculeData} (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    0 ≤ signedEnergy (fixedReader source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) d state) := by
  obtain ⟨atom, _, child, _, _, _, _, _, _, _, side, bottomShape, _⟩ :=
    ActualNormalThreeFixedFamily.exists_fixed_family_and_carriers deletion shape
  have childRegular := fixedReader_regularContact source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) d epsilon state presentations child regular
  have fixedShape :
      (∀ edge, edge ∈ (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔
        edge = (child atom).topEdgeAtSlot 0) ∨
      (∀ edge, edge ∈ (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔
        edge = (child atom).bottomEdgeAtSlot 0) := by
    rcases side with top | bottom
    · exact Or.inl top.2.2
    · exact Or.inr bottom.2.2
  exact three_fixed_signed_nonnegative
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).linePathWellFormed
    (child atom) epsilon (fixedReader source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) d state)
    (childRegular atom) bottomShape fixedShape



-- The same-side KeptStep needs no one-atom surrogate. The fixed output's
-- actual complete fixed-end carrier is either its actual bottom carrier or
-- its actual top carrier, and actual contact supplies the second equality.
private theorem actual_sameSideTwo_signed_zero
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : Nat) (epsilon : Real)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : forall atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (sameSide :
      (forall edge : (generalCutOutputData data wf selection false).incidence.Edge,
        edge ∈ (generalCutOutputData data wf selection false).incidence.fixedEndEdges ↔
          (generalCutOutputData data wf selection false).incidence.IsBottomEnd edge) ∨
      (forall edge : (generalCutOutputData data wf selection false).incidence.Edge,
        edge ∈ (generalCutOutputData data wf selection false).incidence.fixedEndEdges ↔
          (generalCutOutputData data wf selection false).incidence.IsTopEnd edge)) :
    signedEnergy (fixedReader data wf selection d state) = 0 := by
  let N := (generalCutOutputData data wf selection false).incidence
  let fixedWF := generalCutOutputData_wellFormed data wf selection false
  let child : N.Definition73AtomBranchPresentationFamily := canonicalFamily fixedWF
  let read := fixedReader data wf selection d state
  have contact : forall atom, read ∈
      (child atom).definition73RegularContactStateSet epsilon :=
    fixedReader_regularContact data wf selection d epsilon state
      presentations child regular
  rcases sameSide with allBottom | allTop
  · have ends : N.fixedEndEdges = N.bottomEndEdges := by
      ext edge
      exact allBottom edge
    change (∑ edge ∈ N.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2) -
      (∑ edge ∈ N.fixedEndEdges, ‖(read.1 edge).2‖ ^ 2) = 0
    rw [ends, sub_self]
  · have ends : N.fixedEndEdges = N.topEndEdges := by
      ext edge
      exact allTop edge
    have conserved :=
      ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy
        N fixedWF.linePathWellFormed child (fun edge => (read.1 edge).2)
        (fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact
          (child atom) epsilon read (contact atom))
    change (∑ edge ∈ N.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2) -
      (∑ edge ∈ N.fixedEndEdges, ‖(read.1 edge).2‖ ^ 2) = 0
    rw [ends, conserved, sub_self]

-- Pure actual one-atom mixed-Two geometry/contact calculation. The raw
-- hypotheses below are produced by exists_actual_mixed_two_family in the
-- next lemma. In particular, O serial readback is stronger than total energy
-- conservation and is needed for this mixed fixed designation.
private theorem mixed_O_two_signed_zero_of_regular
    {M : RawIncidence} {d : Nat} {atom : M.Atom}
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : Real) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (kind : M.atomKind atom = .O)
    (fixedShape : forall edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = presentation.topEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1)
    (bottomShape : forall edge : M.Edge, M.IsBottomEnd edge ↔
      edge = presentation.bottomEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1)
    (regular : state ∈ presentation.definition73RegularContactStateSet epsilon) :
    signedEnergy state = 0 := by
  have bottomDifferent :
      presentation.bottomEdgeAtSlot 0 ≠ presentation.bottomEdgeAtSlot 1 := by
    intro same
    exact (by decide : (0 : Fin 2) ≠ 1)
      (presentation.bottomEdgeAtSlot_injective hpath same)
  have fixedDifferent :
      presentation.topEdgeAtSlot 0 ≠ presentation.bottomEdgeAtSlot 1 :=
    ActualOneAtomMixedOFixedSource.top_zero_ne_bottom_one
      hpath presentation fixedShape
  have bottomEnergy := two_end_energy M.bottomEndEdges
    (presentation.bottomEdgeAtSlot 0) (presentation.bottomEdgeAtSlot 1)
    bottomDifferent bottomShape state
  have fixedEnergy := two_end_energy M.fixedEndEdges
    (presentation.topEdgeAtSlot 0) (presentation.bottomEdgeAtSlot 1)
    fixedDifferent fixedShape state
  have output : presentation.outgoingPhasePair state.1 =
      presentation.incomingPhasePair state.1 := by
    simpa only [kind, definition73SerialOutput] using regular.2.2
  have sameFirst : state.1 (presentation.topEdgeAtSlot 0) =
      state.1 (presentation.bottomEdgeAtSlot 0) :=
    congrArg Prod.fst output
  change (∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
    (∑ edge ∈ M.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) = 0
  rw [bottomEnergy, fixedEnergy, sameFirst, sub_self]

-- Direct call at the literal mixedTwo KeptStep. The actual fixed output,
-- actual schedule, upper/lower ports and PieceIsTwo witness are preserved.
private theorem actual_mixedTwo_signed_zero
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : Nat) (epsilon : Real)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : forall atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (shape : (generalCutOutputData data wf selection false).incidence.PieceIsTwo
      Finset.univ Finset.univ)
    (upper lower : (generalCutOutputData data wf selection false).incidence.Port)
    (upperSide : (generalCutOutputData data wf selection false).incidence.portSide upper = .top)
    (lowerSide : (generalCutOutputData data wf selection false).incidence.portSide lower = .bottom)
    (upperFixed : (generalCutOutputData data wf selection false).incidence.edgeForm
      ((generalCutOutputData data wf selection false).incidence.portEdge upper) =
        .nonemptyEnd .fixed)
    (lowerFixed : (generalCutOutputData data wf selection false).incidence.edgeForm
      ((generalCutOutputData data wf selection false).incidence.portEdge lower) =
        .nonemptyEnd .fixed) :
    signedEnergy (fixedReader data wf selection d state) = 0 := by
  let N := (generalCutOutputData data wf selection false).incidence
  let fixedWF := generalCutOutputData_wellFormed data wf selection false
  let schedule : N.Definition73AtomLinearization := canonicalSchedule fixedWF
  obtain ⟨one, child, kind, _upperRead, _lowerRead, fixedShape, bottomShape⟩ :=
    ReviewerP814MixedTwoNativeInsertion.exists_actual_mixed_two_family
      data wf selection schedule shape upper lower upperSide lowerSide upperFixed lowerFixed
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  have contact := fixedReader_regularContact data wf selection d epsilon state
    presentations child regular
  exact mixed_O_two_signed_zero_of_regular fixedWF.linePathWellFormed
    (child atom) epsilon (fixedReader data wf selection d state)
    kind fixedShape bottomShape (contact atom)

-- Isolated branch: a true bottom-carrier bijection and literal phase readback.
-- No source fullness, contact, signed-energy lemma or no-empty assumption is
-- needed for this exact identity. Empty ends remain in the source/free
-- carrier, since the original allocation already sends every empty to free.
theorem actual_isolated_bottom_energy_add
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      wf.linePathWellFormed selection))
    (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) =
      (∑ edge ∈ (generalCutOutputData data wf selection true).incidence.bottomEndEdges,
        ‖((ActualNativeKeptFreeReadback.freeReader data wf selection d state).1 edge).2‖ ^ 2) +
      (∑ edge ∈ (generalCutOutputData data wf selection false).incidence.bottomEndEdges,
        ‖((generalCutOutputState data wf selection false
          (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)).1 edge).2‖ ^ 2) := by
  let F := (generalCutOutputData data wf selection true).incidence
  let K := (generalCutOutputData data wf selection false).incidence
  let W := (generalCutData data wf selection).incidence
  let wholeState := generalCutOriginalState wf.linePathWellFormed
    wf.parentAcyclic selection state
  let left := freeReader data wf selection d state
  let right := fixedReader data wf selection d state
  let beta : F.BottomEnd ⊕ K.BottomEnd ≃ data.incidence.BottomEnd :=
    MixedFixedRootComposition.outputBottomOriginalEquiv data wf selection unaffected
  letI : Fintype F.BottomEnd := Finset.fintypeCoeSort F.bottomEndEdges
  letI : Fintype K.BottomEnd := Finset.fintypeCoeSort K.bottomEndEdges
  letI : Fintype data.incidence.BottomEnd :=
    Finset.fintypeCoeSort data.incidence.bottomEndEdges
  have wholeRead (edge : W.BottomEnd) :
      wholeState.1 edge.val = state.1
        (MixedFixedRootComposition.unaffectedBottomEquiv
          data wf selection unaffected edge).val := by
    change (RawIncidence.OvSegment.GeneralCutPhaseReader.generalCutPhaseReader
      wf.linePathWellFormed wf.parentAcyclic selection d state.1) edge.val =
      state.1 ((MixedFixedRootComposition.unaffectedEdgeEquiv
        data wf selection unaffected).symm edge.val)
    have read := MixedFixedRootComposition.phaseReader_unaffectedEdgeEquiv
      data wf selection unaffected d state.1
      ((MixedFixedRootComposition.unaffectedEdgeEquiv
        data wf selection unaffected).symm edge.val)
    rw [Equiv.apply_symm_apply] at read
    exact read
  have outputRead (side : Bool)
      (edge : (generalCutOutputData data wf selection side).incidence.BottomEnd) :
      (generalCutOutputState data wf selection side wholeState).1 edge.val =
        state.1 (MixedFixedRootComposition.unaffectedBottomEquiv
          data wf selection unaffected
          (GeneralCutOutputBoundaryKernels.generalCutOutputBottomEndDecoder
            data wf selection side edge)).val := by
    rw [generalCutOutputState_phase,
      ← GeneralCutOutputBoundaryKernels.generalCutOutputBottomEndDecoder_edge]
    exact wholeRead _
  have reindex := beta.sum_comp
    (fun edge : data.incidence.BottomEnd => ‖(state.1 edge.val).2‖ ^ 2)
  rw [Fintype.sum_sum_type] at reindex
  have leftSum :
      (∑ edge : F.BottomEnd, ‖(state.1 (beta (Sum.inl edge)).val).2‖ ^ 2) =
        ∑ edge : F.BottomEnd, ‖(left.1 edge.val).2‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro edge _
    exact (congrArg (fun phase : PhasePoint d => ‖phase.2‖ ^ 2)
      (outputRead true edge)).symm
  have rightSum :
      (∑ edge : K.BottomEnd, ‖(state.1 (beta (Sum.inr edge)).val).2‖ ^ 2) =
        ∑ edge : K.BottomEnd, ‖(right.1 edge.val).2‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro edge _
    exact (congrArg (fun phase : PhasePoint d => ‖phase.2‖ ^ 2)
      (outputRead false edge)).symm
  rw [leftSum, rightSum] at reindex
  have freeSum : (∑ edge : F.BottomEnd, ‖(left.1 edge.val).2‖ ^ 2) =
      ∑ edge ∈ F.bottomEndEdges, ‖(left.1 edge).2‖ ^ 2 := by
    change (∑ edge : ↥F.bottomEndEdges, ‖(left.1 edge.val).2‖ ^ 2) = _
    exact Finset.sum_coe_sort F.bottomEndEdges (fun edge : F.Edge => ‖(left.1 edge).2‖ ^ 2)
  have fixedSum : (∑ edge : K.BottomEnd, ‖(right.1 edge.val).2‖ ^ 2) =
      ∑ edge ∈ K.bottomEndEdges, ‖(right.1 edge).2‖ ^ 2 := by
    change (∑ edge : ↥K.bottomEndEdges, ‖(right.1 edge.val).2‖ ^ 2) = _
    exact Finset.sum_coe_sort K.bottomEndEdges (fun edge : K.Edge => ‖(right.1 edge).2‖ ^ 2)
  have sourceSum : (∑ edge : data.incidence.BottomEnd, ‖(state.1 edge.val).2‖ ^ 2) =
      ∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
    change (∑ edge : ↥data.incidence.bottomEndEdges, ‖(state.1 edge.val).2‖ ^ 2) = _
    exact Finset.sum_coe_sort data.incidence.bottomEndEdges
      (fun edge : data.incidence.Edge => ‖(state.1 edge).2‖ ^ 2)
  rw [freeSum, fixedSum, sourceSum] at reindex
  exact reindex.symm


private theorem isolated_free_bottom_energy_le
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (unaffected : IsEmpty
      (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
        wf.linePathWellFormed selection))
    (d : Nat) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (∑ edge ∈ (generalCutOutputData data wf selection true).incidence.bottomEndEdges,
      ‖((freeReader data wf selection d state).1 edge).2‖ ^ 2) ≤
    ∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
  have balance := actual_isolated_bottom_energy_add data wf selection unaffected d state
  have nonnegative : 0 ≤
      ∑ edge ∈ (generalCutOutputData data wf selection false).incidence.bottomEndEdges,
        ‖((generalCutOutputState data wf selection false
          (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)).1
            edge).2‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith only [balance, nonnegative]


private theorem free_bottom_energy_le_of_fixed_nonnegative
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (selection : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (ActualNativeFreeSpine.canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (nonnegative : 0 ≤ signedEnergy (fixedReader data wf selection d state)) :
    (∑ edge ∈ (generalCutOutputData data wf selection true).incidence.bottomEndEdges,
      ‖((ActualNativeKeptFreeReadback.freeReader data wf selection d state).1 edge).2‖ ^ 2) ≤
      ∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
  have balance := actual_cut_signedEnergy_add data wf selection d epsilon
    (ActualNativeFreeSpine.canonicalFamily wf) state regular
  have sourceFixed : data.incidence.fixedEndEdges = ∅ := full
  have freeFixed : (generalCutOutputData data wf selection true).incidence.fixedEndEdges = ∅ :=
    ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf selection full
  dsimp only [signedEnergy] at balance
  simp only [sourceFixed, freeFixed, Finset.sum_empty, sub_zero] at balance
  change 0 ≤ (∑ edge ∈ (generalCutOutputData data wf selection false).incidence.bottomEndEdges,
      ‖((fixedReader data wf selection d state).1 edge).2‖ ^ 2) -
    ∑ edge ∈ (generalCutOutputData data wf selection false).incidence.fixedEndEdges,
      ‖((fixedReader data wf selection d state).1 edge).2‖ ^ 2 at nonnegative
  linarith

private theorem kept_step_free_bottom_energy_le
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) :
    (∑ edge ∈ (generalCutOutputData data wf selection true).incidence.bottomEndEdges,
      ‖((freeReader data wf selection d state).1 edge).2‖ ^ 2) ≤
      ∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
  cases step with
  | normalThree deletion shape =>
      exact free_bottom_energy_le_of_fixed_nonnegative data wf full _ d epsilon state regular
        (actual_O_three_signed_nonnegative deletion shape d epsilon state
          (canonicalFamily wf) regular)
  | sameSideTwo deletion _ sameSide =>
      apply free_bottom_energy_le_of_fixed_nonnegative data wf full _ d epsilon state regular
      rw [actual_sameSideTwo_signed_zero data wf _ d epsilon state
        (canonicalFamily wf) regular sameSide]
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed =>
      apply free_bottom_energy_le_of_fixed_nonnegative data wf full _ d epsilon state regular
      rw [actual_mixedTwo_signed_zero data wf _ d epsilon state
        (canonicalFamily wf) regular shape upper lower upperSide lowerSide upperFixed lowerFixed]
  | normalC site kind shape _ =>
      exact free_bottom_energy_le_of_fixed_nonnegative data wf full _ d epsilon state regular
        (actual_C_three_signed_nonnegative data wf full site kind shape d epsilon state
          (canonicalFamily wf) regular)
  | twoC site _ _ side sideShape =>
      apply free_bottom_energy_le_of_fixed_nonnegative data wf full _ d epsilon state regular
      have sameSide :
          (∀ edge : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Edge,
            edge ∈ (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.fixedEndEdges ↔
              (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.IsBottomEnd edge) ∨
          (∀ edge : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Edge,
            edge ∈ (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.fixedEndEdges ↔
              (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.IsTopEnd edge) := by
        cases side with
        | bottom => exact Or.inl sideShape
        | top => exact Or.inr sideShape
      rw [actual_sameSideTwo_signed_zero data wf _ d epsilon state
        (canonicalFamily wf) regular sameSide]
  | isolated selection unaffected =>
      exact isolated_free_bottom_energy_le data wf selection unaffected d state

private theorem actual_node_free_bottom_energy_le
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (node : PeelNode data wf) (nodeCases : ActualPrefixNodeCases data wf node)
    (epsilon : ℝ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) :
    (∑ edge ∈ (generalCutOutputData data wf node.selection true).incidence.bottomEndEdges,
      ‖((freeReader data wf node.selection d state).1 edge).2‖ ^ 2) ≤
      ∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
  rcases nodeCases with kept | selectedO | selectedC
  · rcases kept with ⟨selection, step, rfl⟩
    exact kept_step_free_bottom_energy_le data wf full step d epsilon state regular
  · rcases selectedO with ⟨target, deletion, shape, rfl⟩
    exact free_bottom_energy_le_of_fixed_nonnegative data wf full _ d epsilon state regular
      (actual_O_three_signed_nonnegative deletion shape d epsilon state
        (canonicalFamily wf) regular)
  · rcases selectedC with ⟨site, kind, shape, rfl⟩
    exact free_bottom_energy_le_of_fixed_nonnegative data wf full _ d epsilon state regular
      (actual_C_three_signed_nonnegative data wf full site kind shape d epsilon state
        (canonicalFamily wf) regular)

private theorem transport_prefix_energy {target : MoleculeData} {d : ℕ}
    (property : (R : FreeRemainder target) →
      Definition73AllEdgeRealAssociatedVariables d R.data.incidence → Prop)
    {first second : FreeRemainder target}
    {firstState : Definition73AllEdgeRealAssociatedVariables d first.data.incidence}
    {secondState : Definition73AllEdgeRealAssociatedVariables d second.data.incidence}
    (sameRemainder : first = second) (sameState : HEq firstState secondState)
    (facts : property second secondState) : property first firstState := by
  cases sameRemainder
  have same := eq_of_heq sameState
  exact same.symm ▸ facts

/-- The actual guarded prefix cannot increase the original bottom energy.
Every removed fixed node is paid by its own genuine contact geometry. -/
theorem actual_build_prefix_bottom_energy_le
    {d : ℕ} {epsilon : ℝ} {source : InitialGainMolecule}
    {family : Family} {constants : Constants}
    {input : QualifiedSourceInput source family d epsilon}
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (n : ℕ)
    (guard : n = 0 ∨ n <
      (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (targetRegular : ∀ atom, state ∈
      (ActualNativeFreeSpine.canonicalFamily (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet epsilon) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    let read := actualBuildPrefixState output leaf no33B n d state
    (∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2) ≤
      ∑ edge ∈ (output.word.target leaf.1).incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
  let target := output.word.target leaf.1
  let property : (R : FreeRemainder target) →
      Definition73AllEdgeRealAssociatedVariables d R.data.incidence → Prop := fun R read =>
    (∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2) ≤
      ∑ edge ∈ target.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2
  have prefixes : ∀ index, index = 0 ∨ index <
      (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length →
      property (actualBuildPrefixFreeRemainder output leaf no33B index)
        (actualBuildPrefixState output leaf no33B index d state) := by
    intro index
    induction index with
    | zero =>
        intro _
        exact le_refl _
    | succ index previous =>
        intro valid
        have more : index + 1 <
            (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length := by
          rcases valid with zero | before
          · omega
          · exact before
        have before : index = 0 ∨ index <
            (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length :=
          Or.inr (Nat.lt_of_succ_lt more)
        have inherited := previous before
        let R := actualBuildPrefixFreeRemainder output leaf no33B index
        let read := actualBuildPrefixState output leaf no33B index d state
        have regular := (Section92ActualCanonicalOriginalHeadSpeed.actual_build_prefix_target_incoming_speed output leaf no33B state targetRegular
            index before).1
        obtain ⟨node, next, nodeCases, _, readEq⟩ :=
          actual_build_prefix_head output leaf no33B index more
        have peeled : property (R.peel node.selection)
            (ActualNativeKeptFreeReadback.freeReader R.data R.wf node.selection d read) := by
          exact (actual_node_free_bottom_energy_le R.data R.wf R.full node nodeCases
            epsilon read regular).trans inherited
        exact transport_prefix_energy property next (readEq d state) peeled
  exact prefixes n guard


/-- The literal signed end-energy balance, exposed for HUB's same-gamma Gaussian recursion. -/
theorem actual_cut_signed_end_energy_add
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈
      (presentations atom).definition73RegularContactStateSet epsilon) :
    let free := generalCutOutputData data wf selection true
    let fixed := generalCutOutputData data wf selection false
    let freeState := ActualNativeKeptFreeReadback.freeReader data wf selection d state
    let fixedState := generalCutOutputState data wf selection false
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)
    ((∑ edge ∈ free.incidence.bottomEndEdges, ‖(freeState.1 edge).2‖ ^ 2) -
        ∑ edge ∈ free.incidence.fixedEndEdges, ‖(freeState.1 edge).2‖ ^ 2) +
      ((∑ edge ∈ fixed.incidence.bottomEndEdges, ‖(fixedState.1 edge).2‖ ^ 2) -
        ∑ edge ∈ fixed.incidence.fixedEndEdges, ‖(fixedState.1 edge).2‖ ^ 2) =
      ((∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
        ∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) := by
  exact actual_cut_signedEnergy_add data wf selection d epsilon presentations state regular


/-- The actual node's adjacent free-output energy bound, for HUB's same-gamma step. -/
theorem actual_node_free_bottom_energy_le_of_cases
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (node : PeelNode data wf) (nodeCases : ActualPrefixNodeCases data wf node)
    (epsilon : ℝ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) :
    (∑ edge ∈ (generalCutOutputData data wf node.selection true).incidence.bottomEndEdges,
      ‖((ActualNativeKeptFreeReadback.freeReader data wf node.selection d state).1 edge).2‖ ^ 2) ≤
      ∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
  exact actual_node_free_bottom_energy_le data wf full node nodeCases epsilon state regular

end
end Boltzmann.Estimates.Section92ActualOriginalPrefixBottomEnergy
