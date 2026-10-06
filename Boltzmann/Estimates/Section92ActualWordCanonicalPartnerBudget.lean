module

public import Boltzmann.Estimates.Section92CanonicalCOriginalPartnerGaussian
public import Boltzmann.Estimates.Section92ActualWordGaussianAllocation
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance

/-!
# The actual kept C leaf consumes its canonical partner Gaussian once

At a literal kept normal-C head of the same cut tree, keep every complete
component of its fixed leaf. Their signed Gaussian product is the fixed
output's signed energy by the existing complete-tree identity. The actual
canonical native presentation and schedule identify this signed energy
with the SAME slot-one partner: bottom-last directly, top-first using the
genuine contact inherited from the original head state.

The fixed tuple is read from the SAME free chart value. Original contact
supplies child contact pointwise, and presentation independence transfers
it to the canonical family used by the original-Q native consumer. No AE
statement is restricted to a tuple, no independent kernel is substituted,
and all remaining free terminals (including empty ones) retain their
literal signed budget. Consumer: the complete word Gaussian allocation
before the canonical C part of the original J integral. No whole rate or
good/bad classification is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordCanonicalPartnerBudget

open Classical Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral GeneralCutFreeFixedParameters
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact Section14TerminalGaussianAllocation
open ActualNormalCNativeState ActualNativeFreeSpine ActualWholeEndEnergyBalance
open scoped BigOperators

noncomputable section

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
    (∑ other ∈ M.fixedEndEdges, ‖(state.1 other).2‖ ^ 2) = ‖(state.1 edge).2‖ ^ 2 := by
  have equal : M.fixedEndEdges = {edge} := by
    ext other
    simpa only [Finset.mem_singleton] using shape other
  rw [equal, Finset.sum_singleton]

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "bwf" => generalCutOutputData_wellFormed source wf S false

theorem canonical_bottom_signed_energy
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : source.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = source.incidence.atomCount)
    {d : ℕ} (atom : (B).incidence.Atom)
    (child : Definition73AllEdgeRealAssociatedVariables d (B).incidence) :
    ((∑ edge ∈ (B).incidence.bottomEndEdges, ‖(child.1 edge).2‖ ^ 2) -
      ∑ edge ∈ (B).incidence.fixedEndEdges, ‖(child.1 edge).2‖ ^ 2) =
      ‖(child.1 ((nativePresentations source wf site full kind shape
        (canonicalFamily wf) atom).bottomEdgeAtSlot 1)).2‖ ^ 2 := by
  let p := nativePresentations source wf site full kind shape (canonicalFamily wf) atom
  have different : p.bottomEdgeAtSlot 0 ≠ p.bottomEdgeAtSlot 1 := by
    intro equal
    exact (by decide : (0 : Fin 2) ≠ 1) (p.bottomEdgeAtSlot_injective (bwf).linePathWellFormed equal)
  have bottom := two_end_energy (B).incidence.bottomEndEdges
    (p.bottomEdgeAtSlot 0) (p.bottomEdgeAtSlot 1) different
    (fun edge => bottomShape source wf site full kind shape (canonicalFamily wf) atom edge) child
  have fixed := one_fixed_energy (p.bottomEdgeAtSlot 0)
    (fixedShape source wf site full kind shape schedule last (canonicalFamily wf) atom) child
  rw [bottom, fixed]
  ring

theorem canonical_top_signed_energy
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : source.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    {d : ℕ} (epsilon : ℝ) (atom : (B).incidence.Atom)
    (child : Definition73AllEdgeRealAssociatedVariables d (B).incidence)
    (regular : ∀ a, child ∈ (nativePresentations source wf site full kind shape
      (canonicalFamily wf) a).definition73RegularContactStateSet epsilon) :
    ((∑ edge ∈ (B).incidence.bottomEndEdges, ‖(child.1 edge).2‖ ^ 2) -
      ∑ edge ∈ (B).incidence.fixedEndEdges, ‖(child.1 edge).2‖ ^ 2) =
      ‖(child.1 ((nativePresentations source wf site full kind shape
        (canonicalFamily wf) atom).topEdgeAtSlot 1)).2‖ ^ 2 := by
  let family := nativePresentations source wf site full kind shape (canonicalFamily wf)
  let p := family atom
  have different : p.topEdgeAtSlot 0 ≠ p.topEdgeAtSlot 1 := by
    intro equal
    exact (by decide : (0 : Fin 2) ≠ 1) (p.topEdgeAtSlot_injective (bwf).linePathWellFormed equal)
  have top := two_end_energy (B).incidence.topEndEdges
    (p.topEdgeAtSlot 0) (p.topEdgeAtSlot 1) different
    (fun edge => ActualTopCNativeGeometry.topShape source wf site full kind shape
      (canonicalFamily wf) atom edge) child
  have fixed := one_fixed_energy (p.topEdgeAtSlot 0)
    (ActualTopCNativeGeometry.fixedShape source wf site full kind shape schedule first
      (canonicalFamily wf) atom) child
  have balance := sum_topEnd_energy_eq_sum_bottomEnd_energy (B).incidence
    (bwf).linePathWellFormed family (fun edge => (child.1 edge).2)
    (fun a => ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      (family a) epsilon child (regular a))
  rw [← balance, top, fixed]
  ring

private theorem inherited_fixed_regular
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (d : ℕ) (epsilon : ℝ)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : Definition73FixedPhaseConfiguration d source.incidence)
    (input : Definition73RealAssociatedVariables d source.incidence)
    (regular : ∀ atom, (definition73GlueFixedPhase d source.incidence originalFixed input.1,
      input.2) ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    let chart := generalCutOutputRealAssociatedMeasurableEquiv source wf S d input
    let fixed := generalCutOutputFixedParameters source wf S d false
      (generalCutAnchoredParameters source wf S d originalFixed chart.1)
    ∀ atom, (definition73GlueFixedPhase d (B).incidence fixed chart.2.1, chart.2.2) ∈
      (nativePresentations source wf site full kind shape
        (canonicalFamily wf) atom).definition73RegularContactStateSet epsilon := by
  intro chart fixed atom
  have contact := (HardSphere.q1217_actual_cut_contact_iff source wf S presentations
    d epsilon originalFixed input).mp regular false atom
  let inherited := generalCutOutputBranchPresentationFamily source wf S false
    (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic S
      presentations)
  have read : (definition73GlueFixedPhase d (B).incidence fixed chart.2.1, chart.2.2) ∈
      (inherited atom).definition73RegularContactStateSet epsilon := by
    simpa only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
      generalCutWholeOutputMeasurableEquiv_original] using contact
  rw [← RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
    (bwf).linePathWellFormed (inherited atom)
    (nativePresentations source wf site full kind shape (canonicalFamily wf) atom) epsilon]
  exact read

private def terminalGaussian {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) (gamma : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (terminal : TerminalComponent tree) : ℝ :=
  Real.exp (-gamma * ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
    ‖((terminalState tree d fixed input terminal).1 edge).2‖ ^ 2) -
    ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
      ‖((terminalState tree d fixed input terminal).1 edge).2‖ ^ 2))

private theorem terminalGaussian_inl
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (selection : Finset data.incidence.Atom)
    (free : CutTree (generalCutOutputData data wellFormed selection true)
      (generalCutOutputData_wellFormed data wellFormed selection true))
    (fixed : CutTree (generalCutOutputData data wellFormed selection false)
      (generalCutOutputData_wellFormed data wellFormed selection false))
    (d : ℕ) (gamma : ℝ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (terminal : TerminalComponent free) :
    terminalGaussian (.cut selection free fixed) d gamma originalFixed input (Sum.inl terminal) =
      terminalGaussian free d gamma
        (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
        (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).1
        terminal := rfl

private theorem terminalGaussian_inr
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (selection : Finset data.incidence.Atom)
    (free : CutTree (generalCutOutputData data wellFormed selection true)
      (generalCutOutputData_wellFormed data wellFormed selection true))
    (fixed : CutTree (generalCutOutputData data wellFormed selection false)
      (generalCutOutputData_wellFormed data wellFormed selection false))
    (d : ℕ) (gamma : ℝ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (terminal : TerminalComponent fixed) :
    let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input
    terminalGaussian (.cut selection free fixed) d gamma originalFixed input (Sum.inr terminal) =
      terminalGaussian fixed d gamma
        (generalCutOutputFixedParameters data wellFormed selection d false
          (generalCutAnchoredParameters data wellFormed selection d originalFixed chart.1))
        chart.2 terminal := by
  intro chart
  unfold terminalGaussian
  rw [terminalState_inr]
  rfl

private theorem cut_terminal_gaussian_product
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (selection : Finset data.incidence.Atom)
    (free : CutTree (generalCutOutputData data wellFormed selection true)
      (generalCutOutputData_wellFormed data wellFormed selection true))
    (fixed : CutTree (generalCutOutputData data wellFormed selection false)
      (generalCutOutputData_wellFormed data wellFormed selection false))
    (d : ℕ) (gamma : ℝ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence) :
    let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input
    let freeFixed := generalCutFreeFixedParameters data wellFormed selection d originalFixed
    let fixedFixed := generalCutOutputFixedParameters data wellFormed selection d false
      (generalCutAnchoredParameters data wellFormed selection d originalFixed chart.1)
    (∏ terminal : TerminalComponent (.cut selection free fixed),
      terminalGaussian (.cut selection free fixed) d gamma originalFixed input terminal) =
      (∏ terminal : TerminalComponent free, terminalGaussian free d gamma freeFixed chart.1 terminal) *
      (∏ terminal : TerminalComponent fixed, terminalGaussian fixed d gamma fixedFixed chart.2 terminal) := by
  intro chart freeFixed fixedFixed
  let factor := terminalGaussian (.cut selection free fixed) d gamma originalFixed input
  have enumeration : (∏ terminal : TerminalComponent (.cut selection free fixed), factor terminal) =
      ∏ terminal : TerminalComponent free ⊕ TerminalComponent fixed, factor terminal := by
    apply Finset.prod_congr
    · exact congrArg (fun enumeration : Fintype (TerminalComponent free ⊕ TerminalComponent fixed) =>
        @Finset.univ _ enumeration) (Subsingleton.elim _ _)
    · intro terminal _
      rfl
  change (∏ terminal : TerminalComponent (.cut selection free fixed), factor terminal) = _
  rw [enumeration, Fintype.prod_sum_type]
  simp only [factor, terminalGaussian_inl, terminalGaussian_inr]
  rfl

/-- The complete actual bottom-last C fixed leaf receives precisely its
canonical native partner Gaussian. All other terminals keep their budget;
the copied tuple belongs to the same supplied free chart value. -/
theorem canonical_bottom_head_terminal_gaussian_product
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : source.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = source.incidence.atomCount)
    (free : CutTree (A) (generalCutOutputData_wellFormed source wf S true))
    (d : ℕ) (epsilon gamma : ℝ) (atom : (B).incidence.Atom)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : Definition73FixedPhaseConfiguration d source.incidence)
    (input : Definition73RealAssociatedVariables d source.incidence)
    (regular : ∀ a, (definition73GlueFixedPhase d source.incidence originalFixed input.1,
      input.2) ∈ (presentations a).definition73RegularContactStateSet epsilon) :
    let tree := CutTree.cut S free (.leaf (B) (bwf))
    let chart := generalCutOutputRealAssociatedMeasurableEquiv source wf S d input
    let freeFixed := generalCutFreeFixedParameters source wf S d originalFixed
    let fixed := generalCutOutputFixedParameters source wf S d false
      (generalCutAnchoredParameters source wf S d originalFixed chart.1)
    let child := (definition73GlueFixedPhase d (B).incidence fixed chart.2.1, chart.2.2)
    (∏ terminal : TerminalComponent tree,
      Real.exp (-gamma * ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
        ‖((terminalState tree d originalFixed input terminal).1 edge).2‖ ^ 2) -
        ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
          ‖((terminalState tree d originalFixed input terminal).1 edge).2‖ ^ 2))) =
      (∏ terminal : TerminalComponent free,
        Real.exp (-gamma * ((∑ edge ∈ (terminalData free terminal).incidence.bottomEndEdges,
          ‖((terminalState free d freeFixed chart.1 terminal).1 edge).2‖ ^ 2) -
          ∑ edge ∈ (terminalData free terminal).incidence.fixedEndEdges,
            ‖((terminalState free d freeFixed chart.1 terminal).1 edge).2‖ ^ 2))) *
      Real.exp (-gamma * ‖(child.1 ((nativePresentations source wf site full kind shape
        (canonicalFamily wf) atom).bottomEdgeAtSlot 1)).2‖ ^ 2) := by
  intro tree chart freeFixed fixed child
  change (∏ terminal : TerminalComponent tree,
    terminalGaussian tree d gamma originalFixed input terminal) =
    (∏ terminal : TerminalComponent free,
      terminalGaussian free d gamma freeFixed chart.1 terminal) * _
  rw [cut_terminal_gaussian_product S free (.leaf (B) (bwf)) d gamma originalFixed input]
  congr 1
  unfold terminalGaussian
  let family := nativePresentations source wf site full kind shape (canonicalFamily wf)
  have childRegular := inherited_fixed_regular source wf site full kind shape
    d epsilon presentations originalFixed input regular
  have contacts := terminal_regularContact_of_original (.leaf (B) (bwf)) d
    family epsilon fixed chart.2 childRegular
  rw [terminal_endGaussian_product (.leaf (B) (bwf)) d family epsilon gamma fixed chart.2 contacts]
  rw [canonical_bottom_signed_energy source wf site full kind shape schedule last atom child]

/-- At an actual top-first head, inherited genuine contact supplies the
top/bottom energy equality. The same canonical slot-one partner is paid
once by the whole fixed leaf, retaining all remaining terminal budgets. -/
theorem canonical_top_head_terminal_gaussian_product
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : source.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (free : CutTree (A) (generalCutOutputData_wellFormed source wf S true))
    (d : ℕ) (epsilon gamma : ℝ) (atom : (B).incidence.Atom)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : Definition73FixedPhaseConfiguration d source.incidence)
    (input : Definition73RealAssociatedVariables d source.incidence)
    (regular : ∀ a, (definition73GlueFixedPhase d source.incidence originalFixed input.1,
      input.2) ∈ (presentations a).definition73RegularContactStateSet epsilon) :
    let tree := CutTree.cut S free (.leaf (B) (bwf))
    let chart := generalCutOutputRealAssociatedMeasurableEquiv source wf S d input
    let freeFixed := generalCutFreeFixedParameters source wf S d originalFixed
    let fixed := generalCutOutputFixedParameters source wf S d false
      (generalCutAnchoredParameters source wf S d originalFixed chart.1)
    let child := (definition73GlueFixedPhase d (B).incidence fixed chart.2.1, chart.2.2)
    (∏ terminal : TerminalComponent tree,
      Real.exp (-gamma * ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
        ‖((terminalState tree d originalFixed input terminal).1 edge).2‖ ^ 2) -
        ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
          ‖((terminalState tree d originalFixed input terminal).1 edge).2‖ ^ 2))) =
      (∏ terminal : TerminalComponent free,
        Real.exp (-gamma * ((∑ edge ∈ (terminalData free terminal).incidence.bottomEndEdges,
          ‖((terminalState free d freeFixed chart.1 terminal).1 edge).2‖ ^ 2) -
          ∑ edge ∈ (terminalData free terminal).incidence.fixedEndEdges,
            ‖((terminalState free d freeFixed chart.1 terminal).1 edge).2‖ ^ 2))) *
      Real.exp (-gamma * ‖(child.1 ((nativePresentations source wf site full kind shape
        (canonicalFamily wf) atom).topEdgeAtSlot 1)).2‖ ^ 2) := by
  intro tree chart freeFixed fixed child
  change (∏ terminal : TerminalComponent tree,
    terminalGaussian tree d gamma originalFixed input terminal) =
    (∏ terminal : TerminalComponent free,
      terminalGaussian free d gamma freeFixed chart.1 terminal) * _
  rw [cut_terminal_gaussian_product S free (.leaf (B) (bwf)) d gamma originalFixed input]
  congr 1
  unfold terminalGaussian
  let family := nativePresentations source wf site full kind shape (canonicalFamily wf)
  have childRegular := inherited_fixed_regular source wf site full kind shape
    d epsilon presentations originalFixed input regular
  have contacts := terminal_regularContact_of_original (.leaf (B) (bwf)) d
    family epsilon fixed chart.2 childRegular
  rw [terminal_endGaussian_product (.leaf (B) (bwf)) d family epsilon gamma fixed chart.2 contacts]
  rw [canonical_top_signed_energy source wf site full kind shape schedule first
    epsilon atom child childRegular]

end

end Boltzmann.Estimates.Section92ActualWordCanonicalPartnerBudget
