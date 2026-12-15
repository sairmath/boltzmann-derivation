module

public import Boltzmann.Molecule.NestedOriginalClassDisintegration

/-!
# The actual child split of one first-affected original class


Proposition 8.14 and Remark 8.15, printed pp.72--74. The first-free
original bonds are sent through the existing actual first-free star
chart. The second-free subset is their filter by the CHILD'S actual
OriginalStarSide, then the image of their original bond labels. Its
containment in the parent's actual freeBondFinset is proved internally.

The second-free and second-fixed star readers retain the SAME original
labels through BOTH existing cut charts. A first-affected original bond
need not remain a bond after the first cut; all readers use the actual
nonfixed star carriers, without assuming a child canonical O-class.

The two existing normalized original-chain disintegration theorems are
instantiated at this constructed subset. A nonempty actual subset chooses
its anchor internally; when it is empty, the original root remains in the
middle parent-free chain and the empty outer volume has mass one. There
is no arbitrary subset, inside, alignment or normalization premise.

Both fixed complements may be empty, and all natural dimensions remain.
These are per-original-parent-class laws, not whole-family nested source
disintegration, conditional fixed-bottom laws or a profile-limit exchange.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNestedParentClassSplit

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts OriginalVectorMeasure
open RawIncidence.OvSegment.GeneralCutStarData
open RawIncidence.OvSegment.SelectedBondConditionalMeasure
open ActualCutStarVectorSplit ActualClassConditionalMeasure NestedOriginalClassDisintegration
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputVolume
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Class" => AffectedOriginalClass hp selection
local notation "Segment" edgeClass => canonicalOriginalSegment hp (Subtype.val edgeClass)
local notation "ParentBond" edgeClass => BondOnSide data wf selection true edgeClass
local notation "FreeData" => generalCutOutputData data wf selection true
local notation "FreeWF" => generalCutOutputData_wellFormed data wf selection true

/-- The actual first-free star containing a given original parent-free
bond coordinate; it need not have bond edge-form after the first cut. -/
def parentFreeBondOutput (edgeClass : Class) (bond : ParentBond edgeClass) :
    Definition73StarEdge (MoleculeData.incidence FreeData) :=
  starBlocksOutputEquiv data wf selection true (Sum.inr ⟨edgeClass, bond⟩)

variable (childSelection : Finset
  (MoleculeData.incidence (generalCutOutputData data wf selection true)).Atom)

/-- The SECOND actual free allocation, filtered on first-free original
bonds and then imaged to their original bond labels. -/
def secondFreeBonds (edgeClass : Class) : Finset (OriginalBond (Segment edgeClass)) :=
  (Finset.univ.filter fun bond : ParentBond edgeClass =>
    OriginalStarSide FreeData FreeWF childSelection
      (parentFreeBondOutput data wf selection edgeClass bond) = true).image Subtype.val

/-- Containment in the actual first-free set is proved, not supplied. -/
theorem secondFreeBonds_subset (edgeClass : Class) :
    secondFreeBonds data wf selection childSelection edgeClass ⊆
      freeBondFinset data wf selection edgeClass := by
  intro original member
  obtain ⟨bond, _chosen, rfl⟩ := Finset.mem_image.mp member
  exact (mem_freeBondFinset_iff data wf selection edgeClass bond.val).mpr bond.property

/-- Membership is precisely actual child-free allocation of the SAME
parent-free star, not an independent choice of original coordinates. -/
theorem mem_secondFreeBonds_iff (edgeClass : Class) (bond : ParentBond edgeClass) :
    bond.val ∈ secondFreeBonds data wf selection childSelection edgeClass ↔
      OriginalStarSide FreeData FreeWF childSelection
        (parentFreeBondOutput data wf selection edgeClass bond) = true := by
  constructor
  · intro member
    obtain ⟨other, chosen, same⟩ := Finset.mem_image.mp member
    have equal : other = bond := Subtype.ext same
    subst other
    exact (Finset.mem_filter.mp chosen).2
  · intro allocation
    exact Finset.mem_image.mpr ⟨bond,
      Finset.mem_filter.mpr ⟨Finset.mem_univ bond, allocation⟩, rfl⟩

private def selectedParentBond (edgeClass : Class)
    (bond : SelectedBond (Segment edgeClass)
      (secondFreeBonds data wf selection childSelection edgeClass)) : ParentBond edgeClass :=
  freeBondFinsetSubtypeEquiv data wf selection edgeClass
    ⟨bond.val, secondFreeBonds_subset data wf selection childSelection edgeClass bond.property⟩

/-- Actual second-free star, through the existing child output chart. -/
def secondFreeBondOutput (edgeClass : Class)
    (bond : SelectedBond (Segment edgeClass)
      (secondFreeBonds data wf selection childSelection edgeClass)) :
    Definition73StarEdge (MoleculeData.incidence
      (generalCutOutputData FreeData FreeWF childSelection true)) :=
  (outputStarOriginalSubtypeEquiv FreeData FreeWF childSelection true).symm
    ⟨parentFreeBondOutput data wf selection edgeClass
      (selectedParentBond data wf selection childSelection edgeClass bond),
      (mem_secondFreeBonds_iff data wf selection childSelection edgeClass
        (selectedParentBond data wf selection childSelection edgeClass bond)).mp bond.property⟩

/-- Every first-free coordinate outside the actual second-free subset
is on the actual second-fixed output; no third allocation is possible. -/
def secondFixedBondOutput (edgeClass : Class)
    (bond : {bond : ParentBond edgeClass //
      bond.val ∉ secondFreeBonds data wf selection childSelection edgeClass}) :
    Definition73StarEdge (MoleculeData.incidence
      (generalCutOutputData FreeData FreeWF childSelection false)) :=
  (outputStarOriginalSubtypeEquiv FreeData FreeWF childSelection false).symm
    ⟨parentFreeBondOutput data wf selection edgeClass bond.val, by
      cases allocation : OriginalStarSide FreeData FreeWF childSelection
        (parentFreeBondOutput data wf selection edgeClass bond.val) with
      | false => rfl
      | true => exact False.elim (bond.property
          ((mem_secondFreeBonds_iff data wf selection childSelection edgeClass bond.val).mpr
            allocation))⟩

private theorem secondFreeBondOutput_parent (edgeClass : Class)
    (bond : SelectedBond (Segment edgeClass)
      (secondFreeBonds data wf selection childSelection edgeClass)) :
    outputOriginalStar FreeData FreeWF childSelection true
      (secondFreeBondOutput data wf selection childSelection edgeClass bond) =
        parentFreeBondOutput data wf selection edgeClass
          (selectedParentBond data wf selection childSelection edgeClass bond) := by
  exact congrArg Subtype.val
    ((outputStarOriginalSubtypeEquiv FreeData FreeWF childSelection true).apply_symm_apply _)

private theorem secondFixedBondOutput_parent (edgeClass : Class)
    (bond : {bond : ParentBond edgeClass //
      bond.val ∉ secondFreeBonds data wf selection childSelection edgeClass}) :
    outputOriginalStar FreeData FreeWF childSelection false
      (secondFixedBondOutput data wf selection childSelection edgeClass bond) =
        parentFreeBondOutput data wf selection edgeClass bond.val := by
  exact congrArg Subtype.val
    ((outputStarOriginalSubtypeEquiv FreeData FreeWF childSelection false).apply_symm_apply _)

/-- Reading back through BOTH actual outputs recovers the original label. -/
theorem secondFreeBondOutput_original (edgeClass : Class)
    (bond : SelectedBond (Segment edgeClass)
      (secondFreeBonds data wf selection childSelection edgeClass)) :
    (outputOriginalStar data wf selection true
      (outputOriginalStar FreeData FreeWF childSelection true
        (secondFreeBondOutput data wf selection childSelection edgeClass bond))).val =
      bond.val.val.val := by
  rw [secondFreeBondOutput_parent, parentFreeBondOutput, outputOriginalStar_bond]
  rfl

/-- The second-fixed reader likewise retains its literal original bond. -/
theorem secondFixedBondOutput_original (edgeClass : Class)
    (bond : {bond : ParentBond edgeClass //
      bond.val ∉ secondFreeBonds data wf selection childSelection edgeClass}) :
    (outputOriginalStar data wf selection true
      (outputOriginalStar FreeData FreeWF childSelection false
        (secondFixedBondOutput data wf selection childSelection edgeClass bond))).val =
      bond.val.val.val.val := by
  rw [secondFixedBondOutput_parent, parentFreeBondOutput, outputOriginalStar_bond]
  rfl

/-- Literal original-source phase readback through the first-free then
second-free actual charts, before any diagonal or measure restriction. -/
theorem secondFree_phase_readback (d : ℕ) (edgeClass : Class)
    (source : Definition73StarPhaseConfiguration d data.incidence)
    (bond : SelectedBond (Segment edgeClass)
      (secondFreeBonds data wf selection childSelection edgeClass)) :
    (generalCutOutputPhaseMeasurableEquiv FreeData FreeWF childSelection d
      (generalCutOutputPhaseMeasurableEquiv data wf selection d source).1).1
      (secondFreeBondOutput data wf selection childSelection edgeClass bond) =
      source (originalStarBlockEquiv hp selection
        (Sum.inr ⟨edgeClass, bond.val⟩)) := by
  have childRead := generalCutOutputRealAssociatedMeasurableEquiv_free_phase
    FreeData FreeWF childSelection d
    ((generalCutOutputPhaseMeasurableEquiv data wf selection d source).1, fun _ => 0)
    (secondFreeBondOutput data wf selection childSelection edgeClass bond)
  have parentRead := generalCutOutputRealAssociatedMeasurableEquiv_free_phase
    data wf selection d (source, fun _ => 0)
    (outputOriginalStar FreeData FreeWF childSelection true
      (secondFreeBondOutput data wf selection childSelection edgeClass bond))
  calc
    _ = _ := childRead
    _ = _ := parentRead
    _ = _ := by
      apply congrArg source
      apply Subtype.ext
      exact secondFreeBondOutput_original data wf selection childSelection edgeClass bond

/-- The corresponding second-fixed phase reads the same original source
coordinate; the first-fixed block is untouched by this second split. -/
theorem secondFixed_phase_readback (d : ℕ) (edgeClass : Class)
    (source : Definition73StarPhaseConfiguration d data.incidence)
    (bond : {bond : ParentBond edgeClass //
      bond.val ∉ secondFreeBonds data wf selection childSelection edgeClass}) :
    (generalCutOutputPhaseMeasurableEquiv FreeData FreeWF childSelection d
      (generalCutOutputPhaseMeasurableEquiv data wf selection d source).1).2
      (secondFixedBondOutput data wf selection childSelection edgeClass bond) =
      source (originalStarBlockEquiv hp selection
        (Sum.inr ⟨edgeClass, bond.val.val⟩)) := by
  have childRead := generalCutOutputRealAssociatedMeasurableEquiv_fixed_phase
    FreeData FreeWF childSelection d
    ((generalCutOutputPhaseMeasurableEquiv data wf selection d source).1, fun _ => 0)
    (secondFixedBondOutput data wf selection childSelection edgeClass bond)
  have parentRead := generalCutOutputRealAssociatedMeasurableEquiv_free_phase
    data wf selection d (source, fun _ => 0)
    (outputOriginalStar FreeData FreeWF childSelection false
      (secondFixedBondOutput data wf selection childSelection edgeClass bond))
  calc
    _ = _ := childRead
    _ = _ := parentRead
    _ = _ := by
      apply congrArg source
      apply Subtype.ext
      exact secondFixedBondOutput_original data wf selection childSelection edgeClass bond

/-- The actual nonempty second-free subset supplies its own anchor and
inside proof to the existing normalized three-way original-chain law. -/
theorem lintegral_originalChain_actual_nestedSplit (d : ℕ) (edgeClass : Class)
    (nonempty : (secondFreeBonds data wf selection childSelection edgeClass).Nonempty)
    {Q : (SelectedBond (Segment edgeClass)
        (secondFreeBonds data wf selection childSelection edgeClass) → PhasePoint d) ×
      ({bond : ParentBond edgeClass //
        bond.val ∉ secondFreeBonds data wf selection childSelection edgeClass} → PhasePoint d) ×
      FixedPhase data wf selection d edgeClass → ℝ≥0∞}
    (hQ : Measurable Q) :
    let anchor : SelectedBond (Segment edgeClass)
      (secondFreeBonds data wf selection childSelection edgeClass) :=
      ⟨Classical.choose nonempty, Classical.choose_spec nonempty⟩
    ∫⁻ original, Q (nestedClassSplit data wf selection d edgeClass
        (secondFreeBonds data wf selection childSelection edgeClass)
        (secondFreeBonds_subset data wf selection childSelection edgeClass) original)
      ∂affectedOriginalVectorChainMeasure hp ha selection d edgeClass =
      ∫⁻ free, ∫⁻ middle, ∫⁻ fixed, Q (free, middle, fixed)
        ∂actualFixedCopyFiber data wf selection d edgeClass
          ((parentFreeSplit data wf selection d edgeClass
            (secondFreeBonds data wf selection childSelection edgeClass)
            (secondFreeBonds_subset data wf selection childSelection edgeClass)).symm
              (free, middle))
        ∂secondFixedCopyFiber data wf selection d edgeClass
          (secondFreeBonds data wf selection childSelection edgeClass) anchor free
        ∂selectedChainMeasure (Segment edgeClass)
          (secondFreeBonds data wf selection childSelection edgeClass) d
          ⟨anchor.val, anchor.property⟩ := by
  intro anchor
  exact lintegral_originalChain_nestedSplit data wf selection d edgeClass
    (secondFreeBonds data wf selection childSelection edgeClass)
    (secondFreeBonds_subset data wf selection childSelection edgeClass) anchor hQ

/-- If the ACTUAL second-free carrier is empty, its empty outer volume
is retained and the single original root stays in the middle parent-free
chain. The fixed copy fiber is unchanged; no empty selected chain is used. -/
theorem lintegral_originalChain_actual_empty_secondFree (d : ℕ) (edgeClass : Class)
    (empty : secondFreeBonds data wf selection childSelection edgeClass = ∅)
    {Q : (SelectedBond (Segment edgeClass)
        (secondFreeBonds data wf selection childSelection edgeClass) → PhasePoint d) ×
      FreePhase data wf selection d edgeClass ×
      FixedPhase data wf selection d edgeClass → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ original,
      Q ((fun bond => False.elim (Finset.notMem_empty bond.val
          (by simpa only [empty] using bond.property))),
        actualBondSplit data wf selection d edgeClass original)
      ∂affectedOriginalVectorChainMeasure hp ha selection d edgeClass =
      ∫⁻ free, ∫⁻ middle, ∫⁻ fixed, Q (free, middle, fixed)
        ∂actualFixedCopyFiber data wf selection d edgeClass middle
        ∂actualFreeChainMeasure data wf selection d edgeClass
        ∂(volume : Measure (SelectedBond (Segment edgeClass)
          (secondFreeBonds data wf selection childSelection edgeClass) → PhasePoint d)) := by
  have key : ∀ (second : Finset (Segment edgeClass).OriginalBond) (secondEmpty : second = ∅)
      {Q : (SelectedBond (Segment edgeClass) second → PhasePoint d) ×
        FreePhase data wf selection d edgeClass ×
        FixedPhase data wf selection d edgeClass → ℝ≥0∞},
      Measurable Q →
      ∫⁻ original,
        Q ((fun bond => False.elim (Finset.notMem_empty bond.val
            (by simpa only [secondEmpty] using bond.property))),
          actualBondSplit data wf selection d edgeClass original)
        ∂affectedOriginalVectorChainMeasure hp ha selection d edgeClass =
        ∫⁻ free, ∫⁻ middle, ∫⁻ fixed, Q (free, middle, fixed)
          ∂actualFixedCopyFiber data wf selection d edgeClass middle
          ∂actualFreeChainMeasure data wf selection d edgeClass
          ∂(volume : Measure (SelectedBond (Segment edgeClass) second → PhasePoint d)) := by
    rintro second rfl Q hQ
    exact lintegral_originalChain_empty_secondFree data wf selection d edgeClass hQ
  exact key _ empty hQ

end

end Boltzmann.Molecule.ActualNestedParentClassSplit
