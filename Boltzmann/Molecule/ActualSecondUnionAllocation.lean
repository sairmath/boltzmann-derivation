module

public import Boltzmann.Molecule.ActualUnionFirstSourceSplit
public import Boltzmann.Molecule.ActualNestedParentClassSplit
public import Boltzmann.Molecule.ActualNewChildSource

/-!
# Actual second-free allocation on the original union class carrier


The first-free source is C1891's enhanced ORIGINAL union source. Its bond
subtype is read through the actual first output before testing the child's
actual free side. The resulting original-bond Finset is therefore a subset
of the first-free bonds by construction, not a caller-supplied subset.

For a first-affected class this is exactly C1890's secondFreeBonds. For a
newly affected class C1889's actual canonical child bond equivalence and
actual child free anchor prove nonemptiness. No canonical alignment, pivot,
free-free nonemptiness or source normalization is an added hypothesis.

Original labels and empty fixed complements are retained. These allocation
and per-class normalization facts do not yet assemble the whole nested
source, the untouched empty-edge volume, or its contact/radial factors.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSecondUnionAllocation

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts OriginalVectorChart
open RawIncidence.OvSegment.GeneralCutStarData
open RawIncidence.OvSegment.SelectedBondConditionalMeasure
open ActualCutStarVectorSplit ActualNestedUnionClassAllocation OriginalUnionClassMeasure
open ActualUnionFirstSourceSplit ActualNewChildClass
open MoleculeData.GeneralCutComponents
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (first : Finset data.incidence.Atom)
  (child : Finset (MoleculeData.incidence
    (generalCutOutputData data wf first true)).Atom)

local notation "hp" => wf.linePathWellFormed
local notation "second" => originalChildSelection data wf first child
local notation "Class" => UnionClass hp first second
local notation "Seg" => canonicalOriginalSegment hp
local notation "FreeData" => generalCutOutputData data wf first true
local notation "FreeWF" => generalCutOutputData_wellFormed data wf first true

/-- Read C1891's actual first-free original bond through the existing
first output chart, not a separately chosen child star variable. -/
def firstFreeOutput (edgeClass : Class)
    (bond : FirstFreeBond data wf first child edgeClass) :
    Definition73StarEdge (MoleculeData.incidence FreeData) :=
  (outputStarOriginalSubtypeEquiv data wf first true).symm
    ⟨OriginalUnionStarSource.starBlockEquiv hp first second
      (Sum.inr ⟨edgeClass, Subtype.val bond⟩),
      (mem_firstFreeBonds data wf first child edgeClass (Subtype.val bond)).mp bond.property⟩

/-- Exact original union label before any measure or diagonal restriction. -/
theorem firstFreeOutput_original (edgeClass : Class)
    (bond : FirstFreeBond data wf first child edgeClass) :
    outputOriginalStar data wf first true
      (firstFreeOutput data wf first child edgeClass bond) =
      OriginalUnionStarSource.starBlockEquiv hp first second
        (Sum.inr ⟨edgeClass, Subtype.val bond⟩) := by
  exact congrArg Subtype.val
    ((outputStarOriginalSubtypeEquiv data wf first true).apply_symm_apply _)

/-- Filter the actual first-free subtype by the actual second free side,
then retain its original bond labels. -/
def secondFreeBonds (edgeClass : Class) : Finset (OriginalBond (Seg (Subtype.val edgeClass))) :=
  (Finset.univ.filter fun bond : FirstFreeBond data wf first child edgeClass =>
    OriginalStarSide FreeData FreeWF child
      (firstFreeOutput data wf first child edgeClass bond) = true).image Subtype.val

theorem secondFreeBonds_subset (edgeClass : Class) :
    secondFreeBonds data wf first child edgeClass ⊆
      firstFreeBonds data wf first child edgeClass := by
  intro original member
  obtain ⟨bond, _chosen, rfl⟩ := Finset.mem_image.mp member
  exact bond.property

/-- Membership is the true child allocation of the SAME first-free star. -/
theorem mem_secondFreeBonds (edgeClass : Class)
    (bond : FirstFreeBond data wf first child edgeClass) :
    Subtype.val bond ∈ secondFreeBonds data wf first child edgeClass ↔
      OriginalStarSide FreeData FreeWF child
        (firstFreeOutput data wf first child edgeClass bond) = true := by
  constructor
  · intro member
    obtain ⟨other, chosen, same⟩ := Finset.mem_image.mp member
    have equal : other = bond := Subtype.ext same
    subst other
    exact (Finset.mem_filter.mp chosen).2
  · intro side
    exact Finset.mem_image.mpr ⟨bond,
      Finset.mem_filter.mpr ⟨Finset.mem_univ bond, side⟩, rfl⟩

/-- First-affected classes have precisely their existing actual free set. -/
theorem firstFreeBonds_parent (edgeClass : AffectedOriginalClass hp first) :
    firstFreeBonds data wf first child (firstClass hp first second edgeClass) =
      freeBondFinset data wf first edgeClass := by
  apply Finset.ext
  intro bond
  have labels : OriginalUnionStarSource.starBlockEquiv hp first second
      (Sum.inr ⟨firstClass hp first second edgeClass, bond⟩) =
      originalStarBlockEquiv hp first (Sum.inr ⟨edgeClass, bond⟩) := by
    apply Subtype.ext
    rfl
  exact (mem_firstFreeBonds data wf first child (firstClass hp first second edgeClass) bond).trans
    ((Iff.of_eq (congrArg (fun edge => OriginalStarSide data wf first edge = true) labels)).trans
      (mem_freeBondFinset_iff data wf first edgeClass bond).symm)

private theorem firstFreeOutput_parent (edgeClass : AffectedOriginalClass hp first)
    (bond : BondOnSide data wf first true edgeClass)
    (member : Subtype.val bond ∈ firstFreeBonds data wf first child
      (firstClass hp first second edgeClass)) :
    firstFreeOutput data wf first child (firstClass hp first second edgeClass)
        ⟨Subtype.val bond, member⟩ =
      ActualNestedParentClassSplit.parentFreeBondOutput data wf first edgeClass bond := by
  apply (outputStarOriginalSubtypeEquiv data wf first true).injective
  apply Subtype.ext
  change outputOriginalStar data wf first true _ = outputOriginalStar data wf first true _
  rw [firstFreeOutput_original, ActualNestedParentClassSplit.parentFreeBondOutput,
    outputOriginalStar_bond]
  apply Subtype.ext
  rfl

/-- Exact equality with C1890, including its potentially empty second-free
carrier. No extra first/second subset alignment is requested. -/
theorem secondFreeBonds_parent (edgeClass : AffectedOriginalClass hp first) :
    secondFreeBonds data wf first child (firstClass hp first second edgeClass) =
      ActualNestedParentClassSplit.secondFreeBonds data wf first child edgeClass := by
  apply Finset.ext
  intro original
  constructor
  · intro member
    obtain ⟨bond, chosen, readback⟩ := Finset.mem_image.mp member
    have oldMember : Subtype.val bond ∈ freeBondFinset data wf first edgeClass := by
      rw [← firstFreeBonds_parent data wf first child edgeClass]
      exact bond.property
    let oldBond : BondOnSide data wf first true edgeClass :=
      ⟨Subtype.val bond, (mem_freeBondFinset_iff data wf first edgeClass _).mp oldMember⟩
    have side := (Finset.mem_filter.mp chosen).2
    rw [firstFreeOutput_parent data wf first child edgeClass oldBond bond.property] at side
    have selected := (ActualNestedParentClassSplit.mem_secondFreeBonds_iff
      data wf first child edgeClass oldBond).mpr side
    exact readback ▸ selected
  · intro member
    obtain ⟨bond, chosen, readback⟩ := Finset.mem_image.mp member
    have firstMember : Subtype.val bond ∈ firstFreeBonds data wf first child
        (firstClass hp first second edgeClass) := by
      rw [firstFreeBonds_parent]
      exact (mem_freeBondFinset_iff data wf first edgeClass _).mpr bond.property
    apply Finset.mem_image.mpr
    refine ⟨⟨Subtype.val bond, firstMember⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, readback⟩
    rw [firstFreeOutput_parent]
    exact (Finset.mem_filter.mp chosen).2

/-- A newly affected bond is read by the same actual output map used in
the canonical child-class equivalence, not a same-size surrogate map. -/
theorem firstFreeOutput_newlyAffected
    (edgeClass : NewlyAffectedClass data wf first child)
    (bond : OriginalBond (Seg (Subtype.val (Subtype.val edgeClass))))
    (member : bond ∈ firstFreeBonds data wf first child (Subtype.val edgeClass)) :
    firstFreeOutput data wf first child (Subtype.val edgeClass) ⟨bond, member⟩ =
      newlyAffectedBondOutput data wf first child edgeClass bond := by
  apply (outputStarOriginalSubtypeEquiv data wf first true).injective
  apply Subtype.ext
  change outputOriginalStar data wf first true _ = outputOriginalStar data wf first true _
  rw [firstFreeOutput_original]
  apply Subtype.ext
  exact (newlyAffectedBondOutput_original data wf first child edgeClass bond).symm

/-- For a newly affected class, membership agrees with the actual child
free allocation on its original canonical-bond image. -/
theorem mem_secondFreeBonds_newlyAffected
    (edgeClass : NewlyAffectedClass data wf first child)
    (bond : OriginalBond (Seg (Subtype.val (Subtype.val edgeClass)))) :
    bond ∈ secondFreeBonds data wf first child (Subtype.val edgeClass) ↔
      OriginalStarSide FreeData FreeWF child
        (newlyAffectedBondOutput data wf first child edgeClass bond) = true := by
  have member : bond ∈ firstFreeBonds data wf first child (Subtype.val edgeClass) := by
    rw [newlyAffected_firstFreeBonds_eq_univ data wf first child edgeClass]
    exact Finset.mem_univ bond
  have same := mem_secondFreeBonds data wf first child (Subtype.val edgeClass) ⟨bond, member⟩
  rw [firstFreeOutput_newlyAffected] at same
  exact same

/-- The existing canonical child free anchor proves actual second-free
nonemptiness; no chosen witness, pivot or alignment is a caller premise. -/
theorem secondFreeBonds_newlyAffected_nonempty
    (edgeClass : NewlyAffectedClass data wf first child) :
    (secondFreeBonds data wf first child (Subtype.val edgeClass)).Nonempty := by
  refine ⟨originalChildFreeAnchor data wf first child edgeClass, ?_⟩
  exact (mem_secondFreeBonds_newlyAffected data wf first child edgeClass _).mpr
    (originalChildFreeAnchor_actual_free data wf first child edgeClass)

/-- The NEW class's second-free source is an independently constructed
ordered residual chain on exactly the proved actual original subset. -/
def newlyAffectedSecondFreeChain (d : ℕ)
    (edgeClass : NewlyAffectedClass data wf first child) :
    Measure (SelectedBond (Seg (Subtype.val (Subtype.val edgeClass)))
      (secondFreeBonds data wf first child (Subtype.val edgeClass)) → PhasePoint d) :=
  selectedChainMeasure (Seg (Subtype.val (Subtype.val edgeClass)))
    (secondFreeBonds data wf first child (Subtype.val edgeClass)) d
    (secondFreeBonds_newlyAffected_nonempty data wf first child edgeClass)

/-- Exact ONE native root normalization, not a probability assertion about
native phase volume and not a support-only comparison. Dimension zero stays. -/
theorem newlyAffectedSecondFreeChain_eq_root_map (d : ℕ)
    (edgeClass : NewlyAffectedClass data wf first child) :
    newlyAffectedSecondFreeChain data wf first child d edgeClass =
      (volume : Measure (PhasePoint d)).map (fun root =>
        fun _ : SelectedBond (Seg (Subtype.val (Subtype.val edgeClass)))
          (secondFreeBonds data wf first child (Subtype.val edgeClass)) => root) :=
  selectedChainMeasure_eq_diagonal _ _ _ _

end

end Boltzmann.Molecule.ActualSecondUnionAllocation
