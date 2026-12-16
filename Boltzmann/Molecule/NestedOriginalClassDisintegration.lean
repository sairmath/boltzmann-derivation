module

public import Boltzmann.Molecule.Definition814ActualCutClassProduct

/-!
# Three-way disintegration of one actual original O-class

The first free/fixed allocation is the existing actual cut allocation.
A further literal subset of its free ORIGINAL bonds gives second-free,
second-fixed and first-fixed coordinates. An exact measurable coordinate
equivalence retains every original bond. The second-free coordinates
carry their independently constructed stable-order residual chain; the
middle coordinates carry genuine translated residual Diracs; the final
fiber is the existing actual first-fixed copy fiber at the reconstructed
parent-free tuple. Evaluation proves that precisely ONE native root is
integrated, not one root per cut.

The nonempty second-free case names its exact anchor. The empty case is
separate: native volume on the empty outer carrier has mass one and the
root remains in the middle parent-free chain. Either fixed complement
can be empty, and dimension zero is retained. No arbitrary probability
normalization of the root, constant-one profile mass, or support-based
measure identity is used.

This is per actual parent-affected class. Identifying a second actual
cut with these literal bond subsets, newly affected original classes,
untouched native coordinates and the full class-family product remains
separate from this finite chain law. No profile limit is exchanged.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NestedOriginalClassDisintegration

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts OriginalVectorMeasure
open RawIncidence.OvSegment.SelectedBondConditionalMeasure
open ActualCutStarVectorSplit ActualClassConditionalMeasure
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) (d : ℕ)

local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Class" => AffectedOriginalClass hp selection
local notation "Segment" edgeClass => canonicalOriginalSegment hp (Subtype.val edgeClass)
local notation "ParentBond" edgeClass => BondOnSide data wellFormed selection true edgeClass

private def secondBondEquiv (edgeClass : Class)
    (secondFree : Finset (OriginalBond (Segment edgeClass)))
    (inside : secondFree ⊆ freeBondFinset data wellFormed selection edgeClass) :
    {bond : ParentBond edgeClass // bond.val ∈ secondFree} ≃
      SelectedBond (Segment edgeClass) secondFree where
  toFun bond := ⟨bond.val.val, bond.property⟩
  invFun bond :=
    ⟨freeBondFinsetSubtypeEquiv data wellFormed selection edgeClass
      ⟨bond.val, inside bond.property⟩, bond.property⟩
  left_inv := by
    intro bond
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv := by
    intro bond
    rfl

/-- Exact second split inside the ACTUAL parent-free bond carrier.
The selected coordinates still use their original bond identities. -/
def parentFreeSplit (edgeClass : Class)
    (secondFree : Finset (OriginalBond (Segment edgeClass)))
    (inside : secondFree ⊆ freeBondFinset data wellFormed selection edgeClass) :
    FreePhase data wellFormed selection d edgeClass ≃ᵐ
      ((SelectedBond (Segment edgeClass) secondFree → PhasePoint d) ×
        ({bond : ParentBond edgeClass // bond.val ∉ secondFree} → PhasePoint d)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : ParentBond edgeClass => PhasePoint d) (fun bond => bond.val ∈ secondFree)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft
        (fun _ : SelectedBond (Segment edgeClass) secondFree => PhasePoint d)
        (secondBondEquiv data wellFormed selection edgeClass secondFree inside))
      (MeasurableEquiv.refl _))

theorem parentFreeSplit_apply (edgeClass : Class)
    (secondFree : Finset (OriginalBond (Segment edgeClass)))
    (inside : secondFree ⊆ freeBondFinset data wellFormed selection edgeClass)
    (free : FreePhase data wellFormed selection d edgeClass) :
    parentFreeSplit data wellFormed selection d edgeClass secondFree inside free =
      ((fun bond : SelectedBond (Segment edgeClass) secondFree =>
        free (freeBondFinsetSubtypeEquiv data wellFormed selection edgeClass
          ⟨bond.val, inside bond.property⟩)), fun bond => free bond.val) := rfl

/-- The original class splits into second-free, second-fixed, first-fixed,
with no additional phase variable or discarded original bond. -/
def nestedClassSplit (edgeClass : Class)
    (secondFree : Finset (OriginalBond (Segment edgeClass)))
    (inside : secondFree ⊆ freeBondFinset data wellFormed selection edgeClass) :
    (OriginalBond (Segment edgeClass) → PhasePoint d) ≃ᵐ
      ((SelectedBond (Segment edgeClass) secondFree → PhasePoint d) ×
        ({bond : ParentBond edgeClass // bond.val ∉ secondFree} → PhasePoint d) ×
        FixedPhase data wellFormed selection d edgeClass) :=
  (actualBondSplit data wellFormed selection d edgeClass).trans
    ((MeasurableEquiv.prodCongr
      (parentFreeSplit data wellFormed selection d edgeClass secondFree inside)
      (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodAssoc)

theorem nestedClassSplit_apply (edgeClass : Class)
    (secondFree : Finset (OriginalBond (Segment edgeClass)))
    (inside : secondFree ⊆ freeBondFinset data wellFormed selection edgeClass)
    (phases : OriginalBond (Segment edgeClass) → PhasePoint d) :
    nestedClassSplit data wellFormed selection d edgeClass secondFree inside phases =
      ((fun bond => phases bond.val),
        (fun bond => phases bond.val.val), fun bond => phases bond.val) := by
  change ((parentFreeSplit data wellFormed selection d edgeClass secondFree inside
      (actualBondSplit data wellFormed selection d edgeClass phases).1).1,
    (parentFreeSplit data wellFormed selection d edgeClass secondFree inside
      (actualBondSplit data wellFormed selection d edgeClass phases).1).2,
    (actualBondSplit data wellFormed selection d edgeClass phases).2) = _
  rw [actualBondSplit_apply]
  rfl

/-- The middle fiber is a finite product of the actual translated
residual Diracs, defined before its normalization is proved. -/
def secondFixedCopyFiber (edgeClass : Class)
    (secondFree : Finset (OriginalBond (Segment edgeClass)))
    (anchor : SelectedBond (Segment edgeClass) secondFree)
    (free : SelectedBond (Segment edgeClass) secondFree → PhasePoint d) :
    Measure ({bond : ParentBond edgeClass // bond.val ∉ secondFree} → PhasePoint d) :=
  Measure.pi (fun _ => definition814SerialResidualDirac (free anchor))

private theorem finitePiDirac {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)] (point : ∀ i, X i) :
    Measure.pi (fun i => Measure.dirac (point i)) = Measure.dirac point := by
  apply Measure.pi_eq
  intro sets _
  by_cases allMember : ∀ i, point i ∈ sets i
  · have member : point ∈ Set.pi Set.univ sets := fun i _ => allMember i
    rw [Measure.dirac_apply_of_mem member]
    symm
    apply Finset.prod_eq_one
    intro i _
    exact Measure.dirac_apply_of_mem (allMember i)
  · have notMember : point ∉ Set.pi Set.univ sets := by
      intro member
      exact allMember (fun i => member i (Set.mem_univ i))
    obtain ⟨i, absent⟩ := not_forall.mp allMember
    rw [Measure.dirac_apply, Set.indicator_of_notMem notMember]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Measure.dirac_apply, Set.indicator_of_notMem absent]

theorem secondFixedCopyFiber_eq_dirac (edgeClass : Class)
    (secondFree : Finset (OriginalBond (Segment edgeClass)))
    (anchor : SelectedBond (Segment edgeClass) secondFree)
    (free : SelectedBond (Segment edgeClass) secondFree → PhasePoint d) :
    secondFixedCopyFiber data wellFormed selection d edgeClass secondFree anchor free =
      Measure.dirac (fun _ => free anchor) := by
  unfold secondFixedCopyFiber
  simp_rw [definition814SerialResidualDirac_eq_dirac]
  exact finitePiDirac _

/-- Exact three-way ordered disintegration of the existing original
class chain. The selected chain carries its ONE volume root; both copy
fibers have their independently proved unit normalization. -/
theorem lintegral_originalChain_nestedSplit (edgeClass : Class)
    (secondFree : Finset (OriginalBond (Segment edgeClass)))
    (inside : secondFree ⊆ freeBondFinset data wellFormed selection edgeClass)
    (anchor : SelectedBond (Segment edgeClass) secondFree)
    {Q : (SelectedBond (Segment edgeClass) secondFree → PhasePoint d) ×
      ({bond : ParentBond edgeClass // bond.val ∉ secondFree} → PhasePoint d) ×
      FixedPhase data wellFormed selection d edgeClass → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ original, Q (nestedClassSplit data wellFormed selection d edgeClass
        secondFree inside original)
      ∂affectedOriginalVectorChainMeasure hp ha selection d edgeClass =
      ∫⁻ free, ∫⁻ middle, ∫⁻ fixed, Q (free, middle, fixed)
        ∂actualFixedCopyFiber data wellFormed selection d edgeClass
          ((parentFreeSplit data wellFormed selection d edgeClass secondFree inside).symm
            (free, middle))
        ∂secondFixedCopyFiber data wellFormed selection d edgeClass secondFree anchor free
        ∂selectedChainMeasure (Segment edgeClass) secondFree d
          ⟨anchor.val, anchor.property⟩ := by
  let split := parentFreeSplit data wellFormed selection d edgeClass secondFree inside
  have constant (root : PhasePoint d) :
      split.symm ((fun _ => root), fun _ => root) = (fun _ => root) := by
    apply split.injective
    rw [MeasurableEquiv.apply_symm_apply]
    rfl
  have middleMeasurable : Measurable
      (fun free : SelectedBond (Segment edgeClass) secondFree → PhasePoint d =>
        fun _ : {bond : ParentBond edgeClass // bond.val ∉ secondFree} => free anchor) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply anchor
  have parentMeasurable : Measurable
      (fun free : SelectedBond (Segment edgeClass) secondFree → PhasePoint d =>
        split.symm (free, fun _ => free anchor)) :=
    split.symm.measurable.comp (measurable_id.prodMk middleMeasurable)
  have fixedMeasurable : Measurable
      (fun free : SelectedBond (Segment edgeClass) secondFree → PhasePoint d =>
        fun _ : BondOnSide data wellFormed selection false edgeClass =>
          split.symm (free, fun _ => free anchor)
            (freeAnchorBond data wellFormed selection edgeClass)) :=
    measurable_pi_iff.mpr fun _ =>
      (measurable_pi_apply (freeAnchorBond data wellFormed selection edgeClass)).comp
        parentMeasurable
  have jointMeasurable := hQ.comp
    (measurable_id.prodMk (middleMeasurable.prodMk fixedMeasurable))
  simp_rw [actualFixedCopyFiber_eq_dirac, secondFixedCopyFiber_eq_dirac, lintegral_dirac]
  rw [affectedOriginalVectorChainMeasure_eq_diagonal, selectedChainMeasure_eq_diagonal]
  have leftTest : Measurable (fun original : OriginalBond (Segment edgeClass) → PhasePoint d =>
      Q (nestedClassSplit data wellFormed selection d edgeClass secondFree inside original)) :=
    hQ.comp (nestedClassSplit data wellFormed selection d edgeClass secondFree inside).measurable
  have rightTest : Measurable (fun free : SelectedBond (Segment edgeClass) secondFree → PhasePoint d =>
      Q (free, (fun _ => free anchor), fun _ =>
        split.symm (free, fun _ => free anchor)
          (freeAnchorBond data wellFormed selection edgeClass))) := jointMeasurable
  have originalRoot : Measurable (fun root : PhasePoint d =>
      fun _ : OriginalBond (Segment edgeClass) => root) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  have selectedRoot : Measurable (fun root : PhasePoint d =>
      fun _ : SelectedBond (Segment edgeClass) secondFree => root) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  rw [lintegral_map leftTest originalRoot, lintegral_map rightTest selectedRoot]
  apply lintegral_congr
  intro root
  rw [nestedClassSplit_apply]
  change Q ((fun _ => root), (fun _ => root), fun _ => root) =
    Q ((fun _ => root), (fun _ => root), fun _ =>
      split.symm ((fun _ => root), fun _ => root)
        (freeAnchorBond data wellFormed selection edgeClass))
  rw [constant]

/-- If the second-free carrier is empty, its native empty-coordinate
volume is unit mass, while the ONE root remains in the middle parent-free
chain. This is not a selected-chain measure on an empty set. -/
theorem lintegral_originalChain_empty_secondFree (edgeClass : Class)
    {Q : (SelectedBond (Segment edgeClass) ∅ → PhasePoint d) ×
      FreePhase data wellFormed selection d edgeClass ×
      FixedPhase data wellFormed selection d edgeClass → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ original,
      Q ((fun bond => False.elim (Finset.notMem_empty bond.val bond.property)),
        actualBondSplit data wellFormed selection d edgeClass original)
      ∂affectedOriginalVectorChainMeasure hp ha selection d edgeClass =
      ∫⁻ empty, ∫⁻ middle, ∫⁻ fixed, Q (empty, middle, fixed)
        ∂actualFixedCopyFiber data wellFormed selection d edgeClass middle
        ∂actualFreeChainMeasure data wellFormed selection d edgeClass
        ∂(volume : Measure (SelectedBond (Segment edgeClass) ∅ → PhasePoint d)) := by
  letI : IsEmpty (SelectedBond (Segment edgeClass) ∅) :=
    ⟨fun bond => Finset.notMem_empty bond.val bond.property⟩
  let empty : SelectedBond (Segment edgeClass) ∅ → PhasePoint d :=
    fun bond => False.elim (Finset.notMem_empty bond.val bond.property)
  rw [Measure.volume_pi_eq_dirac empty, lintegral_dirac]
  exact lintegral_originalChain_actualSplit data wellFormed selection d edgeClass
    (hQ.comp (measurable_const.prodMk measurable_id))

end

end Boltzmann.Molecule.NestedOriginalClassDisintegration
