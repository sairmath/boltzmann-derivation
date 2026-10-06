module

public import Boltzmann.Molecule.Definition814ActualCutStarVectorSplit
public import Boltzmann.Molecule.Definition814SelectedBondConditionalMeasure
public import Boltzmann.Molecule.Definition814OriginalVectorMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Actual affected-class free-chain / fixed-copy disintegration

The free bond subset is the actual component allocation from ActualCutStarVectorSplit, not an
extra input. Its stable original order defines the independent free chain
through SelectedBondConditionalMeasure. The complementary vector variables carry SelectedBondConditionalMeasure's literal
translated residual Diracs, reindexed onto the actual fixed-output bond
carrier and conditioned at the actual free anchor. Both are constructed
before comparing the resulting joint law with the original chain.

Every nonemptiness fact comes from the actual free anchor. Empty fixed
complements and singleton free subsets are retained. Unit mass is proved
ONLY for the translated vector-copy kernel; the free-chain root has its
original phase volume. No collision/contact kernel is normalized here.
Original fixed-end inputs are outside this bond-only carrier and untouched.
This is not the contact/radial product or complete Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualClassConditionalMeasure

open Classical MeasureTheory ProbabilityTheory
open RawIncidence.OvSegment AffectedSegmentPorts OriginalVectorMeasure
open ActualCutStarVectorSplit SelectedBondConditionalMeasure
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) (d : ℕ)

local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Class" => AffectedOriginalClass hp selection
local notation "Chosen" edgeClass => freeBondFinset data wellFormed selection edgeClass

abbrev FreePhase (edgeClass : Class) :=
  BondOnSide data wellFormed selection true edgeClass → PhasePoint d

abbrev FixedPhase (edgeClass : Class) :=
  BondOnSide data wellFormed selection false edgeClass → PhasePoint d

/-- Exact stable-subset phases become actual free component bond phases. -/
def freePhaseEquiv (edgeClass : Class) :
    (SelectedBond (canonicalOriginalSegment hp edgeClass.val) (Chosen edgeClass) → PhasePoint d) ≃ᵐ
      FreePhase data wellFormed selection d edgeClass :=
  MeasurableEquiv.piCongrLeft
    (fun _ : BondOnSide data wellFormed selection true edgeClass => PhasePoint d)
    (freeBondFinsetSubtypeEquiv data wellFormed selection edgeClass)

/-- The exact complement becomes actual fixed component bond phases. -/
def fixedPhaseEquiv (edgeClass : Class) :
    (ComplementBond (canonicalOriginalSegment hp edgeClass.val) (Chosen edgeClass) → PhasePoint d) ≃ᵐ
      FixedPhase data wellFormed selection d edgeClass :=
  MeasurableEquiv.piCongrLeft
    (fun _ : BondOnSide data wellFormed selection false edgeClass => PhasePoint d)
    (complementFreeBondSubtypeEquiv data wellFormed selection edgeClass)

private theorem reindex_constant {I J : Type*} (equiv : I ≃ J) (point : PhasePoint d) :
    MeasurableEquiv.piCongrLeft (fun _ : J => PhasePoint d) equiv
        (fun _ : I => point) = (fun _ : J => point) := by
  funext edge
  obtain ⟨original, rfl⟩ := equiv.surjective edge
  rw [MeasurableEquiv.piCongrLeft_apply_apply]

/-- Literal original selected anchor, supplied by the already proved free
allocation rather than by an additional nonempty-set hypothesis. -/
def selectedAnchor (edgeClass : Class) : SelectedBond (canonicalOriginalSegment hp edgeClass.val) (Chosen edgeClass) :=
  (freeBondFinsetSubtypeEquiv data wellFormed selection edgeClass).symm
    (freeAnchorBond data wellFormed selection edgeClass)

theorem freePhaseEquiv_symm_anchor (edgeClass : Class)
    (free : FreePhase data wellFormed selection d edgeClass) :
    (freePhaseEquiv data wellFormed selection d edgeClass).symm free
        (selectedAnchor data wellFormed selection edgeClass) =
      free (freeAnchorBond data wellFormed selection edgeClass) := by
  have evaluation := MeasurableEquiv.piCongrLeft_apply_apply
    (freeBondFinsetSubtypeEquiv data wellFormed selection edgeClass)
    (β := fun _ => PhasePoint d)
    ((freePhaseEquiv data wellFormed selection d edgeClass).symm free)
    (selectedAnchor data wellFormed selection edgeClass)
  change (freePhaseEquiv data wellFormed selection d edgeClass
      ((freePhaseEquiv data wellFormed selection d edgeClass).symm free))
      ((freeBondFinsetSubtypeEquiv data wellFormed selection edgeClass)
        ((freeBondFinsetSubtypeEquiv data wellFormed selection edgeClass).symm
          (freeAnchorBond data wellFormed selection edgeClass))) = _ at evaluation
  rw [MeasurableEquiv.apply_symm_apply, Equiv.apply_symm_apply] at evaluation
  exact evaluation.symm

/-- Independent genuine residual chain in stable actual free-bond order. -/
def actualFreeChainMeasure (edgeClass : Class) :
    Measure (FreePhase data wellFormed selection d edgeClass) :=
  (selectedChainMeasure (canonicalOriginalSegment hp edgeClass.val) (Chosen edgeClass) d
    (freeBondFinset_nonempty data wellFormed selection edgeClass)).map
      (freePhaseEquiv data wellFormed selection d edgeClass)

theorem actualFreeChainMeasure_eq_diagonal (edgeClass : Class) :
    actualFreeChainMeasure data wellFormed selection d edgeClass =
      (volume : Measure (PhasePoint d)).map
        (fun root => fun _ : BondOnSide data wellFormed selection true edgeClass => root) := by
  have rootMeasurable : Measurable (fun root : PhasePoint d =>
      fun _ : SelectedBond (canonicalOriginalSegment hp edgeClass.val) (Chosen edgeClass) => root) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  rw [actualFreeChainMeasure, selectedChainMeasure_eq_diagonal,
    Measure.map_map (freePhaseEquiv data wellFormed selection d edgeClass).measurable
      rootMeasurable]
  congr 1

/-- The anchor reads back the root, so the constant free tuple is an
embedding even when the actual selected subset consists of one bond. -/
theorem measurableEmbedding_actualFreeConstant (edgeClass : Class) :
    MeasurableEmbedding (fun root : PhasePoint d =>
      fun _ : BondOnSide data wellFormed selection true edgeClass => root) := by
  apply (continuous_pi fun _ => continuous_id).measurableEmbedding
  intro first second same
  exact congrFun same (freeAnchorBond data wellFormed selection edgeClass)

theorem sigmaFinite_actualFreeChainMeasure (edgeClass : Class) :
    SigmaFinite (actualFreeChainMeasure data wellFormed selection d edgeClass) := by
  rw [actualFreeChainMeasure_eq_diagonal]
  exact (measurableEmbedding_actualFreeConstant data wellFormed selection d edgeClass).sigmaFinite_map

/-- Genuine complement residual integrations followed by exact reindexing,
not a fiber DEFINED as its later deterministic normalization. -/
def actualFixedCopyFiber (edgeClass : Class)
    (free : FreePhase data wellFormed selection d edgeClass) :
    Measure (FixedPhase data wellFormed selection d edgeClass) :=
  (complementCopyFiber (canonicalOriginalSegment hp edgeClass.val) (Chosen edgeClass) d
    (selectedAnchor data wellFormed selection edgeClass)
    ((freePhaseEquiv data wellFormed selection d edgeClass).symm free)).map
      (fixedPhaseEquiv data wellFormed selection d edgeClass)

theorem actualFixedCopyFiber_eq_dirac (edgeClass : Class)
    (free : FreePhase data wellFormed selection d edgeClass) :
    actualFixedCopyFiber data wellFormed selection d edgeClass free =
      Measure.dirac (fun _ : BondOnSide data wellFormed selection false edgeClass =>
        free (freeAnchorBond data wellFormed selection edgeClass)) := by
  rw [actualFixedCopyFiber, complementCopyFiber_eq_dirac,
    Measure.map_dirac' (fixedPhaseEquiv data wellFormed selection d edgeClass).measurable,
    freePhaseEquiv_symm_anchor]
  congr 1

theorem measurable_actualFixedCopyFiber (edgeClass : Class) :
    Measurable (actualFixedCopyFiber data wellFormed selection d edgeClass) := by
  have same : actualFixedCopyFiber data wellFormed selection d edgeClass =
      fun free => Measure.dirac
        (fun _ : BondOnSide data wellFormed selection false edgeClass =>
          free (freeAnchorBond data wellFormed selection edgeClass)) :=
    funext (actualFixedCopyFiber_eq_dirac data wellFormed selection d edgeClass)
  rw [same]
  exact Measure.measurable_dirac.comp
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

def actualFixedCopyKernel (edgeClass : Class) :
    Kernel (FreePhase data wellFormed selection d edgeClass)
      (FixedPhase data wellFormed selection d edgeClass) where
  toFun := actualFixedCopyFiber data wellFormed selection d edgeClass
  measurable' := measurable_actualFixedCopyFiber data wellFormed selection d edgeClass

/-- ONLY the actual translated vector-copy kernel has mass one. -/
theorem isMarkovKernel_actualFixedCopyKernel (edgeClass : Class) :
    IsMarkovKernel (actualFixedCopyKernel data wellFormed selection d edgeClass) := by
  constructor
  intro free
  change IsProbabilityMeasure (actualFixedCopyFiber data wellFormed selection d edgeClass free)
  rw [actualFixedCopyFiber_eq_dirac]
  infer_instance

theorem isSFiniteKernel_actualFixedCopyKernel (edgeClass : Class) :
    IsSFiniteKernel (actualFixedCopyKernel data wellFormed selection d edgeClass) := by
  letI := isMarkovKernel_actualFixedCopyKernel data wellFormed selection d edgeClass
  infer_instance

/-- The literal original bond tuple splits into its two actual output
subtypes. No phase coordinates are added or lost. -/
def actualBondSplit (edgeClass : Class) :
    (OriginalBond (canonicalOriginalSegment hp edgeClass.val) → PhasePoint d) ≃ᵐ
      (FreePhase data wellFormed selection d edgeClass ×
        FixedPhase data wellFormed selection d edgeClass) :=
  (bondSplit (canonicalOriginalSegment hp edgeClass.val) (Chosen edgeClass) d).trans
    (MeasurableEquiv.prodCongr (freePhaseEquiv data wellFormed selection d edgeClass)
      (fixedPhaseEquiv data wellFormed selection d edgeClass))

theorem actualBondSplit_apply (edgeClass : Class)
    (phases : OriginalBond (canonicalOriginalSegment hp edgeClass.val) → PhasePoint d) :
    actualBondSplit data wellFormed selection d edgeClass phases =
      ((fun bond : BondOnSide data wellFormed selection true edgeClass => phases bond.val),
        fun bond : BondOnSide data wellFormed selection false edgeClass => phases bond.val) := by
  apply Prod.ext
  · funext bond
    obtain ⟨original, rfl⟩ := (freeBondFinsetSubtypeEquiv data wellFormed selection edgeClass).surjective bond
    change MeasurableEquiv.piCongrLeft
      (fun _ : BondOnSide data wellFormed selection true edgeClass => PhasePoint d)
      (freeBondFinsetSubtypeEquiv data wellFormed selection edgeClass)
      (fun original => phases original.val)
      ((freeBondFinsetSubtypeEquiv data wellFormed selection edgeClass) original) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  · funext bond
    obtain ⟨original, rfl⟩ := (complementFreeBondSubtypeEquiv data wellFormed selection edgeClass).surjective bond
    change MeasurableEquiv.piCongrLeft
      (fun _ : BondOnSide data wellFormed selection false edgeClass => PhasePoint d)
      (complementFreeBondSubtypeEquiv data wellFormed selection edgeClass)
      (fun original => phases original.val)
      ((complementFreeBondSubtypeEquiv data wellFormed selection edgeClass) original) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl

/-- Evaluate both independently constructed vector measures with their
actual root-volume normalization, retaining the whole joint assignment. -/
theorem actualFreeChain_compProd_eq_diagonal (edgeClass : Class) :
    (actualFreeChainMeasure data wellFormed selection d edgeClass) ⊗ₘ
        (actualFixedCopyKernel data wellFormed selection d edgeClass) =
      (volume : Measure (PhasePoint d)).map (fun root =>
        ((fun _ : BondOnSide data wellFormed selection true edgeClass => root),
          fun _ : BondOnSide data wellFormed selection false edgeClass => root)) := by
  letI := sigmaFinite_actualFreeChainMeasure data wellFormed selection d edgeClass
  letI := isSFiniteKernel_actualFixedCopyKernel data wellFormed selection d edgeClass
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [Measure.lintegral_compProd hQ]
  change (∫⁻ free, ∫⁻ fixed, Q (free, fixed)
    ∂actualFixedCopyFiber data wellFormed selection d edgeClass free
    ∂actualFreeChainMeasure data wellFormed selection d edgeClass) = _
  simp_rw [actualFixedCopyFiber_eq_dirac, lintegral_dirac]
  rw [actualFreeChainMeasure_eq_diagonal]
  have rootMeasurable : Measurable (fun root : PhasePoint d =>
      fun _ : BondOnSide data wellFormed selection true edgeClass => root) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  have jointMeasurable : Measurable
      (fun free : FreePhase data wellFormed selection d edgeClass =>
        (free, fun _ : BondOnSide data wellFormed selection false edgeClass =>
          free (freeAnchorBond data wellFormed selection edgeClass))) :=
    measurable_id.prodMk (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  have diagonalMeasurable : Measurable (fun root : PhasePoint d =>
      ((fun _ : BondOnSide data wellFormed selection true edgeClass => root),
        fun _ : BondOnSide data wellFormed selection false edgeClass => root)) :=
    rootMeasurable.prodMk (measurable_pi_iff.mpr fun _ => measurable_id)
  exact (lintegral_map (μ := (volume : Measure (PhasePoint d)))
    (hQ.comp jointMeasurable) rootMeasurable).trans
      (lintegral_map hQ diagonalMeasurable).symm

/-- Actual original chain to ACTUAL free/fixed bond carriers, with no
chosen-root or nonempty-premise package left for a consumer to fill. -/
theorem originalChain_map_actualBondSplit_eq_compProd (edgeClass : Class) :
    (affectedOriginalVectorChainMeasure hp ha selection d edgeClass).map
        (actualBondSplit data wellFormed selection d edgeClass) =
      (actualFreeChainMeasure data wellFormed selection d edgeClass) ⊗ₘ
        (actualFixedCopyKernel data wellFormed selection d edgeClass) := by
  have rootMeasurable : Measurable (fun root : PhasePoint d =>
      fun _ : OriginalBond (canonicalOriginalSegment hp edgeClass.val) => root) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  rw [actualFreeChain_compProd_eq_diagonal, affectedOriginalVectorChainMeasure_eq_diagonal,
    Measure.map_map (actualBondSplit data wellFormed selection d edgeClass).measurable
      rootMeasurable]
  congr 1

/-- SAME arbitrary joint test, free outer and genuine fixed-copy inner;
no tensor-product test or contact normalization is imposed. -/
theorem lintegral_originalChain_actualSplit (edgeClass : Class)
    {Q : FreePhase data wellFormed selection d edgeClass ×
      FixedPhase data wellFormed selection d edgeClass → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ original, Q (actualBondSplit data wellFormed selection d edgeClass original)
        ∂affectedOriginalVectorChainMeasure hp ha selection d edgeClass =
      ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂actualFixedCopyKernel data wellFormed selection d edgeClass free
        ∂actualFreeChainMeasure data wellFormed selection d edgeClass := by
  letI := sigmaFinite_actualFreeChainMeasure data wellFormed selection d edgeClass
  letI := isSFiniteKernel_actualFixedCopyKernel data wellFormed selection d edgeClass
  rw [← lintegral_map hQ (actualBondSplit data wellFormed selection d edgeClass).measurable,
    originalChain_map_actualBondSplit_eq_compProd, Measure.lintegral_compProd hQ]

end
end Boltzmann.Molecule.ActualClassConditionalMeasure
