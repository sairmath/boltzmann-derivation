module

public import Boltzmann.Molecule.Definition814ActualClassConditionalMeasure

/-!
# Simultaneous actual-class free-chain / fixed-copy product law

The free measure is the genuine finite product of the independently
constructed selected residual chains on the actual free bond carriers.
For EACH supplied free assignment, the fixed fiber is the genuine finite
product of the translated-copy integrations on the actual complementary
bond carriers. Both definitions precede their normalization theorems.

Their joint law equals the existing original affected-class chain product
under the literal restriction to the two actual output bond carriers.
The proof evaluates the already established normalizations, not merely
the diagonal supports. It retains the SAME arbitrary measurable joint
test and the actual free anchor in every class. Empty class families,
empty fixed complements and dimension zero require no extra premise.

Only the translated vector-copy product kernel has mass one; the free
chain product retains one native phase-volume root per actual class.
Untouched-edge volume, original fixed-end parameters and all contact,
radial, flux and time factors are outside this bond-only statement.
This is not a full source or Proposition 8.14 operator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCutClassProduct

open Classical MeasureTheory ProbabilityTheory
open RawIncidence.OvSegment AffectedSegmentPorts OriginalVectorChart OriginalVectorMeasure
open ActualCutStarVectorSplit ActualClassConditionalMeasure
open scoped ENNReal ProbabilityTheory

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) (d : ℕ)

local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Class" => AffectedOriginalClass hp selection

/-- The simultaneous ACTUAL free bond phase carrier, without new labels. -/
abbrev FreeClassPhases := ∀ edgeClass : Class,
  FreePhase data wellFormed selection d edgeClass

/-- The simultaneous ACTUAL complementary bond phase carrier. -/
abbrev FixedClassPhases := ∀ edgeClass : Class,
  FixedPhase data wellFormed selection d edgeClass

/-- Genuine finite product of the independently constructed free chains. -/
def freeClassChainProduct : Measure (FreeClassPhases data wellFormed selection d) :=
  Measure.pi (actualFreeChainMeasure data wellFormed selection d)

theorem sigmaFinite_freeClassChainProduct :
    SigmaFinite (freeClassChainProduct data wellFormed selection d) := by
  letI : ∀ edgeClass : Class,
      SigmaFinite (actualFreeChainMeasure data wellFormed selection d edgeClass) :=
    fun edgeClass => sigmaFinite_actualFreeChainMeasure data wellFormed selection d edgeClass
  unfold freeClassChainProduct
  infer_instance

/-- The true product has one independently integrated native phase root
per actual class. No probability normalization is applied to these roots. -/
theorem freeClassChainProduct_eq_root_map :
    freeClassChainProduct data wellFormed selection d =
      (volume : Measure (Class → PhasePoint d)).map
        (fun (roots : Class → PhasePoint d) (edgeClass : Class)
          (_bond : BondOnSide data wellFormed selection true edgeClass) => roots edgeClass) := by
  letI : ∀ edgeClass : Class,
      SigmaFinite ((volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d =>
          fun _ : BondOnSide data wellFormed selection true edgeClass => root)) :=
    fun edgeClass =>
      (measurableEmbedding_actualFreeConstant data wellFormed selection d edgeClass).sigmaFinite_map
  calc
    _ = Measure.pi (fun edgeClass : Class =>
        (volume : Measure (PhasePoint d)).map
          (fun root : PhasePoint d =>
            fun _ : BondOnSide data wellFormed selection true edgeClass => root)) := by
      unfold freeClassChainProduct
      congr 1
      funext edgeClass
      exact actualFreeChainMeasure_eq_diagonal data wellFormed selection d edgeClass
    _ = _ := (Measure.pi_map_pi
      (μ := fun _ : Class => (volume : Measure (PhasePoint d)))
      (f := fun (edgeClass : Class) (root : PhasePoint d)
        (_bond : BondOnSide data wellFormed selection true edgeClass) => root)
      (fun _ => (measurable_pi_iff.mpr (fun _ => measurable_id)).aemeasurable)).symm

/-- The actual free anchor supplies every copy in its SAME original class. -/
def fixedCopiesFromFree (free : FreeClassPhases data wellFormed selection d) :
    FixedClassPhases data wellFormed selection d :=
  fun edgeClass _ => free edgeClass (freeAnchorBond data wellFormed selection edgeClass)

theorem measurable_fixedCopiesFromFree :
    Measurable (fixedCopiesFromFree data wellFormed selection d) :=
  measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun _ =>
    (measurable_pi_apply (freeAnchorBond data wellFormed selection edgeClass)).comp
      (measurable_pi_apply edgeClass)

/-- Independently formed product of genuine translated residual fibers;
it is not defined to be its later deterministic value. -/
def fixedClassCopyFiber (free : FreeClassPhases data wellFormed selection d) :
    Measure (FixedClassPhases data wellFormed selection d) :=
  Measure.pi (fun edgeClass : Class =>
    actualFixedCopyFiber data wellFormed selection d edgeClass (free edgeClass))

/-- A finite product of genuine Dirac measures is the Dirac measure at
the joint point, also for an empty index type. -/
theorem finitePiDirac {I : Type*} [Fintype I] {X : I → Type*}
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

/-- Exact unit normalization of all independently formed copy factors,
including every empty complement and the empty class family. -/
theorem fixedClassCopyFiber_eq_dirac
    (free : FreeClassPhases data wellFormed selection d) :
    fixedClassCopyFiber data wellFormed selection d free =
      Measure.dirac (fixedCopiesFromFree data wellFormed selection d free) := by
  unfold fixedClassCopyFiber
  have factors : (fun edgeClass : Class =>
      actualFixedCopyFiber data wellFormed selection d edgeClass (free edgeClass)) =
      (fun edgeClass : Class => Measure.dirac
        (fixedCopiesFromFree data wellFormed selection d free edgeClass)) := by
    funext edgeClass
    exact actualFixedCopyFiber_eq_dirac data wellFormed selection d edgeClass (free edgeClass)
  rw [factors]
  exact finitePiDirac _

theorem measurable_fixedClassCopyFiber :
    Measurable (fixedClassCopyFiber data wellFormed selection d) := by
  have same : fixedClassCopyFiber data wellFormed selection d =
      fun free => Measure.dirac (fixedCopiesFromFree data wellFormed selection d free) :=
    funext (fixedClassCopyFiber_eq_dirac data wellFormed selection d)
  rw [same]
  exact Measure.measurable_dirac.comp (measurable_fixedCopiesFromFree data wellFormed selection d)

def fixedClassCopyKernel : Kernel (FreeClassPhases data wellFormed selection d)
    (FixedClassPhases data wellFormed selection d) where
  toFun := fixedClassCopyFiber data wellFormed selection d
  measurable' := measurable_fixedClassCopyFiber data wellFormed selection d

/-- ONLY the translated vector-copy product kernel is Markov. -/
theorem isMarkovKernel_fixedClassCopyKernel :
    IsMarkovKernel (fixedClassCopyKernel data wellFormed selection d) := by
  constructor
  intro free
  change IsProbabilityMeasure (fixedClassCopyFiber data wellFormed selection d free)
  rw [fixedClassCopyFiber_eq_dirac]
  infer_instance

theorem isSFiniteKernel_fixedClassCopyKernel :
    IsSFiniteKernel (fixedClassCopyKernel data wellFormed selection d) := by
  letI := isMarkovKernel_fixedClassCopyKernel data wellFormed selection d
  infer_instance

/-- Simultaneous literal restriction of each original class to its ACTUAL
free and fixed bond subtypes, preserving every original bond identity. -/
def actualClassSplit (original : OriginalAffectedBondPhases hp selection d) :
    FreeClassPhases data wellFormed selection d × FixedClassPhases data wellFormed selection d :=
  ((fun edgeClass bond => original edgeClass bond.val),
    fun edgeClass bond => original edgeClass bond.val)

/-- Each class restriction is exactly ActualClassConditionalMeasure's original-bond split. -/
theorem actualClassSplit_class (original : OriginalAffectedBondPhases hp selection d)
    (edgeClass : Class) :
    ((actualClassSplit data wellFormed selection d original).1 edgeClass,
      (actualClassSplit data wellFormed selection d original).2 edgeClass) =
      actualBondSplit data wellFormed selection d edgeClass (original edgeClass) :=
  (actualBondSplit_apply data wellFormed selection d edgeClass (original edgeClass)).symm

theorem measurable_actualClassSplit :
    Measurable (actualClassSplit data wellFormed selection d) :=
  (measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun bond =>
    (measurable_pi_apply bond.val).comp (measurable_pi_apply edgeClass)).prodMk
      (measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun bond =>
        (measurable_pi_apply bond.val).comp (measurable_pi_apply edgeClass))

/-- Exact evaluation of BOTH independently built finite-product measures.
The joint law is proved by normalization, never by support comparison. -/
theorem freeClassChain_compProd_eq_root_map :
    (freeClassChainProduct data wellFormed selection d) ⊗ₘ
        (fixedClassCopyKernel data wellFormed selection d) =
      (volume : Measure (Class → PhasePoint d)).map
        (fun roots : Class → PhasePoint d =>
          ((fun (edgeClass : Class) (_ : BondOnSide data wellFormed selection true edgeClass) =>
              roots edgeClass),
            fun (edgeClass : Class) (_ : BondOnSide data wellFormed selection false edgeClass) =>
              roots edgeClass)) := by
  letI := sigmaFinite_freeClassChainProduct data wellFormed selection d
  letI := isSFiniteKernel_fixedClassCopyKernel data wellFormed selection d
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [Measure.lintegral_compProd hQ]
  change (∫⁻ free, ∫⁻ fixed, Q (free, fixed)
    ∂fixedClassCopyFiber data wellFormed selection d free
    ∂freeClassChainProduct data wellFormed selection d) = _
  simp_rw [fixedClassCopyFiber_eq_dirac, lintegral_dirac]
  rw [freeClassChainProduct_eq_root_map]
  have freeMeasurable : Measurable (fun roots : Class → PhasePoint d =>
      fun (edgeClass : Class) (_ : BondOnSide data wellFormed selection true edgeClass) =>
        roots edgeClass) :=
    measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun _ =>
      measurable_pi_apply edgeClass
  have fixedMeasurable : Measurable (fun roots : Class → PhasePoint d =>
      fun (edgeClass : Class) (_ : BondOnSide data wellFormed selection false edgeClass) =>
        roots edgeClass) :=
    measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun _ =>
      measurable_pi_apply edgeClass
  exact (lintegral_map (μ := (volume : Measure (Class → PhasePoint d)))
    (hQ.comp (measurable_id.prodMk (measurable_fixedCopiesFromFree data wellFormed selection d)))
    freeMeasurable).trans (lintegral_map hQ (freeMeasurable.prodMk fixedMeasurable)).symm

/-- Existing original chain product equals the genuine actual free-chain
outer / translated-fixed-copy inner joint law under literal restriction. -/
theorem originalClassProduct_map_actualSplit_eq_compProd :
    (affectedOriginalVectorChainProduct hp ha selection d).map
        (actualClassSplit data wellFormed selection d) =
      (freeClassChainProduct data wellFormed selection d) ⊗ₘ
        (fixedClassCopyKernel data wellFormed selection d) := by
  have rootMeasurable : Measurable (fun roots : Class → PhasePoint d =>
      fun (edgeClass : Class) (_ : OriginalBond (canonicalOriginalSegment hp edgeClass.val)) =>
        roots edgeClass) :=
    measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun _ =>
      measurable_pi_apply edgeClass
  rw [freeClassChain_compProd_eq_root_map, affectedOriginalVectorChainProduct_eq_root_map,
    Measure.map_map (measurable_actualClassSplit data wellFormed selection d)
      rootMeasurable]
  rfl

/-- SAME arbitrary measurable joint test of all actual free and fixed
bond assignments. No product-test assumption or finite-integral premise. -/
theorem lintegral_originalClassProduct_actualSplit
    {Q : FreeClassPhases data wellFormed selection d ×
      FixedClassPhases data wellFormed selection d → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ original, Q (actualClassSplit data wellFormed selection d original)
        ∂affectedOriginalVectorChainProduct hp ha selection d =
      ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂fixedClassCopyKernel data wellFormed selection d free
        ∂freeClassChainProduct data wellFormed selection d := by
  letI := sigmaFinite_freeClassChainProduct data wellFormed selection d
  letI := isSFiniteKernel_fixedClassCopyKernel data wellFormed selection d
  rw [← lintegral_map hQ (measurable_actualClassSplit data wellFormed selection d),
    originalClassProduct_map_actualSplit_eq_compProd, Measure.lintegral_compProd hQ]

end
end Boltzmann.Molecule.ActualCutClassProduct
