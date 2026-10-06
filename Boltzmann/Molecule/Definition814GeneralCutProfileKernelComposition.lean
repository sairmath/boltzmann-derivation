module

public import Boltzmann.Molecule.Definition73FixedProfileFluxKernel
public import Boltzmann.Molecule.Definition812GeneralCutFreeFixedParameters
public import Boltzmann.Molecule.Definition814AllCGeneralCutProfileIntegral
public import Mathlib.Probability.Kernel.Composition.CompProd

/-!
# Actual free-before-fixed composition of ordinary profile kernels

This is the one-step operator used in the finite cut-tree induction of
Proposition 8.18, interpreted with the common ordinary profiles of
Remark 8.15. The two output kernels are independently constructed. The
free kernel receives only inherited original fixed labels; the fixed
kernel receives its actual copied labels from THAT SAME free output.
Their joint result is read through the actual inverse star/time chart.

For all-C data the resulting kernel is exactly the original ordinary
profile kernel at every fixed tuple. This is an equality of kernels, not
an assumed step law or an aggregate test identity used termwise. Outputs
need not be full; arbitrary selection and fixed-end orientations remain.
No native singular mixed-fixed composition is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutProfileKernelComposition

open Classical MeasureTheory ProbabilityTheory
open FixedProfileFluxKernel GeneralCutFreeFixedParameters
open AllCGeneralCutProfileIntegral
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal ProbabilityTheory

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) (d : ℕ)

local notation "M" => data.incidence
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)
local notation "Input" N => Definition73RealAssociatedVariables d N
local notation "Boundary" N => Definition73FixedPhaseConfiguration d N

/-- Independently compose the actual child laws in printed cut order,
retaining the original supplied boundary and the entire common Q carrier. -/
def composeGeneralCutKernels
    (free : Kernel ((Boundary Free)) ((Input Free)))
    (fixed : Kernel ((Boundary Fixed)) ((Input Fixed))) :
    Kernel ((Boundary M)) ((Input M)) :=
  ((free.comap (generalCutFreeFixedParameters data wellFormed selection d)
      (measurable_generalCutFreeFixedParameters data wellFormed selection d)) ⊗ₖ
    fixed.comap
      (fun pair : (Boundary M) × (Input Free) =>
        generalCutOutputFixedParameters data wellFormed selection d false
          (generalCutAnchoredParameters data wellFormed selection d pair.1 pair.2))
      (measurable_generalCutAnchoredFixedOutputParameters data wellFormed selection d)).map
    (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d).symm

/-- S-finiteness is derived from the actual children and exact measurable
parameter readers, not made into a new cut-law assumption. -/
theorem isSFiniteKernel_composeGeneralCutKernels
    (free : Kernel ((Boundary Free)) ((Input Free)))
    (fixed : Kernel ((Boundary Fixed)) ((Input Fixed)))
    [IsSFiniteKernel free] [IsSFiniteKernel fixed] :
    IsSFiniteKernel (composeGeneralCutKernels data wellFormed selection d free fixed) := by
  unfold composeGeneralCutKernels
  infer_instance

/-- Every measurable original test has the exact independently assembled
free-outer/fixed-inner formula, with no product-test replacement. -/
theorem lintegral_composeGeneralCutKernels
    (free : Kernel ((Boundary Free)) ((Input Free)))
    (fixed : Kernel ((Boundary Fixed)) ((Input Fixed)))
    [IsSFiniteKernel free] [IsSFiniteKernel fixed]
    (originalFixed : (Boundary M)) {Q : (Input M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ input, Q input
      ∂composeGeneralCutKernels data wellFormed selection d free fixed originalFixed) =
      ∫⁻ outer, ∫⁻ inner,
        Q ((generalCutOutputRealAssociatedMeasurableEquiv
          data wellFormed selection d).symm (outer, inner))
        ∂fixed (generalCutOutputFixedParameters data wellFormed selection d false
          (generalCutAnchoredParameters data wellFormed selection d originalFixed outer))
        ∂free (generalCutFreeFixedParameters data wellFormed selection d originalFixed) := by
  rw [composeGeneralCutKernels, Kernel.lintegral_map _
    (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d).symm.measurable
    originalFixed hQ]
  exact Kernel.lintegral_compProd _ _ originalFixed
    (hQ.comp (generalCutOutputRealAssociatedMeasurableEquiv
      data wellFormed selection d).symm.measurable)

/-- The original all-C profile law equals the independently composed
actual child profile laws at every original fixed tuple. Measurability and
s-finiteness needed for the composition are derived from the profiles. -/
theorem composeGeneralCutKernels_profile_eq
    (allC : ∀ atom : (M).Atom, (M).atomKind atom = .C)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : (M).Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞) :
    let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection presentations
    let free := generalCutOutputBranchPresentationFamily data wellFormed selection true whole
    let fixed := generalCutOutputBranchPresentationFamily data wellFormed selection false whole
    let freeProfiles := fun atom => profiles (generalCutOutputAtomEquiv
      data wellFormed selection true atom).val
    let fixedProfiles := fun atom => profiles (generalCutOutputAtomEquiv
      data wellFormed selection false atom).val
    composeGeneralCutKernels data wellFormed selection d
        (fixedProfileFluxKernel free epsilon freeProfiles)
        (fixedProfileFluxKernel fixed epsilon fixedProfiles) =
      fixedProfileFluxKernel presentations epsilon profiles := by
  dsimp only
  let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection presentations
  let free := generalCutOutputBranchPresentationFamily data wellFormed selection true whole
  let fixed := generalCutOutputBranchPresentationFamily data wellFormed selection false whole
  let freeProfiles := fun atom => profiles (generalCutOutputAtomEquiv
    data wellFormed selection true atom).val
  let fixedProfiles := fun atom => profiles (generalCutOutputAtomEquiv
    data wellFormed selection false atom).val
  let left := fixedProfileFluxKernel free epsilon freeProfiles
  let right := fixedProfileFluxKernel fixed epsilon fixedProfiles
  letI : IsSFiniteKernel left := isSFiniteKernel_fixedProfileFluxKernel
    free epsilon freeProfiles (fun atom point => finiteProfiles _ point)
  letI : IsSFiniteKernel right := isSFiniteKernel_fixedProfileFluxKernel
    fixed epsilon fixedProfiles (fun atom point => finiteProfiles _ point)
  let parameters := generalCutAnchoredParameters data wellFormed selection d
  let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
  let dependent : Kernel ((Boundary M) × (Input Free)) ((Input Fixed)) :=
    right.comap
      (fun pair => generalCutOutputFixedParameters data wellFormed selection d false
        (parameters pair.1 pair.2))
      (measurable_generalCutAnchoredFixedOutputParameters data wellFormed selection d)
  change composeGeneralCutKernels data wellFormed selection d left right = _
  apply Kernel.ext
  intro originalFixed
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_composeGeneralCutKernels data wellFormed selection d left right originalFixed hQ,
    lintegral_fixedProfileFluxKernel presentations epsilon profiles measurableProfiles originalFixed hQ]
  have innerMeasurable : Measurable (fun outer : (Input Free) =>
      ∫⁻ inner, Q (chart.symm (outer, inner))
        ∂right (generalCutOutputFixedParameters data wellFormed selection d false
          (parameters originalFixed outer))) := by
    exact (hQ.comp chart.symm.measurable).lintegral_kernel_prod_right''
      (η := dependent) (a := originalFixed)
  rw [lintegral_fixedProfileFluxKernel free epsilon freeProfiles
    (fun atom => measurableProfiles _) _ innerMeasurable]
  have ordered := lintegral_allC_generalCut_profileFlux_ordered data wellFormed selection
    allC d originalFixed presentations epsilon profiles measurableProfiles Q hQ
  refine Eq.trans ?_ ordered.symm
  apply lintegral_congr
  intro outer
  dsimp only [right]
  rw [lintegral_fixedProfileFluxKernel fixed epsilon fixedProfiles
    (fun atom => measurableProfiles _)
    (generalCutOutputFixedParameters data wellFormed selection d false
      (parameters originalFixed outer))
    (Q := fun inner => Q (chart.symm (outer, inner)))
    ((hQ.comp chart.symm.measurable).comp measurable_prodMk_left)]
  dsimp only [fixedProfileFluxDensity, generalCutOutputParameterizedState]
  rw [generalCutOutputFixedParameters_anchored_free]
  exact mul_comm _ _

end

end Boltzmann.Molecule.GeneralCutProfileKernelComposition
