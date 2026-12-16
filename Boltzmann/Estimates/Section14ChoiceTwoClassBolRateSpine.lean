module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateWord
public import Boltzmann.Estimates.Section14RegularizedLocalizedBol
public import Boltzmann.Molecule.Section14ChoiceTwoSpineComposition
public import Boltzmann.Molecule.Section14FixedTopSpineFlat
public import Boltzmann.Molecule.Section14FixedTopRegularizedPeel
public import Boltzmann.Molecule.Section14RootSegmentStar
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateCore

/-!
# The regularized density as ordered integrals over the branches (node B5)

Locked arXiv:2408.07818v3, Section 14.3 Points 4--5 and (14.30) (printed
pp. 175--177), Definition 8.16 and (8.7).

At EVERY root phase, the output-weighted regularized density of a measurable
piece is the sum over the `2^|I|` near/far branches of a gain package
(`Section14GainPackage.section14_cases`) of the ordered integrals, along any
sided spine of the Point 4 regularized molecule, of the weighted branch tests
(`maxwell_density_eq_branch_ordered`). The composition of the sided spine
(`section14RegularizedData_fixedEndsAreTop`, `sidedSpineKernel_eq`) needs the
O-site step law, and the flat ordered form needs F1
(`SidedSpineFlatStatement`); both are explicit hypotheses here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory ProbabilityTheory Kinetic
open Boltzmann.Molecule ActualProfileCutTree ActualNativeFreeSpine RetainedFixedTopDisintegration
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed Section14FixedTopCutStepLaw
open Section14ChoiceTwoSpineComposition
open scoped ENNReal

noncomputable section

section Spine

variable (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
  (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)

local notation "Bd" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
local notation "Reg" => M.section14RegularizedData uniqueRoot connected hasAtom noLinks
local notation "regWf" => M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom noLinks singleLayer

/-- **The density's regularized kernel along a sided spine.** At a constant
root tuple, the retained fixed-top kernel of the regularized molecule (for any
schedule and presentations of the root boundary) is the composition kernel of
any sided spine. -/
theorem regularized_lintegral_eq_sidedSpine (oLaw : FixedTopOSitePeelStatement)
    {tree : CutTree (Reg) (regWf)} (spine : SidedSpine tree) {d : ℕ} (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    (schedule : (Bd).data.incidence.Definition73AtomLinearization)
    (original : (Bd).data.incidence.Definition73AtomBranchPresentationFamily)
    (z : Boltzmann.PhasePoint d)
    (F : Definition73AllEdgeRealAssociatedVariables d (Reg).incidence → ℝ≥0∞) :
    (∫⁻ state, F state ∂retainedFixedTopKernel (Section14RootSegment.schedule (Root) schedule)
        (Section14RootSegment.incidence_linePathWellFormed (Root) (Bd).wellFormed.linePathWellFormed
          (Bd).wellFormed.parentAcyclic) (Section14RootSegment.presentations (Root) original) epsilon
        (fun _ => z)) =
      ∫⁻ state, F state ∂sidedSpineKernel spine d epsilon (fun _ => z) := by
  rw [sidedSpineKernel_eq oLaw spine hd he
      (section14RegularizedData_fixedEndsAreTop M uniqueRoot connected hasAtom noLinks),
    fixedSideKernel_top_eq,
    retainedFixedTopKernel_eq_of_choices (canonicalSchedule (regWf))
      (Section14RootSegment.schedule (Root) schedule) (regWf).linePathWellFormed (canonicalFamily (regWf))
      (Section14RootSegment.presentations (Root) original) he]
  rfl

/-- **The density's regularized integral is the ordered integral** of the
sided spine's terminal laws (F1), with the root boundary's epsilon factor. -/
theorem regularized_lintegral_eq_ordered (oLaw : FixedTopOSitePeelStatement)
    (flat : SidedSpineFlatStatement)
    {tree : CutTree (Reg) (regWf)} (spine : SidedSpine tree) (baseSmall : spine.BaseSmall)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (schedule : (Bd).data.incidence.Definition73AtomLinearization)
    (original : (Bd).data.incidence.Definition73AtomBranchPresentationFamily)
    (z : Boltzmann.PhasePoint d)
    (F : Definition73AllEdgeRealAssociatedVariables d (Reg).incidence → ℝ≥0∞) (measurableF : Measurable F)
    (inputs : Section14SelectedNativeIntegration.Inputs tree d) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Bd).data.incidence epsilon) *
        (∫⁻ state, F state ∂retainedFixedTopKernel (Section14RootSegment.schedule (Root) schedule)
          (Section14RootSegment.incidence_linePathWellFormed (Root) (Bd).wellFormed.linePathWellFormed
            (Bd).wellFormed.parentAcyclic) (Section14RootSegment.presentations (Root) original) epsilon
          (fun _ => z)) =
      Section14SelectedNativeIntegration.orderedIntegral tree d id epsilon
        (sidedSpineTerminalKernel spine d epsilon) (fun _ => z)
        (ActualTerminalExecutionOrder.terminalExecutionOrder tree) F inputs := by
  rw [regularized_lintegral_eq_sidedSpine M uniqueRoot connected hasAtom noLinks singleLayer oLaw spine hd he
    schedule original z F, ← Section14RootSegment.epsilonFactor (Root) d epsilon]
  exact flat spine (M.section14RegularizedData_noEmpty uniqueRoot connected hasAtom noLinks)
    (section14RegularizedData_fixedEndsAreTop M uniqueRoot connected hasAtom noLinks) baseSmall d hd epsilon he
    (fun _ => z) F measurableF inputs

/-- **The weighted density as a sum of branch ordered integrals.** For a gain
package on the copied contact support, the near/far branch tests of the
recovered piece (`section14_cases`) are measurable, below the recovered piece,
supported in their branch regions, and at EVERY root phase the output-weighted
density is the sum over the branches of the ordered integrals of the weighted
branch tests along any sided spine. -/
theorem maxwell_density_eq_branch_ordered (oLaw : FixedTopOSitePeelStatement)
    (flat : SidedSpineFlatStatement)
    {tree : CutTree (Reg) (regWf)} (spine : SidedSpine tree) (baseSmall : spine.BaseSmall)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {I : Type} [Fintype I]
    (pkg : Section14GainPackage (Reg) epsilon
      (copiedContactSupport M uniqueRoot connected hasAtom noLinks presentations (d := d) epsilon) I)
    (q : Definition73AllEdgeRealAssociatedVariables d (Bd).data.incidence → ℝ≥0∞) (measurableQ : Measurable q) :
    ∃ qCase : (I → Fin 2) → Definition73AllEdgeRealAssociatedVariables d (Reg).incidence → ℝ≥0∞,
      (∀ branch, Measurable (qCase branch)) ∧
      (∀ branch state, qCase branch state ≤ q (Section14RootSegment.stateRecover (Root) state)) ∧
      (∀ branch state, qCase branch state ≠ 0 → state ∈ pkg.caseRegion branch) ∧
      ∀ (query outputBeta : ℝ) (phase : Boltzmann.PhasePoint d)
        (inputs : Section14SelectedNativeIntegration.Inputs tree d),
        maxwellianWeight outputBeta phase *
            M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom
              (canonicalSchedule (Bd).wellFormed)
              (fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
                (presentations atom)) epsilon query q phase =
          ∑ branch : I → Fin 2, Section14SelectedNativeIntegration.orderedIntegral tree d id epsilon
            (sidedSpineTerminalKernel spine d epsilon) (fun _ => freeTransport (-query) phase)
            (ActualTerminalExecutionOrder.terminalExecutionOrder tree)
            (fun state => maxwellianWeight outputBeta phase * qCase branch state) inputs := by
  have measurableInput : Measurable (fun state => q (Section14RootSegment.stateRecover (Root) state)) :=
    measurableQ.comp (Section14RootSegment.measurable_stateRecover (Root) d)
  obtain ⟨qCase, measurableCase, dominated, caseSupport, _good, integral⟩ :=
    Section14GainPackage.section14_cases M uniqueRoot connected hasAtom noLinks he presentations pkg
      (canonicalSchedule (Bd).wellFormed) (fun state => q (Section14RootSegment.stateRecover (Root) state))
      measurableInput
  refine ⟨qCase, measurableCase, dominated, caseSupport, ?_⟩
  intro query outputBeta phase inputs
  have identity := integral (fun _ => freeTransport (-query) phase)
  unfold LabeledMolecule.section14RegularizedRetainedDensity
  refine (congrArg (fun value => maxwellianWeight outputBeta phase *
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Bd).data.incidence epsilon) * value)) identity).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro branch _
  rw [← regularized_lintegral_eq_ordered M uniqueRoot connected hasAtom noLinks singleLayer oLaw flat spine
    baseSmall hd he (canonicalSchedule (Bd).wellFormed)
    (fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom (presentations atom))
    (freeTransport (-query) phase) (fun state => maxwellianWeight outputBeta phase * qCase branch state)
    (measurable_const.mul (measurableCase branch)) inputs]
  rw [← mul_assoc, mul_comm (maxwellianWeight outputBeta phase), mul_assoc]
  congr 1
  exact (lintegral_const_mul _ (measurableCase branch)).symm

end Spine

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
