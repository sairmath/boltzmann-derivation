module

public import Boltzmann.Molecule.ActualFixedChildProfileLimit
public import Boltzmann.Molecule.ActualFixedChildParameterizedState
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization

/-!
# Independently normalized actual F / XF / XX profile pairing

Each output carries its own original integer-power epsilon normalization.
The actual masked profiles and printed fluxes are unchanged. Both fixed-child
outputs use the inherited parent-free anchors, not a fresh fixed tuple.
The existing original-profile theorem supplies joint L1 and both common
limits. Exact copy measures implement consumed deltas; the remaining
vector/radial profiles share one scale. No positive-scale singular-source
identity, everywhere-fixed L1, or indicator-profile convergence is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedChildNormalizedProfile

open Classical MeasureTheory Filter
open ActualMaskedBranchRemainder MaskedVectorRemainder ActualBothChildSourceFactors
open ActualBothChildClassAllocation ActualFixedChildJointSource ActualFixedChildJointPairing
open ActualFixedChildParameterizedState OriginalUnionStarSource NonfullFixedCoordinateTransfer
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputNormalization
open MoleculeData.GeneralCutAnchoredIntegral MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped Topology ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "ChildData" => generalCutOutputData data wf selection false
local notation "ChildWF" => generalCutOutputData_wellFormed data wf selection false
local notation "Child" => MoleculeData.incidence ChildData
local notation "FirstFree" => MoleculeData.incidence (generalCutOutputData data wf selection true)

/-- The two actual cut partitions preserve the original zpow prefactor;
only scalar factors, never dependent integrals, are reordered. -/
theorem fixedChild_associatedEpsilonFactor_mul
    (childSelection : Finset (Child).Atom) (d : ℕ) {epsilon : ℝ}
    (nonzero : epsilon ≠ 0) :
    (definition73AssociatedEpsilonFactor d
        (generalCutOutputData ChildData ChildWF childSelection true).incidence epsilon *
      definition73AssociatedEpsilonFactor d
        (generalCutOutputData ChildData ChildWF childSelection false).incidence epsilon) *
      definition73AssociatedEpsilonFactor d FirstFree epsilon =
        definition73AssociatedEpsilonFactor d M epsilon := by
  rw [generalCutOutput_associatedEpsilonFactor_mul ChildData ChildWF childSelection d nonzero,
    mul_comm]
  exact generalCutOutput_associatedEpsilonFactor_mul data wf selection d nonzero

/-- The three independently normalized extended-nonnegative factors retain
infinite values; the algebra uses no cancellation or finiteness assumption. -/
theorem normalized_three_product (childSelection : Finset (Child).Atom)
    (d : ℕ) {epsilon : ℝ} (positive : 0 < epsilon) (xf xx firstFree : ℝ≥0∞) :
    ((ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData ChildData ChildWF childSelection true).incidence epsilon) * xf) *
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData ChildData ChildWF childSelection false).incidence epsilon) * xx)) *
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d FirstFree epsilon) * firstFree) =
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) * ((xf * xx) * firstFree) := by
  have hxf : 0 ≤ definition73AssociatedEpsilonFactor d
      (generalCutOutputData ChildData ChildWF childSelection true).incidence epsilon :=
    (zpow_pos positive _).le
  have hxx : 0 ≤ definition73AssociatedEpsilonFactor d
      (generalCutOutputData ChildData ChildWF childSelection false).incidence epsilon :=
    (zpow_pos positive _).le
  calc
    _ = ((ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (generalCutOutputData ChildData ChildWF childSelection true).incidence epsilon) *
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (generalCutOutputData ChildData ChildWF childSelection false).incidence epsilon)) *
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d FirstFree epsilon)) *
        ((xf * xx) * firstFree) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul hxf, ← ENNReal.ofReal_mul (mul_nonneg hxf hxx),
        fixedChild_associatedEpsilonFactor_mul data wf selection childSelection d positive.ne']

/-- Literal inherited/masked output profiles and printed fluxes, with each
output's own epsilon factor. State arguments will be the actual readers. -/
def normalizedOutputProductAtStates {d : ℕ}
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (Child).Atom) (epsilon : ℝ)
    (vectors : (M).Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : (M).Atom → ℝ → ℝ≥0∞)
    (xf : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData ChildData ChildWF childSelection true).incidence)
    (xx : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData ChildData ChildWF childSelection false).incidence)
    (firstFree : Definition73AllEdgeRealAssociatedVariables d FirstFree) : ℝ≥0∞ :=
  let name := fun atom : (Child).Atom => (generalCutOutputAtomEquiv data wf selection false atom).val
  let whole := generalCutOriginalBranchPresentationFamily
    wf.linePathWellFormed wf.parentAcyclic selection presentations
  let child := generalCutOutputBranchPresentationFamily data wf selection false whole
  let parentMask := actualConsumedMask wf.linePathWellFormed presentations selection
  let childMask := actualConsumedMask (ChildWF).linePathWellFormed child childSelection
  let childWhole := generalCutOriginalBranchPresentationFamily
    (ChildWF).linePathWellFormed (ChildWF).parentAcyclic childSelection child
  let childProfiles := maskedResidualProfiles childMask
    (fun atom branch point => maskedVectorCoordinateProfile parentMask vectors (name atom) branch point)
    (fun atom => radial (name atom))
  ((ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData ChildData ChildWF childSelection true).incidence epsilon) *
      definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily ChildData ChildWF childSelection true childWhole)
        epsilon (fun atom => childProfiles
          (generalCutOutputAtomEquiv ChildData ChildWF childSelection true atom).val) xf) *
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData ChildData ChildWF childSelection false).incidence epsilon) *
      definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily ChildData ChildWF childSelection false childWhole)
        epsilon (fun atom => childProfiles
          (generalCutOutputAtomEquiv ChildData ChildWF childSelection false atom).val) xx)) *
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d FirstFree epsilon) *
      definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily data wf selection true whole)
        epsilon (fun atom => maskedResidualProfiles parentMask vectors radial
          (generalCutOutputAtomEquiv data wf selection true atom).val) firstFree)

/-- The three states are the ACTUAL original-to-parent-to-fixed-child
states, with no source or alignment premise. -/
def normalizedFixedChildOutputProduct {d : ℕ}
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (Child).Atom) (epsilon : ℝ)
    (vectors : (M).Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : (M).Atom → ℝ → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ≥0∞ :=
  let firstState := generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state
  let childState := generalCutOriginalState (ChildWF).linePathWellFormed (ChildWF).parentAcyclic
    childSelection (generalCutOutputState data wf selection false firstState)
  normalizedOutputProductAtStates data wf selection presentations childSelection epsilon vectors radial
    (generalCutOutputState ChildData ChildWF childSelection true childState)
    (generalCutOutputState ChildData ChildWF childSelection false childState)
    (generalCutOutputState data wf selection true firstState)

/-- The concrete normalized product is exactly the original prefactor
times the existing actual three-output product. -/
theorem normalizedFixedChildOutputProduct_eq_scalar {d : ℕ}
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (Child).Atom) {epsilon : ℝ} (positive : 0 < epsilon)
    (vectors : (M).Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : (M).Atom → ℝ → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    normalizedFixedChildOutputProduct data wf selection presentations childSelection epsilon
      vectors radial state = ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        bothChildOutputProduct data wf selection false presentations childSelection epsilon
          vectors radial state := by
  dsimp only [normalizedFixedChildOutputProduct, normalizedOutputProductAtStates,
    bothChildOutputProduct, Bool.not]
  exact normalized_three_product data wf selection childSelection d positive _ _ _

/-- Pointwise actual parameterized realization of all THREE factors.
The fixed-child boundary retains the SAME derived parent-free anchors. -/
theorem normalizedFixedChildOutputProduct_eq_parameterized {d : ℕ}
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (Child).Atom) (epsilon : ℝ)
    (vectors : (M).Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : (M).Atom → ℝ → ℝ≥0∞)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M) :
    let parentInput := generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input
    let parentAnchors := generalCutAnchoredParameters data wf selection d originalFixed parentInput.1
    let inherited := generalCutOutputFixedParameters data wf selection d false parentAnchors
    let childInput := generalCutOutputRealAssociatedMeasurableEquiv
      ChildData ChildWF childSelection d parentInput.2
    let childAnchors := generalCutAnchoredParameters ChildData ChildWF childSelection d
      inherited childInput.1
    normalizedFixedChildOutputProduct data wf selection presentations childSelection epsilon
      vectors radial (definition73GlueFixedPhase d M originalFixed input.1, input.2) =
    normalizedOutputProductAtStates data wf selection presentations childSelection epsilon vectors radial
      (generalCutOutputParameterizedState ChildData ChildWF childSelection d true childAnchors childInput.1)
      (generalCutOutputParameterizedState ChildData ChildWF childSelection d false childAnchors childInput.2)
      (generalCutOutputParameterizedState data wf selection d true parentAnchors parentInput.1) := by
  intro parentInput parentAnchors inherited childInput childAnchors
  have xf := fixedChildOutputState_eq_parameterized data wf selection d childSelection
    originalFixed input true
  have xx := fixedChildOutputState_eq_parameterized data wf selection d childSelection
    originalFixed input false
  have firstFree := generalCutAnchoredOutputState_eq_phaseReader
    data wf selection d originalFixed input true
  simp only [generalCutOutputIntegratedInput,
    generalCutWholeOutputMeasurableEquiv_original] at xf xx firstFree
  change generalCutOutputState data wf selection true
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection
      (definition73GlueFixedPhase d M originalFixed input.1, input.2)) = _ at firstFree
  unfold normalizedFixedChildOutputProduct
  dsimp only
  rw [xf, xx, firstFree]

private theorem ordered_const_mul (childSelection : Finset (Child).Atom) (d : ℕ)
    (coefficient : ℝ) (F : OriginalInput data wf selection childSelection d → ℝ) :
    orderedIntegral data wf selection childSelection d (fun input => coefficient * F input) =
      coefficient * orderedIntegral data wf selection childSelection d F := by
  unfold orderedIntegral
  simp_rw [integral_const_mul]

private theorem absolute_const_mul (childSelection : Finset (Child).Atom) (d : ℕ)
    (coefficient : ℝ) (F : OriginalInput data wf selection childSelection d → ℝ) :
    orderedAbsoluteIntegral data wf selection childSelection d (fun input => coefficient * F input) =
      ‖coefficient‖ₑ * orderedAbsoluteIntegral data wf selection childSelection d F := by
  unfold orderedAbsoluteIntegral
  simp_rw [enorm_mul, lintegral_const_mul' ‖coefficient‖ₑ _ enorm_ne_top]

/-- Genuine normalized ordered pairing: all original fixed parameters,
signed clocks, and the SAME compact joint test. Original L1 is discharged. -/
theorem finite_and_tendsto_fixedChildNormalizedProfile_regularSource {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (Child).Atom)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (vectorProfiles : (M).Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : (M).Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1) :
    let second := originalChildSelection data wf selection false childSelection
    let H := OriginalInput data wf selection childSelection d
    let state := fun input : H =>
      (allEdgeReader wf.linePathWellFormed selection second d input.1.2 input.1.1, input.2)
    let scaledVectors := fun (scale : ℝ) atom branch point => ENNReal.ofReal
      (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point))
    let scaledRadial := fun (scale : ℝ) atom radius => ENNReal.ofReal
      (scale * radialProfiles atom (scale * radius))
    let integrand := fun (scale : ℝ) (input : H) =>
      (normalizedFixedChildOutputProduct data wf selection presentations childSelection epsilon
        (scaledVectors scale) (scaledRadial scale) (state input)).toReal * Q (state input)
    (∀ scale : ℝ, 0 < scale →
      orderedAbsoluteIntegral data wf selection childSelection d (integrand scale) < ∞) ∧
    Tendsto (fun scale : ℝ => orderedIntegral data wf selection childSelection d (integrand scale))
      atTop (𝓝 (∫ originalState, Q originalState
        ∂ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) •
          schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
    Tendsto (fun scale : ℝ => orderedIntegral data wf selection childSelection d (integrand scale))
      atTop (𝓝 (∫ input : Definition73RealAssociatedVariables d M ×
          Definition73FixedPhaseConfiguration d M,
        Q ((nonfullFixedCoordinateMeasurableEquiv (d := d) («M» := data.incidence)).symm input)
          ∂ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) •
            nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  intro second H state scaledVectors scaledRadial integrand
  let coefficient := definition73AssociatedEpsilonFactor d M epsilon
  have nonnegative : 0 ≤ coefficient := (zpow_pos hepsilon _).le
  let baseIntegrand := fun (scale : ℝ) (input : H) =>
    (bothChildOutputProduct data wf selection false presentations childSelection epsilon
      (scaledVectors scale) (scaledRadial scale) (state input)).toReal * Q (state input)
  obtain ⟨finite, _, regularLimit, nonfullLimit⟩ :=
    ActualFixedChildProfileLimit.finite_and_tendsto_fixedChildProfile_regularSource
      data wf selection schedule presentations childSelection hd hepsilon Q hQ hcompact
      vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass
  have integrand_eq (scale : ℝ) :
      integrand scale = fun input => coefficient * baseIntegrand scale input := by
    funext input
    change (normalizedFixedChildOutputProduct data wf selection presentations childSelection epsilon
      (scaledVectors scale) (scaledRadial scale) (state input)).toReal * Q (state input) =
        coefficient * baseIntegrand scale input
    rw [normalizedFixedChildOutputProduct_eq_scalar data wf selection presentations childSelection
      hepsilon, ENNReal.toReal_mul, ENNReal.toReal_ofReal nonnegative]
    exact mul_assoc _ _ _
  have agreement :
      (fun scale : ℝ => orderedIntegral data wf selection childSelection d (integrand scale)) =
      (fun scale : ℝ => coefficient *
        orderedIntegral data wf selection childSelection d (baseIntegrand scale)) := by
    funext scale
    rw [integrand_eq]
    exact ordered_const_mul data wf selection childSelection d coefficient (baseIntegrand scale)
  refine ⟨?_, ?_, ?_⟩
  · intro scale positive
    rw [integrand_eq]
    exact (absolute_const_mul data wf selection childSelection d coefficient
      (baseIntegrand scale)).trans_lt
        (ENNReal.mul_lt_top enorm_ne_top.lt_top (finite scale positive))
  · rw [agreement]
    simpa only [integral_smul_measure, smul_eq_mul, coefficient,
      ENNReal.toReal_ofReal (show 0 ≤ definition73AssociatedEpsilonFactor d M epsilon
        from nonnegative)] using regularLimit.const_mul coefficient
  · rw [agreement]
    simpa only [integral_smul_measure, smul_eq_mul, coefficient,
      ENNReal.toReal_ofReal (show 0 ≤ definition73AssociatedEpsilonFactor d M epsilon
        from nonnegative)] using nonfullLimit.const_mul coefficient

end

end Boltzmann.Molecule.ActualFixedChildNormalizedProfile
