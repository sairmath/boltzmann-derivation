module

public import Boltzmann.HardSphere.PartialDynamicsPenroseRegrouping

/-!
# Localized component operators for equation (5.28)

The component factor printed in equation (5.28) is not a bare flow operator.
It has the local form

`S_{M_j} o 1_{M_j}^{Lambda,Gamma}`.

This file adds the corresponding common-carrier partial-flow abstraction.
Each component has a particle support, a universally summable Definition-5.1
extended partial flow, and a real multiplier depending only on that support.
Its localized operator is the partial-flow operator composed on the right
with the multiplication operator.  Identifying this partial flow with the
molecule-prescribed `S_{M_j}` on the indicator support is the separate
Lemma-5.6 bridge; it is not asserted here.

For disjoint supports, two localized component operators commute once the
same explicit two-order summability and Fubini data required for the bare
flows are supplied.  The proof also uses the coordinate-dependence hypotheses
to commute either flow past the other component's multiplier.  No
summability, finite-fiber property, or molecule realization is inferred from
disjointness.

The final theorem is the localized common-carrier form of the ordered
regrouping step in (5.28).  A downstream molecule bridge must still identify
the supports, local multipliers, flow operators, and retained interaction
multiplier with the Definition-5.3 component indicators and the
Proposition-5.10 interaction data used in equation (5.28).
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-! ## Algebra of localized operator factors -/

/-- If two factors both commute with a fixed operator, then their ordered
composition commutes with that operator. -/
theorem definition57OperatorComposition_commutes_with
    {X : Type*} (first second fixed : Definition57LinearOperator X)
    (firstCommutes : Definition57OperatorsCommute first fixed)
    (secondCommutes : Definition57OperatorsCommute second fixed) :
    Definition57OperatorsCommute (first.comp second) fixed := by
  unfold Definition57OperatorsCommute at *
  apply LinearMap.ext
  intro f
  have hsecond := congrArg
    (fun operator : Definition57LinearOperator X => operator f)
    secondCommutes
  have hfirst := congrArg
    (fun operator : Definition57LinearOperator X => operator (second f))
    firstCommutes
  exact congrArg first hsecond |>.trans hfirst

/-- Two ordered two-factor compositions commute when all four cross pairs
commute.  No commutation within either ordered pair is required. -/
theorem definition57OperatorPairs_commute_of_cross_commute
    {X : Type*} (firstLeft firstRight secondLeft secondRight :
      Definition57LinearOperator X)
    (leftsCommute : Definition57OperatorsCommute firstLeft secondLeft)
    (firstRight_secondLeft :
      Definition57OperatorsCommute firstRight secondLeft)
    (firstLeft_secondRight :
      Definition57OperatorsCommute firstLeft secondRight)
    (rightsCommute : Definition57OperatorsCommute firstRight secondRight) :
    Definition57OperatorsCommute
      (firstLeft.comp firstRight) (secondLeft.comp secondRight) := by
  unfold Definition57OperatorsCommute at *
  apply LinearMap.ext
  intro f
  have hright : firstRight (secondRight f) =
      secondRight (firstRight f) := congrArg
    (fun operator : Definition57LinearOperator X => operator f)
    rightsCommute
  have hfirstLeftSecondRight : firstLeft (secondRight (firstRight f)) =
      secondRight (firstLeft (firstRight f)) := congrArg
    (fun operator : Definition57LinearOperator X => operator (firstRight f))
    firstLeft_secondRight
  have hfirstRightSecondLeft : firstRight (secondLeft (secondRight f)) =
      secondLeft (firstRight (secondRight f)) := congrArg
    (fun operator : Definition57LinearOperator X => operator (secondRight f))
    firstRight_secondLeft
  have hleft : firstLeft (secondLeft (firstRight (secondRight f))) =
      secondLeft (firstLeft (firstRight (secondRight f))) := congrArg
    (fun operator : Definition57LinearOperator X =>
      operator (firstRight (secondRight f))) leftsCommute
  change firstLeft (firstRight (secondLeft (secondRight f))) =
    secondLeft (secondRight (firstLeft (firstRight f)))
  calc
    firstLeft (firstRight (secondLeft (secondRight f))) =
        firstLeft (secondLeft (firstRight (secondRight f))) :=
      congrArg firstLeft hfirstRightSecondLeft
    _ = secondLeft (firstLeft (firstRight (secondRight f))) := hleft
    _ = secondLeft (firstLeft (secondRight (firstRight f))) :=
      congrArg (fun value => secondLeft (firstLeft value)) hright
    _ = secondLeft (secondRight (firstLeft (firstRight f))) :=
      congrArg secondLeft hfirstLeftSecondRight

/-! ## Localized partial-flow component families -/

/-- Component supports equipped with their local Definition-5.3-style
multiplier.  The multiplier is required to depend only on the component's
particle coordinates. -/
structure Definition51LocalizedPartialFlowComponentFamily
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (dynamics : Definition51PartialDynamicsRealization d N epsilon rule)
    (t : ℝ≥0) (Index : Type*) where
  support : Index → Definition51ParticleSubset N
  universallySummable : ∀ index : Index,
    Definition55FlowUniversallySummable
      (definition51ExtendedPartialFlowMap dynamics (support index) t)
  localMultiplier : Index → Definition51FullConfiguration d N → ℝ
  localMultiplierDepends : ∀ index : Index,
    Definition51FunctionDependsOnlyOn
      (support index) (localMultiplier index)

/-- The literal Definition-5.3 truncated molecule indicator depends only on
the molecule's particle coordinates.  This follows from the fact that its
partial trajectory is constructed from the restriction to that particle
set; no locality property of the ambient governing rule is added here. -/
theorem definition53TruncatedMoleculeIndicator_dependsOnly_particleSet
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell) :
    Definition51FunctionDependsOnlyOn M.particleSet
      (definition53TruncatedMoleculeIndicator truncated M) := by
  classical
  intro first second hrestriction
  have htrajectory :
      definition53MoleculePartialTrajectory truncated M first =
        definition53MoleculePartialTrajectory truncated M second := by
    funext time
    unfold definition53MoleculePartialTrajectory
    rw [hrestriction]
  let ReductionPackage
      (gamma : RawTrajectory d M.data.incidence.lineCount) :=
    PSigma fun reduction : AssociatedTopologicalReduction M.data epsilon gamma tau =>
      Definition53ReductionMatchesParticleLines M reduction ∧
        (∀ (time : ℝ≥0)
          (pair : DistinctParticlePair M.data.incidence.lineCount),
          time ∈ Set.Icc 0 tau →
          ParticlePairPrecollisionalAt epsilon gamma time pair →
          Definition53PrecollisionRepresentedByMolecule
            M reduction time pair)
  have transfer : ∀
      (source target : Definition51FullConfiguration d N),
      definition53MoleculePartialTrajectory truncated M source =
          definition53MoleculePartialTrajectory truncated M target →
        Nonempty (Definition53MoleculeReductionWitness truncated M source) →
          Nonempty (Definition53MoleculeReductionWitness truncated M target) := by
    intro source target hsourceTarget
    rintro ⟨witness⟩
    let sourcePackage : ReductionPackage
        (definition53MoleculePartialTrajectory truncated M source) :=
      ⟨witness.reduction, witness.particleLines,
        witness.noUnexpectedPrecollisions⟩
    let targetPackage : ReductionPackage
        (definition53MoleculePartialTrajectory truncated M target) :=
      hsourceTarget ▸ sourcePackage
    exact ⟨{
      reduction := targetPackage.fst
      particleLines := targetPackage.snd.1
      noUnexpectedPrecollisions := targetPackage.snd.2 }⟩
  have hevent :
      Definition53TruncatedMoleculeEvent truncated M first ↔
        Definition53TruncatedMoleculeEvent truncated M second := by
    unfold Definition53TruncatedMoleculeEvent
    constructor
    · exact transfer first second htrajectory
    · exact transfer second first htrajectory.symm
  unfold definition53TruncatedMoleculeIndicator
  exact if_congr hevent rfl rfl

namespace Definition51LocalizedPartialFlowComponentFamily

/-- Forget the local multipliers and retain the underlying partial-flow
family. -/
def toPartialFlowComponentFamily
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index) :
    Definition51PartialFlowComponentFamily dynamics t Index where
  support := components.support
  universallySummable := components.universallySummable

/-- The universally summable extended partial-flow operator of one
component. -/
def flowOperator
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index)
    (index : Index) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  components.toPartialFlowComponentFamily.operator index

/-- Multiplication by the local component indicator or weight. -/
def multiplierOperator
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index)
    (index : Index) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition57MultiplicationOperator (components.localMultiplier index)

/-- The literal partial-flow localized factor `S_j o 1_j`, where `S_j`
denotes the supplied Definition-5.1 extended partial flow, not yet a
molecule-prescribed transport. -/
def operator
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index)
    (index : Index) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  (components.flowOperator index).comp
    (components.multiplierOperator index)

/-- Map an explicit ordered component list to the corresponding localized
operators. -/
def operators
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index)
    (indices : List Index) :
    List (Definition57LinearOperator
      (Definition51FullConfiguration d N)) :=
  indices.map components.operator

@[simp]
theorem operators_append
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index)
    (first second : List Index) :
    components.operators (first ++ second) =
      components.operators first ++ components.operators second := by
  exact List.map_append

end Definition51LocalizedPartialFlowComponentFamily

/-- Localized component factors on disjoint supports commute.  The analytic
witness concerns the two flow factors; universal summability also covers the
flow applied to every locally multiplied density. -/
theorem definition51LocalizedPartialFlowComponentOperators_commute
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (dynamics : Definition51PartialDynamicsRealization d N epsilon rule)
    (t : ℝ≥0) {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index)
    (first second : Index)
    (hdisjoint :
      Disjoint (components.support first) (components.support second))
    (witness : Definition51PartialFlowTwoOrderWitness dynamics t
      (components.support first) (components.support second)) :
    Definition57OperatorsCommute
      (components.operator first) (components.operator second) := by
  have hflows : Definition57OperatorsCommute
      (components.flowOperator first) (components.flowOperator second) :=
    definition51PartialFlowComponentOperators_commute dynamics t
      components.toPartialFlowComponentFamily first second hdisjoint witness
  have hfirstMultiplierSecondFlow : Definition57OperatorsCommute
      (components.multiplierOperator first)
      (components.flowOperator second) :=
    definition57OperatorsCommute_symm
      (definition51ExtendedPartialFlowLinearOperator_commutesWithMultiplication_of_disjoint
        dynamics (components.support first) (components.support second)
        hdisjoint t (components.universallySummable second)
        (components.localMultiplier first)
        (components.localMultiplierDepends first))
  have hfirstFlowSecondMultiplier : Definition57OperatorsCommute
      (components.flowOperator first)
      (components.multiplierOperator second) :=
    definition51ExtendedPartialFlowLinearOperator_commutesWithMultiplication_of_disjoint
      dynamics (components.support second) (components.support first)
      hdisjoint.symm t (components.universallySummable first)
      (components.localMultiplier second)
      (components.localMultiplierDepends second)
  have hmultipliers : Definition57OperatorsCommute
      (components.multiplierOperator first)
      (components.multiplierOperator second) :=
    definition57MultiplicationOperators_commute
      (components.localMultiplier first)
      (components.localMultiplier second)
  exact definition57OperatorPairs_commute_of_cross_commute
    (components.flowOperator first)
    (components.multiplierOperator first)
    (components.flowOperator second)
    (components.multiplierOperator second)
    hflows hfirstMultiplierSecondFlow hfirstFlowSecondMultiplier hmultipliers

/-- A localized component factor on `evolved` commutes with a multiplier
depending only on a disjoint retained support. -/
theorem definition51LocalizedPartialFlowComponentOperator_commutesWithMultiplication
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (dynamics : Definition51PartialDynamicsRealization d N epsilon rule)
    (t : ℝ≥0) {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index)
    (index : Index) (retainedSupport : Definition51ParticleSubset N)
    (hdisjoint :
      Disjoint retainedSupport (components.support index))
    (middleMultiplier : Definition51FullConfiguration d N → ℝ)
    (middleDependsOnRetained :
      Definition51FunctionDependsOnlyOn retainedSupport middleMultiplier) :
    Definition57OperatorsCommute
      (components.operator index)
      (definition57MultiplicationOperator middleMultiplier) := by
  apply definition57OperatorComposition_commutes_with
  · exact
      definition51ExtendedPartialFlowLinearOperator_commutesWithMultiplication_of_disjoint
        dynamics retainedSupport (components.support index) hdisjoint t
        (components.universallySummable index) middleMultiplier
        middleDependsOnRetained
  · exact definition57MultiplicationOperators_commute
      (components.localMultiplier index) middleMultiplier

/-! ## Localized common-carrier regrouping -/

/-- The localized partial-flow common-carrier algebra modeled on equation
(5.28).  Each list entry is a Definition-5.1 partial-flow factor
`S_j o 1_j`; the middle operator is the retained
interaction multiplier.  The conclusion keeps the exact order

`retained localized block o middle o discarded localized block`.

Molecule-prescribed flow realization, equation-(5.10) identification, and
every analytic witness remain explicit downstream obligations. -/
theorem definition510Equation528_localizedPartialDynamics_regrouping
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (dynamics : Definition51PartialDynamicsRealization d N epsilon rule)
    (t : ℝ≥0) {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index)
    (full retained discarded : List Index)
    (partition : full.Perm (retained ++ discarded))
    (pairwiseDisjoint : ∀ first ∈ full, ∀ second ∈ full,
      first ≠ second →
        Disjoint (components.support first) (components.support second))
    (twoOrderWitness : ∀ first ∈ full, ∀ second ∈ full,
      first ≠ second →
        Definition51PartialFlowTwoOrderWitness dynamics t
          (components.support first) (components.support second))
    (retainedSupport : Definition51ParticleSubset N)
    (middleMultiplier : Definition51FullConfiguration d N → ℝ)
    (middleDependsOnRetained :
      Definition51FunctionDependsOnlyOn retainedSupport middleMultiplier)
    (discardedDisjointRetained : ∀ index ∈ discarded,
      Disjoint retainedSupport (components.support index)) :
    (definition57ComposeOperators (components.operators full)).comp
        (definition57MultiplicationOperator middleMultiplier) =
      (definition57ComposeOperators
          (components.operators retained)).comp
        ((definition57MultiplicationOperator middleMultiplier).comp
          (definition57ComposeOperators
            (components.operators discarded))) := by
  apply definition57Equation528_ordered_regrouping
      (components.operators full)
      (components.operators retained)
      (components.operators discarded)
      (definition57MultiplicationOperator middleMultiplier)
  · simpa only [Definition51LocalizedPartialFlowComponentFamily.operators,
      List.map_append] using partition.map components.operator
  · intro firstOperator hfirst secondOperator hsecond
    rcases List.mem_map.mp hfirst with
      ⟨first, hfirstFull, rfl⟩
    rcases List.mem_map.mp hsecond with
      ⟨second, hsecondFull, rfl⟩
    by_cases heq : first = second
    · subst second
      rfl
    · exact definition51LocalizedPartialFlowComponentOperators_commute
        dynamics t components first second
        (pairwiseDisjoint first hfirstFull second hsecondFull heq)
        (twoOrderWitness first hfirstFull second hsecondFull heq)
  · intro operator hoperator
    rcases List.mem_map.mp hoperator with ⟨index, hindex, rfl⟩
    exact
      definition51LocalizedPartialFlowComponentOperator_commutesWithMultiplication
        dynamics t components index retainedSupport
        (discardedDisjointRetained index hindex) middleMultiplier
        middleDependsOnRetained

/-- Pointwise form of the localized equation-(5.28) regrouping. -/
theorem definition510Equation528_localizedPartialDynamics_regrouping_apply
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (dynamics : Definition51PartialDynamicsRealization d N epsilon rule)
    (t : ℝ≥0) {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index)
    (full retained discarded : List Index)
    (partition : full.Perm (retained ++ discarded))
    (pairwiseDisjoint : ∀ first ∈ full, ∀ second ∈ full,
      first ≠ second →
        Disjoint (components.support first) (components.support second))
    (twoOrderWitness : ∀ first ∈ full, ∀ second ∈ full,
      first ≠ second →
        Definition51PartialFlowTwoOrderWitness dynamics t
          (components.support first) (components.support second))
    (retainedSupport : Definition51ParticleSubset N)
    (middleMultiplier : Definition51FullConfiguration d N → ℝ)
    (middleDependsOnRetained :
      Definition51FunctionDependsOnlyOn retainedSupport middleMultiplier)
    (discardedDisjointRetained : ∀ index ∈ discarded,
      Disjoint retainedSupport (components.support index))
    (f : Definition57Function (Definition51FullConfiguration d N)) :
    definition57ComposeOperators (components.operators full)
        (definition57MultiplicationOperator middleMultiplier f) =
      definition57ComposeOperators (components.operators retained)
        (definition57MultiplicationOperator middleMultiplier
          (definition57ComposeOperators
            (components.operators discarded) f)) := by
  have hregroup :=
    definition510Equation528_localizedPartialDynamics_regrouping
      dynamics t components full retained discarded partition
      pairwiseDisjoint twoOrderWitness retainedSupport middleMultiplier
      middleDependsOnRetained discardedDisjointRetained
  exact congrArg
    (fun operator : Definition57LinearOperator
      (Definition51FullConfiguration d N) => operator f) hregroup

end

end Boltzmann.HardSphere
