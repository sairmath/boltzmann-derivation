module

public import Boltzmann.Molecule.ActualPartialDeletionLiteralInput
public import Boltzmann.Molecule.ActualTerminalLiteralIntegral
public import Boltzmann.Molecule.OriginalSplittingIntegralSemantics

/-!
# The actual literal input through partial deletion, splitting and cutting

Definition 8.10 and Proposition 8.18, printed pp.70--74, and the branch
reduction in (9.52). The EXISTING finite ODeletionPrefix may stop with O atoms
remaining. Its actual recursive literal-input theorem supplies the initial
inequality, including original labels, link choices, signed clock domains
and the unchanged epsilon scalar. Target fullness is derived.

The SAME target literal observable is split by the actual measurable
classifier and evaluated against each branch's actual terminal positive
joint distribution. All complete components, including isolated empty
edges, and mixed C/O cut trees are kept. There is no per-step source-law,
target-all-C, L1, boundary-alignment or event-descent hypothesis.

Splitting here occurs after the deletion prefix. An arbitrary source event
depending on a removed clock is not dropped or asserted to descend.
Native terminal-kernel identification and the complete algorithm's operation
sequence still have to be supplied for full P8.18; no parent closure is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletionPrefix

open Classical MeasureTheory Set
open ActualProfileCutTree ActualTerminalDistributionRealization
open ActualTerminalLiteralIntegral
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- The exact original literal input is bounded by the sum of the actual
terminal distributions after ANY actual partial O-deletion prefix and target splitting.
Each subcase may choose a different mixed C/O tree. No target-C, complete
deletion, source identity, event descent or branch-integral premise is used. -/
theorem literalRegularAssociatedLIntegral_le_sum_terminalDistribution
    (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      trace.source_wellFormed labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (vectorProfiles : target.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : target.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (splitting : RawIncidence.Splitting
      (Definition73RealAssociatedVariables d target.incidence))
    (measurableClassifier : Measurable splitting.subCase)
    (trees : Fin splitting.numCases → CutTree target trace.target_wellFormed) :
    let targetLowest : 1 ≤ target.layers.bounds.ellLo :=
      by simpa only [← trace.bounds_eq] using lowest
    let targetLabels := trace.transportNormalizedLineLabeling labels
    let targetLinks :=
      trace.definition73TransportAdmissibleInitialLinkFactor labels epsilon initialLinks
    let targetQ := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input (trace.target_isFull hfull)
        targetLowest targetLabels tau fA targetLinks) input)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon
        (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input)) ≤
      ∑ j : Fin splitting.numCases, ∫⁻ joint,
        {input | splitting.Part j input}.indicator targetQ joint.1
          ∂terminalDistributionMeasure (trees j) targetSchedule targetPresentations hd hepsilon
            vectorProfiles radialProfiles vectorNonnegative radialNonnegative
            vectorCompact radialCompact vectorMass radialMass := by
  intro targetLowest targetLabels targetLinks targetQ
  let cells : Fin splitting.numCases →
      Set (Definition73RealAssociatedVariables d target.incidence) :=
    fun j => {input | splitting.Part j input}
  have measurableCells (j : Fin splitting.numCases) : MeasurableSet (cells j) :=
    OriginalSplittingIntegralSemantics.measurableSet_part splitting measurableClassifier j
  have disjointCells : ((Finset.univ : Finset (Fin splitting.numCases)) :
      Set (Fin splitting.numCases)).PairwiseDisjoint cells := by
    intro i _ j _ different
    exact Set.disjoint_left.mpr fun input hi hj =>
      different (splitting.part_unique input hi hj)
  have cover : Function.support targetQ ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin splitting.numCases)), cells j := by
    intro input _
    exact Set.mem_iUnion.mpr ⟨splitting.subCase input,
      Set.mem_iUnion.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have measurableTarget : Measurable targetQ :=
    ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input (trace.target_isFull hfull)
          targetLowest targetLabels tau fA targetLinks))
  calc
    _ ≤ targetSchedule.definition73FullRegularAssociatedLIntegral
        (trace.target_isFull hfull) trace.target_wellFormed.linePathWellFormed
        targetPresentations epsilon targetQ :=
      trace.definition73FullRegularAssociatedLIntegral_literalEquation78_le
        hfull lowest labels tau fA epsilon initialLinks sourceSchedule targetSchedule
        sourcePresentations targetPresentations
    _ = ∑ j : Fin splitting.numCases,
        targetSchedule.definition73FullRegularAssociatedLIntegral
          (trace.target_isFull hfull) trace.target_wellFormed.linePathWellFormed
          targetPresentations epsilon ((cells j).indicator targetQ) :=
      targetSchedule.definition73FullRegularAssociatedLIntegral_eq_sum_indicator
        (trace.target_isFull hfull) trace.target_wellFormed.linePathWellFormed
        targetPresentations epsilon Finset.univ cells
        (fun j _ => measurableCells j) disjointCells measurableTarget cover
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact fullRegularAssociatedLIntegral_literal_indicator_eq_terminal
        (trees j) targetSchedule targetPresentations hd hepsilon vectorProfiles radialProfiles
        vectorNonnegative radialNonnegative vectorCompact radialCompact vectorMass radialMass
        (trace.target_isFull hfull) targetLowest targetLabels tau fA targetLinks
        (cells j) (measurableCells j)

end

end Boltzmann.Molecule.ODeletionPrefix
