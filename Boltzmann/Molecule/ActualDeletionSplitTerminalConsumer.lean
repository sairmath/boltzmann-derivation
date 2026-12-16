module

public import Boltzmann.Molecule.ActualTerminalLiteralIntegral
public import Boltzmann.Molecule.Definition73ODeletionLiteralIntegral
public import Boltzmann.Molecule.OriginalSplittingIntegralSemantics

/-!
# One actual O-deletion followed by branch-dependent complete cut trees

Definition 8.10 and the proof of Proposition 8.18, printed pp.70--74;
the branch reduction used in (9.52), p.85. Delete the chosen actual O-atom,
split the target's literal observable by the existing measurable classifier,
then choose an actual complete CutTree independently for each subcase.

The existing deletion theorem supplies the actual target labels, initial
links, printed minus shifts, whole strict time domain and unchanged epsilon
factor. Target fullness is derived; target all-C and complete O-deletion are
NOT assumed. The terminal positive joint measure comes from the actual
ordered profile limit, not an assumed branch source or observable law.

This uses lower integrals, retaining infinite values, all fixed labels,
signed clocks and empty terminal components. Splitting is AFTER the actual
deletion: no arbitrary event involving the deleted clock is discarded or
claimed to descend. There is no indicator-profile convergence argument.
The result is a concrete bounded operation consumer, not arbitrary deletion
traces, canonical terminal-kernel identification or full P8.18 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Classical MeasureTheory Set
open ActualProfileCutTree ActualTerminalDistributionRealization
open ActualTerminalLiteralIntegral
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- The exact original literal input is bounded by the sum of the actual
terminal distributions after ONE chosen O-deletion and target splitting.
Each subcase may choose a different mixed C/O tree. No target-C, complete
deletion, source identity, event descent or branch-integral premise is used. -/
theorem literalRegularAssociatedLIntegral_le_sum_terminalDistribution
    (deletion : ODeletion source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      deletion.sourceWellFormed labels epsilon)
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
    (trees : Fin splitting.numCases → CutTree target deletion.targetWellFormed) :
    let targetLowest : 1 ≤ target.layers.bounds.ellLo :=
      by simpa only [← deletion.bounds_eq] using lowest
    let targetLabels := deletion.definition73TransportNormalizedLineLabeling labels
    let targetLinks :=
      deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon initialLinks
    let targetQ := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input (deletion.target_isFull hfull)
        targetLowest targetLabels tau fA targetLinks) input)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        deletion.sourceWellFormed.linePathWellFormed sourcePresentations epsilon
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
        (measurable_definition73FullLiteralEquation78Input (deletion.target_isFull hfull)
          targetLowest targetLabels tau fA targetLinks))
  calc
    _ ≤ targetSchedule.definition73FullRegularAssociatedLIntegral
        (deletion.target_isFull hfull) deletion.targetWellFormed.linePathWellFormed
        targetPresentations epsilon targetQ :=
      deletion.definition73FullRegularAssociatedLIntegral_literalEquation78_le
        hfull lowest labels tau fA epsilon initialLinks sourceSchedule targetSchedule
        sourcePresentations targetPresentations
    _ = ∑ j : Fin splitting.numCases,
        targetSchedule.definition73FullRegularAssociatedLIntegral
          (deletion.target_isFull hfull) deletion.targetWellFormed.linePathWellFormed
          targetPresentations epsilon ((cells j).indicator targetQ) :=
      targetSchedule.definition73FullRegularAssociatedLIntegral_eq_sum_indicator
        (deletion.target_isFull hfull) deletion.targetWellFormed.linePathWellFormed
        targetPresentations epsilon Finset.univ cells
        (fun j _ => measurableCells j) disjointCells measurableTarget cover
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact fullRegularAssociatedLIntegral_literal_indicator_eq_terminal
        (trees j) targetSchedule targetPresentations hd hepsilon vectorProfiles radialProfiles
        vectorNonnegative radialNonnegative vectorCompact radialCompact vectorMass radialMass
        (deletion.target_isFull hfull) targetLowest targetLabels tau fA targetLinks
        (cells j) (measurableCells j)

end

end Boltzmann.Molecule.ODeletion
