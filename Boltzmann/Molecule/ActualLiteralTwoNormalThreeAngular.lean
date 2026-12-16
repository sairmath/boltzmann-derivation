module

public import Boltzmann.Molecule.ActualTwoNormalThreeAngular
public import Boltzmann.Molecule.ActualNormalThreeNormalization
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral

/-!
# Original literal input after two actual normal-three angular cuts

The two genuine successive co-singleton normal-O source laws retain the
complete original event and real-time zero extension. Both old-edge anchors
are chosen before the dimension, epsilon, literal input and event. The first
anchor is read after the second complete state restoration, not frozen.
Applying actual original/free normalization twice turns the two surface
scalars into the SAME remaining free-output epsilon factor.
This is a two-cut instance, not arbitrary-tree or full (9.66) coverage.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralTwoNormalThreeAngular

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalThreeAngularChart ActualTwoNormalThreeAngular
open ActualNormalThreeNormalization
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {source targetFirst targetSecond : MoleculeData}

private abbrev freeOutput {M N : MoleculeData} (deletion : ODeletion M N) : MoleculeData :=
  generalCutOutputData M deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) true

private abbrev normalThreeShape {M N : MoleculeData} (deletion : ODeletion M N) : Prop :=
  (generalCutOutputData M deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
      Finset.univ Finset.univ

/-- SAME once-chosen anchors, complete original literal event, and the actual
remaining free source inside both angular integrals. Original normalization
is replaced by the remaining factor using two proved geometric identities;
there is no supplied source equality, Q-measurability or normalization oracle. -/
theorem exists_literal_indicator_eq_two_complement_angular
    (first : ODeletion source targetFirst) :
    let A := freeOutput first
    ∀ (second : ODeletion A targetSecond),
    let B := freeOutput second
    ∀ (_ : normalThreeShape first)
    (_ : normalThreeShape second)
    (schedule : source.incidence.Definition73AtomLinearization)
    (_ : targetFirst.incidence.Definition73AtomLinearization)
    (_ : (A).incidence.Definition73AtomLinearization)
    (_ : targetSecond.incidence.Definition73AtomLinearization)
    (scheduleB : (B).incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (_ : targetFirst.incidence.Definition73AtomBranchPresentationFamily)
    (_ : (A).incidence.Definition73AtomBranchPresentationFamily)
    (_ : targetSecond.incidence.Definition73AtomBranchPresentationFamily)
    (pB : (B).incidence.Definition73AtomBranchPresentationFamily),
    ∃ oldFirst : (A).incidence.Edge, ∃ oldSecond : (B).incidence.Edge,
      ∀ (d : ℕ), 0 < d → ∀ (hfull : source.IsFull)
        (lowest : 1 ≤ source.layers.bounds.ellLo)
        (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
        (fA : ApproximateOneParticleDensity d) (epsilon : ℝ), 0 < epsilon →
        ∀ (initialLinks : AdmissibleInitialLinkFactor (d := d)
          first.sourceWellFormed labels epsilon)
        (event : Set (Definition73RealAssociatedVariables d source.incidence)),
        MeasurableSet event →
        let originalQ := event.indicator (fun input => ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input))
        let allEdgeQ := fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
          originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
        schedule.definition73FullRegularAssociatedLIntegral hfull
            first.sourceWellFormed.linePathWellFormed presentations epsilon originalQ =
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
            ∫⁻ thetaFirst, ∫⁻ thetaSecond, ∫⁻ state,
              flux second (d := d) oldSecond state thetaSecond *
                flux first (d := d) oldFirst (restore second (d := d) oldSecond epsilon state thetaSecond) thetaFirst *
                allEdgeQ (restore first (d := d) oldFirst epsilon
                  (restore second (d := d) oldSecond epsilon state thetaSecond) thetaFirst)
              ∂scheduleB.definition73ScheduledRegularJointMeasure pB epsilon
              ∂angularMeasure d ∂angularMeasure d := by
  intro A second B shapeFirst shapeSecond schedule targetScheduleFirst scheduleA
    targetScheduleSecond scheduleB presentations targetPresentationsFirst pA
    targetPresentationsSecond pB
  obtain ⟨oldFirst, oldSecond, angular⟩ := exists_lintegral_original_eq_two_angular
    first second shapeFirst shapeSecond schedule targetScheduleFirst scheduleA
    targetScheduleSecond scheduleB presentations targetPresentationsFirst pA
    targetPresentationsSecond pB
  refine ⟨oldFirst, oldSecond, ?_⟩
  intro d hd hfull lowest labels tau fA epsilon he initialLinks event hevent originalQ allEdgeQ
  let sourceChart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (d := d) hfull
  have originalMeasurable : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          hfull lowest labels tau fA initialLinks))).indicator hevent
  have allEdgeMeasurable : Measurable allEdgeQ :=
    originalMeasurable.comp sourceChart.symm.measurable
  have sourcePairing :
      (∫⁻ input, originalQ input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull
          first.sourceWellFormed.linePathWellFormed presentations epsilon) =
      ∫⁻ state, allEdgeQ state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge hfull
      first.sourceWellFormed.linePathWellFormed presentations epsilon,
      lintegral_map allEdgeMeasurable sourceChart.measurable]
    apply lintegral_congr
    intro input
    exact congrArg originalQ (sourceChart.symm_apply_apply input).symm
  have normalize :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
          (ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1))) =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) := by
    rw [← mul_assoc, ofReal_original_mul_surfaceScalar first shapeFirst d he,
      ofReal_original_mul_surfaceScalar second shapeSecond d he]
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
      (∫⁻ input, originalQ input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull
          first.sourceWellFormed.linePathWellFormed presentations epsilon) = _
  rw [sourcePairing, angular d hd epsilon he allEdgeQ allEdgeMeasurable,
    ← mul_assoc, normalize]

end
end Boltzmann.Molecule.ActualLiteralTwoNormalThreeAngular
