module

public import Boltzmann.HardSphere.Section5SourcePieceOperatorComposition
public import Boltzmann.Molecule.AssociatedIntegralRootNonrootFubini

/-!
# Original nonroot integration of the actual source-piece operator product

The same output conull set from (5.92), chosen before all densities, is
pulled into the exact root/nonroot coordinates. Fubini yields ONE conull
root set before all densities. Original T2 fixes those roots and is removed
by its actual nonroot volume equivalence. The original epsilon prefactor
is retained. Real integrability is equivalent on these sections; no
integrability is inferred from a totalized integral equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceOperatorMarginal
open Classical Boltzmann.Molecule MeasureTheory
open Section5SourcePieceOperatorComposition
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The actual (5.92) product, after integrating exactly the original
nonroot variables, equals the whole unsigned operator with original T1
acting on its input. The epsilon factor is unchanged and T2 is eliminated
at the SAME root. ONE root conull set works for ALL real densities, with
a separate equivalence of their genuine real integrability domains.
The conclusion is AE in the root, not at every fixed root. -/
theorem ae_root_sourcePiece_unsigned_integral
    (sequence : Section15StructuralSequence parameters ell H)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (originalLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let source := equation588CandidateMoleculeData sequence
    ∀ᵐ root : MoleculeRootConfiguration d source ∂volume,
      ∀ density : Configuration d source.incidence.lineCount → ℝ,
        (Integrable (fun nonroot : MoleculeNonrootConfiguration d source =>
          equation592SourcePieceOperatorProduct sequence deleted labels originalLabels hd positive tau density
            (assembleMoleculeConfiguration labels (root, nonroot))) ↔
          Integrable (fun nonroot : MoleculeNonrootConfiguration d source =>
            equation592WholeUnsignedOperator sequence globalDeleted labels hd positive tau
              (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))
              (assembleMoleculeConfiguration labels (root, nonroot)))) ∧
        associatedIntegralEpsilonFactor d source epsilon *
          (∫ nonroot : MoleculeNonrootConfiguration d source,
            equation592SourcePieceOperatorProduct sequence deleted labels originalLabels hd positive tau density
              (assembleMoleculeConfiguration labels (root, nonroot))) =
          associatedIntegralEpsilonFactor d source epsilon *
            (∫ nonroot : MoleculeNonrootConfiguration d source,
              equation592WholeUnsignedOperator sequence globalDeleted labels hd positive tau
                (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))
                (assembleMoleculeConfiguration labels (root, nonroot))) := by
  let source := equation588CandidateMoleculeData sequence
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d source)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d source)) := Measure.pi.sigmaFinite _
  let chart := moleculeConfigurationSplitMeasurableEquiv d source labels
  have inversePreserving : MeasurePreserving chart.symm
      ((volume : Measure (MoleculeRootConfiguration d source)).prod
        (volume : Measure (MoleculeNonrootConfiguration d source)))
      (volume : Measure (Configuration d source.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d source labels).symm
  have allDensities := ae_equation592_sourcePiece_unsigned_operators sequence globalDeleted deleted
    labels originalLabels hd positive tau
  have productGood := inversePreserving.quasiMeasurePreserving.ae allDensities
  filter_upwards [Measure.ae_ae_of_ae_prod productGood] with root good
  intro density
  let whole := equation592WholeUnsignedOperator sequence globalDeleted labels hd positive tau
    (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))
  have sectionEq : (fun nonroot : MoleculeNonrootConfiguration d source =>
      equation592SourcePieceOperatorProduct sequence deleted labels originalLabels hd positive tau density
        (assembleMoleculeConfiguration labels (root, nonroot))) =ᵐ[volume]
      fun nonroot => whole (equation593FinalShear labels (tau.1 : ℝ)
        (assembleMoleculeConfiguration labels (root, nonroot))) := by
    filter_upwards [good] with nonroot equal
    have result := equal density
    change equation592SourcePieceOperatorProduct sequence deleted labels originalLabels hd positive tau density
        ((moleculeConfigurationSplitMeasurableEquiv d source labels).symm (root, nonroot)) =
      whole (equation593FinalShear labels (tau.1 : ℝ)
        ((moleculeConfigurationSplitMeasurableEquiv d source labels).symm (root, nonroot))) at result
    rw [moleculeConfigurationSplitMeasurableEquiv_symm_apply] at result
    exact result
  constructor
  · exact (integrable_congr sectionEq).trans
      (integrable_equation593FinalShear_fixedRoot_iff labels (tau.1 : ℝ) root whole)
  · exact congrArg (fun value => associatedIntegralEpsilonFactor d source epsilon * value)
      ((integral_congr_ae sectionEq).trans
        (integral_equation593FinalShear_fixedRoot labels (tau.1 : ℝ) root whole))

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceOperatorMarginal
