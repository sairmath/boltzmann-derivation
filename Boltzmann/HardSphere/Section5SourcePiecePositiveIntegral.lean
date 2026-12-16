module

public import Boltzmann.HardSphere.Section5SourcePieceUnsignedQIntegral
public import Boltzmann.HardSphere.Section5StructuralSpliceNonrootMeasure

/-!
# Original positive piece-product integral and the actual whole Q integral

This combines the actual ordered operators, original birth/H0/link input,
original piece nonroot product volume and epsilon powers. The only
coordinate map is the genuine structural nonroot bijection, with its
literal line readback retained. A single root conull set is chosen before
all density and boundary choices. Nonnegative integrals may be infinite;
no real-integral totalization or supplied convergence premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePiecePositiveIntegral
open Classical Boltzmann.Molecule MeasureTheory
open Section5SourcePieceOperatorComposition Section5SourcePieceUnsignedQIntegral Section5SpliceMeasure
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The literal piece-product nonroot integral of the actual ordered
unsigned operators equals the whole original unsigned absolute-Q integral,
with every original epsilon power. The real coordinate bijection preserves
its actual line owners and Lebesgue volume. ONE root conull set works
before all fA and boundary choices, including infinite positive integrals.
This supplies the per-sequence input/operator/measure step of (5.88),
also for structural error terminals; the outer class sums remain separate. -/
theorem sourcePiece_original_positive_integral
    (sequence : Section15StructuralSequence parameters ell H)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (originalLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let source := equation588CandidateMoleculeData sequence
    ∃ coordinates : (∀ piece : PositiveCumulantLayerIndex ell.1,
        NonrootLine (sequence.pieces piece).1.data.layers → PhasePoint d) ≃ᵐ
        MoleculeNonrootConfiguration d source,
      (∀ z piece (line : NonrootLine (sequence.pieces piece).1.data.layers),
        ∃ target : NonrootLine source.layers,
          target.1 = equation588PieceLineToCandidateRaw sequence piece line.1 ∧
          coordinates z target = z piece line) ∧
      MeasurePreserving coordinates ∧
      associatedIntegralEpsilonFactor d source epsilon =
        (∏ piece : PositiveCumulantLayerIndex ell.1,
          associatedIntegralEpsilonFactor d (sequence.pieces piece).1.data epsilon) ∧
      ∀ᵐ root : MoleculeRootConfiguration d source ∂volume,
        ∀ (fA : ApproximateOneParticleDensity d)
          (boundary : source.incidence.Link → InitialLinkBoundaryConvention),
        let input := sourcePieceUnsignedBirthInput sequence labels tau epsilon fA boundary
        let absoluteQ := absoluteAssociatedInputQ (data := source) (by exact Nat.le_refl 1) labels tau fA
          (AdmissibleInitialLinkFactor.ofBoundary (equation588CandidateMoleculeData_wellFormed sequence)
            labels epsilon boundary)
        (∏ piece : PositiveCumulantLayerIndex ell.1,
          ENNReal.ofReal (associatedIntegralEpsilonFactor d (sequence.pieces piece).1.data epsilon)) *
          (∫⁻ z, ENNReal.ofReal
            (equation592SourcePieceOperatorProduct sequence deleted labels originalLabels hd positive tau input
              (assembleMoleculeConfiguration labels (root, coordinates z)))) =
          ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) *
            (∫⁻ nonroot : MoleculeNonrootConfiguration d source, ENNReal.ofReal
              (equation592WholeUnsignedOperator sequence globalDeleted labels hd positive tau absoluteQ
                (assembleMoleculeConfiguration labels (root, nonroot)))) := by
  let source := equation588CandidateMoleculeData sequence
  obtain ⟨coordinates, owners, preserving, factor, shear⟩ :=
    structuralSplice_nonrootVolume_epsilon_and_finalShear sequence d epsilon positive
  refine ⟨coordinates, owners, preserving, factor, ?_⟩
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
  intro fA boundary
  let input := sourcePieceUnsignedBirthInput sequence labels tau epsilon fA boundary
  let absoluteQ := absoluteAssociatedInputQ (data := source) (by exact Nat.le_refl 1) labels tau fA
    (AdmissibleInitialLinkFactor.ofBoundary (equation588CandidateMoleculeData_wellFormed sequence)
      labels epsilon boundary)
  let whole := equation592WholeUnsignedOperator sequence globalDeleted labels hd positive tau absoluteQ
  have inputEq : (fun initial => input (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial)) =
      absoluteQ := by
    funext initial
    exact sourcePieceUnsignedBirthInput_comp_initialShear sequence labels tau positive fA boundary initial
  have sectionEq : (fun nonroot : MoleculeNonrootConfiguration d source => ENNReal.ofReal
      (equation592SourcePieceOperatorProduct sequence deleted labels originalLabels hd positive tau input
        (assembleMoleculeConfiguration labels (root, nonroot)))) =ᵐ[volume]
      fun nonroot => ENNReal.ofReal (whole (equation593FinalShear labels (tau.1 : ℝ)
        (assembleMoleculeConfiguration labels (root, nonroot)))) := by
    filter_upwards [good] with nonroot equal
    have result := equal input
    rw [inputEq] at result
    change equation592SourcePieceOperatorProduct sequence deleted labels originalLabels hd positive tau input
        ((moleculeConfigurationSplitMeasurableEquiv d source labels).symm (root, nonroot)) =
      whole (equation593FinalShear labels (tau.1 : ℝ)
        ((moleculeConfigurationSplitMeasurableEquiv d source labels).symm (root, nonroot))) at result
    rw [moleculeConfigurationSplitMeasurableEquiv_symm_apply] at result
    exact congrArg ENNReal.ofReal result
  have pulled := preserving.quasiMeasurePreserving.ae sectionEq
  have integralEq := lintegral_congr_ae pulled
  have weighted := congrArg (fun value =>
    (∏ piece : PositiveCumulantLayerIndex ell.1,
      ENNReal.ofReal (associatedIntegralEpsilonFactor d (sequence.pieces piece).1.data epsilon)) * value) integralEq
  exact weighted.trans (shear labels (tau.1 : ℝ) root (fun output => ENNReal.ofReal (whole output)))

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePiecePositiveIntegral
