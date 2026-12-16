module

public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationQualification
public import Boltzmann.Molecule.Definition73Equation78PlusIntegral
public import Boltzmann.Molecule.Definition73Equation78PlusInitialWeight
public import Boltzmann.Molecule.Definition73PhysicalLabeledReductionIntegral
public import Boltzmann.Molecule.InitialGainWeight

/-!
# The actual positive truncation whole with its corrected physical weight

The original full regular PLUS functional is read on the SAME appended
whole physical source. Its lowest layer is one, so the original bottom
clock origin vanishes. Every individual line still has its actual birth
time. The existing bottom-event law and physical initial-volume law
identify the integral with the original corrected absolute Q input.

The original first-piece gain is multiplied exactly once. This is the
target weighted-source identification for the all-predecessor truncation
consumer; it does not identify a chosen predecessor with an integral law
or assert the Proposition 6.3 rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualPositiveLayerTruncationIntegralSource
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualMeasurableLayerApproximation Section5InitialGainFullSourcePaperSum
open Section6ActualPositiveLayerTruncationSplice
open Section6ActualPositiveLayerTruncationQualification
open Section6ActualTruncationPreviousCorrelationSource
open scoped NNReal ENNReal BigOperators
noncomputable section

attribute [local instance 100] Fintype.ofFinite

theorem fullPLUS_eq_physicalInput
    {d : ℕ} (hd : 2 ≤ d) {data : MoleculeData} (wellFormed : data.WellFormed)
    (full : data.IsFull) (lower : data.layers.bounds.ellLo = 1)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (links : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : data.incidence.Definition73AtomLinearization) :
    schedule.definition73FullRegularAssociatedLIntegral full wellFormed.linePathWellFormed
      presentations epsilon (fun input => ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput full lower.symm.le labels tau fA links) input)) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ initial in definition73PhysicalLabeledReductionTimeSet data epsilon tau labels
            (definition73RealAssociatedTimeDomain data.layers tau),
          ENNReal.ofReal (absoluteAssociatedInputQ lower.symm.le labels tau fA links initial) := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let chart : Configuration d data.incidence.lineCount ≃ᵐ
      Definition73BottomEndPhaseConfiguration d data.incidence :=
    (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      wellFormed.lineEndWellFormed labels d).symm.trans
        (definition73BottomClockOriginMeasurableEquiv origin)
  have preserving : MeasurePreserving chart volume volume :=
    measurePreserving_definition73PhysicalInitialBottom wellFormed.lineEndWellFormed labels origin
  have actual := wellFormed.definition73PhysicalLabeledReductionTimeSet_ae_eq_bottom_preimage
    hd lower.symm.le labels presentations tau positive
    (definition73RealAssociatedTimeDomain data.layers tau) (fun _ member => member) schedule
  have regular := preserving.quasiMeasurePreserving.ae
    (wellFormed.definition73AssociatedReductionTimeBottomSet_ae_eq_regularTimeExtension
      hd lower.symm.le labels presentations tau positive
      (definition73RealAssociatedTimeDomain data.layers tau) (fun _ member => member) schedule)
  have event : definition73PhysicalLabeledReductionTimeSet (d := d) data epsilon tau labels
      (definition73RealAssociatedTimeDomain data.layers tau) =ᵐ[volume]
      chart ⁻¹' definition73RegularTimeExtensionBottomSet presentations epsilon
        (definition73RealAssociatedTimeDomain data.layers tau) := by
    filter_upwards [actual, regular] with initial original regularEq
    exact original.trans regularEq
  have weight (initial : Configuration d data.incidence.lineCount) :
      definition73Equation78PlusBottomWeight lower.symm.le labels tau fA links (chart initial) =
        absoluteAssociatedInputQ lower.symm.le labels tau fA links initial :=
    definition73Equation78Plus_initialWeight_eq_absoluteAssociatedInputQ lower positive
      labels tau fA links initial
  have bottomVolume :
      (letI : Fintype data.incidence.BottomEnd := Fintype.ofFinite data.incidence.BottomEnd
       (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))) =
        (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) := by
    have same : Fintype.ofFinite data.incidence.BottomEnd =
        Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
    exact congrArg (fun enumeration : Fintype data.incidence.BottomEnd =>
      (show Measure (Definition73BottomEndPhaseConfiguration d data.incidence) from
        @volume (Definition73BottomEndPhaseConfiguration d data.incidence)
          (@MeasureSpace.pi data.incidence.BottomEnd enumeration (fun _ => PhasePoint d)
            (fun _ => inferInstance)))) same
  rw [schedule.definition73FullRegularAssociatedLIntegral_equation78Plus full lower.symm.le,
    bottomVolume]
  congr 1
  calc
    _ = ∫⁻ initial in chart ⁻¹' definition73RegularTimeExtensionBottomSet presentations epsilon
          (definition73RealAssociatedTimeDomain data.layers tau),
        ENNReal.ofReal (definition73Equation78PlusBottomWeight lower.symm.le labels
          tau fA links (chart initial)) :=
      (preserving.setLIntegral_comp_preimage_emb chart.measurableEmbedding _ _).symm
    _ = ∫⁻ initial in chart ⁻¹' definition73RegularTimeExtensionBottomSet presentations epsilon
          (definition73RealAssociatedTimeDomain data.layers tau),
        ENNReal.ofReal (absoluteAssociatedInputQ lower.symm.le labels tau fA links initial) :=
      lintegral_congr (fun initial => congrArg ENNReal.ofReal (weight initial))
    _ = _ := setLIntegral_congr event.symm

/-- The complete actual appended whole retains the approved PLUS input,
all physical birth phases and exactly its original transported first gain.
No input-weight law, phase matching or quantitative bound is assumed. -/
theorem actualPositiveLayerTruncation_fullPLUS_eq_physicalInput
    {d s : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (i : PositiveCumulantLayerIndex parameters.L) (nextBound : i.1 + 1 ≤ parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (topFull : M.molecule.data.IsFull)
    (topClause : MoleculeData.Definition320TruncationTopClause
      (parameters.fParameters (nextIndex i nextBound)) M.molecule.data M.molecule.wellFormed)
    (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) :
    let decorated := actualPositiveLayerTruncationDecorated nextBound M roots H source
    let whole := decorated.molecule
    let qualification := actualPositiveLayerTruncation_exactRepresentative
      nextBound two M roots topFull topClause H source
    let full : whole.data.IsFull := qualification.2.2.1
    let lower : whole.data.layers.bounds.ellLo = 1 := qualification.1.1
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let labels : NormalizedLineLabeling whole.data.incidence := Identity.equivFin
    ∀ (boundary : whole.data.incidence.Link → InitialLinkBoundaryConvention),
      let links := AdmissibleInitialLinkFactor.ofBoundary whole.wellFormed labels
        parameters.epsilon boundary
      let presentations := whole.wellFormed.definition73AtomBranchPresentationFamily
      let schedule := whole.wellFormed.parentAcyclic.definition73AtomLinearization
      ENNReal.ofReal (decorated.gain.factor d parameters.epsilon) *
          schedule.definition73FullRegularAssociatedLIntegral full whole.wellFormed.linePathWellFormed
            presentations parameters.epsilon (fun input => ENNReal.ofReal
              (definition73RealTimeZeroExtension
                (definition73FullProofPlusMagnitudeInput full lower.symm.le labels
                  parameters.tau fA links) input)) =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d whole.data.incidence parameters.epsilon) *
          ∫⁻ initial in definition73PhysicalLabeledReductionTimeSet whole.data parameters.epsilon
              parameters.tau labels (definition73RealAssociatedTimeDomain whole.data.layers parameters.tau),
            ENNReal.ofReal |decorated.gain.associatedInputQ lower.symm.le labels parameters.tau fA links initial| := by
  dsimp only
  let decorated := actualPositiveLayerTruncationDecorated nextBound M roots H source
  let whole := decorated.molecule
  let qualification := actualPositiveLayerTruncation_exactRepresentative
    nextBound two M roots topFull topClause H source
  let full : whole.data.IsFull := qualification.2.2.1
  let lower : whole.data.layers.bounds.ellLo = 1 := qualification.1.1
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let labels : NormalizedLineLabeling whole.data.incidence := Identity.equivFin
  intro boundary
  let links := AdmissibleInitialLinkFactor.ofBoundary (d := d)
    whole.wellFormed labels parameters.epsilon boundary
  let presentations := whole.wellFormed.definition73AtomBranchPresentationFamily
  let schedule := whole.wellFormed.parentAcyclic.definition73AtomLinearization
  have original := fullPLUS_eq_physicalInput hd whole.wellFormed full lower
    parameters.epsilon_positive labels parameters.tau fA links presentations schedule
  have mass :
      (∫⁻ initial in definition73PhysicalLabeledReductionTimeSet whole.data parameters.epsilon
          parameters.tau labels (definition73RealAssociatedTimeDomain whole.data.layers parameters.tau),
        ENNReal.ofReal |decorated.gain.associatedInputQ lower.symm.le labels parameters.tau fA links initial|) =
        ENNReal.ofReal (decorated.gain.factor d parameters.epsilon) *
          ∫⁻ initial in definition73PhysicalLabeledReductionTimeSet whole.data parameters.epsilon
              parameters.tau labels (definition73RealAssociatedTimeDomain whole.data.layers parameters.tau),
            ENNReal.ofReal (absoluteAssociatedInputQ lower.symm.le labels parameters.tau fA links initial) := by
    calc
      _ = ∫⁻ initial in definition73PhysicalLabeledReductionTimeSet whole.data parameters.epsilon
            parameters.tau labels (definition73RealAssociatedTimeDomain whole.data.layers parameters.tau),
          ENNReal.ofReal (decorated.gain.factor d parameters.epsilon) *
            ENNReal.ofReal (absoluteAssociatedInputQ lower.symm.le labels parameters.tau fA links initial) := by
        apply lintegral_congr
        intro initial
        change ENNReal.ofReal |decorated.gain.factor d parameters.epsilon *
            associatedInputQ lower.symm.le labels parameters.tau fA links initial| = _
        rw [abs_mul, abs_of_pos (decorated.gain.factor_pos d parameters.epsilon_positive),
          ENNReal.ofReal_mul (decorated.gain.factor_pos d parameters.epsilon_positive).le]
        rfl
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  change ENNReal.ofReal (decorated.gain.factor d parameters.epsilon) * _ = _
  rw [original]
  exact (mul_left_comm _ _ _).trans
    (congrArg (fun value => ENNReal.ofReal
      (definition73AssociatedEpsilonFactor d whole.data.incidence parameters.epsilon) * value) mass.symm)

end
end Boltzmann.Estimates.Section6ActualPositiveLayerTruncationIntegralSource
