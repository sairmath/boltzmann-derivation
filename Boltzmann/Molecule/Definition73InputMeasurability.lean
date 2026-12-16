module

public import Boltzmann.Molecule.Definition73InputSignIsolation

/-!
# Definition 7.3 input measurability on the exact associated-variable carriers

The input in equation (7.8) is a function of all edge phases and atom times.
For a full molecule, Definition 7.3 integrates the same phase carrier because
`E_* = E`.  This file keeps those two facts separate:

* first, it bundles the four sign/value readings from the input-sign module as
  functions on the literal product `all edge phases x atom times` and proves
  their measurability;
* second, it transports those functions to the actual Definition 7.3 carrier
  `star edge phases x atom times` through the existing full-molecule carrier
  equivalence.

The four readings separate the literal printed-minus equation-(7.8) formula,
which has pointwise absolute-value factors, from its signed raw auxiliary
variant, and likewise separate the proof-compatible-plus raw and magnitude
formulas.
Fullness remains an explicit input to every paper-facing bundled function.
The proofs use only fixed-time phase measurability of `f^A`, measurability of
the exact initial-link factor, the genuine bottom-end/line/label reindexing,
and Borel measurability of the strict domain (7.5).

No canonical measure for the paper's atom-time coordinates is chosen here.
Every measure-level transport statement below is parameterized by an explicit
measure `mu_t` on the exact atom-time carrier and keeps that same measure on
both sides.  In particular, `mu_t` is not identified with the paper's
`dt_M`.  The module does not define the associated distributions, `Delta_n`,
or `I_M`, does not manufacture a time-domain volume or normalization scalar,
and does not claim any part of (7.7) or (7.10)--(7.15).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Classical
open scoped BigOperators ENNReal NNReal

noncomputable section

/-! ## The literal all-edge product carrier -/

/-- The direct product on which equation (7.8) is evaluated before replacing
all edge phases by the full molecule's actual `E_*` integration carrier. -/
abbrev Definition73AllEdgeAssociatedVariables (d : ℕ) (M : RawIncidence) :=
  Definition73AllEdgePhaseConfiguration d M × Definition73AtomTimes M

/-! ## Four measurable phase-product cores -/

/-- The printed-minus signed auxiliary core, before multiplication by the
strict-domain indicator.  It is not the literal equation-(7.8) core because
its `f^A` values are not inside pointwise absolute values. -/
private def definition73AllEdgeLiteralMinusRawPhaseProduct
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (_hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence) : ℝ :=
  initialLinks.value
      (definition73NormalizedBottomEndConfiguration
        wellFormed.lineEndWellFormed labels zEdges) *
    ∏ endEdge : data.incidence.BottomEnd,
      fA (definition73BottomEndStartTime lowestLayerPositive tau endEdge)
        (associatedInputQMLiteralEquation78Phase
          lowestLayerPositive tau zEdges endEdge)

/-- The signed printed-minus auxiliary core is measurable in the complete
edge-phase configuration, with no joint time measurability assumption on
`f^A`. -/
private theorem measurable_definition73AllEdgeLiteralMinusRawPhaseProduct
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Measurable (definition73AllEdgeLiteralMinusRawPhaseProduct hfull
      lowestLayerPositive labels tau fA initialLinks) := by
  apply (initialLinks.measurable_value.comp
    (measurable_definition73NormalizedBottomEndConfiguration
      wellFormed.lineEndWellFormed labels)).mul
  apply Finset.measurable_prod
  intro endEdge _
  exact (fA.measurable_phase _).comp
    (measurable_associatedInputQMLiteralEquation78Phase
      lowestLayerPositive tau endEdge)

/-- The proof-compatible-plus core with raw `f^A` values. -/
private def definition73AllEdgeProofPlusRawPhaseProduct
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (_hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence) : ℝ :=
  initialLinks.value
      (definition73NormalizedBottomEndConfiguration
        wellFormed.lineEndWellFormed labels zEdges) *
    ∏ endEdge : data.incidence.BottomEnd,
      fA (definition73BottomEndStartTime lowestLayerPositive tau endEdge)
        (associatedInputQMProofCompatiblePlusPhase
          lowestLayerPositive tau zEdges endEdge)

/-- The raw proof-compatible-plus core is measurable in all edge phases. -/
private theorem measurable_definition73AllEdgeProofPlusRawPhaseProduct
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Measurable (definition73AllEdgeProofPlusRawPhaseProduct hfull
      lowestLayerPositive labels tau fA initialLinks) := by
  apply (initialLinks.measurable_value.comp
    (measurable_definition73NormalizedBottomEndConfiguration
      wellFormed.lineEndWellFormed labels)).mul
  apply Finset.measurable_prod
  intro endEdge _
  exact (fA.measurable_phase _).comp
    (measurable_associatedInputQMProofCompatiblePlusPhase
      lowestLayerPositive tau endEdge)

/-- The literal equation-(7.8) core with its printed-minus spatial argument
and pointwise absolute density values. -/
private def definition73AllEdgeLiteralEquation78PhaseProduct
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (_hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence) : ℝ :=
  initialLinks.value
      (definition73NormalizedBottomEndConfiguration
        wellFormed.lineEndWellFormed labels zEdges) *
    ∏ endEdge : data.incidence.BottomEnd,
      |fA (definition73BottomEndStartTime lowestLayerPositive tau endEdge)
        (associatedInputQMLiteralEquation78Phase
          lowestLayerPositive tau zEdges endEdge)|

/-- The literal equation-(7.8) core is measurable in all edge phases. -/
private theorem measurable_definition73AllEdgeLiteralEquation78PhaseProduct
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Measurable (definition73AllEdgeLiteralEquation78PhaseProduct hfull
      lowestLayerPositive labels tau fA initialLinks) := by
  apply (initialLinks.measurable_value.comp
    (measurable_definition73NormalizedBottomEndConfiguration
      wellFormed.lineEndWellFormed labels)).mul
  apply Finset.measurable_prod
  intro endEdge _
  exact ((fA.measurable_phase _).comp
    (measurable_associatedInputQMLiteralEquation78Phase
      lowestLayerPositive tau endEdge)).abs

/-- The proof-compatible-plus core with separately named absolute density
values. -/
private def definition73AllEdgeProofPlusMagnitudePhaseProduct
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (_hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence) : ℝ :=
  initialLinks.value
      (definition73NormalizedBottomEndConfiguration
        wellFormed.lineEndWellFormed labels zEdges) *
    ∏ endEdge : data.incidence.BottomEnd,
      |fA (definition73BottomEndStartTime lowestLayerPositive tau endEdge)
        (associatedInputQMProofCompatiblePlusPhase
          lowestLayerPositive tau zEdges endEdge)|

/-- The proof-compatible-plus magnitude core is measurable in all edge
phases. -/
private theorem measurable_definition73AllEdgeProofPlusMagnitudePhaseProduct
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Measurable (definition73AllEdgeProofPlusMagnitudePhaseProduct hfull
      lowestLayerPositive labels tau fA initialLinks) := by
  apply (initialLinks.measurable_value.comp
    (measurable_definition73NormalizedBottomEndConfiguration
      wellFormed.lineEndWellFormed labels)).mul
  apply Finset.measurable_prod
  intro endEdge _
  exact ((fA.measurable_phase _).comp
    (measurable_associatedInputQMProofCompatiblePlusPhase
      lowestLayerPositive tau endEdge)).abs

/-! ## Four bundled functions on all edge phases times atom times -/

/-- The literal-minus, raw-value input bundled on the direct product carrier. -/
def definition73AllEdgeLiteralMinusRawInput
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Definition73AllEdgeAssociatedVariables d data.incidence → ℝ :=
  fun input ↦
    associatedInputQMLiteralMinusRaw hfull lowestLayerPositive labels tau fA
      initialLinks input.1 input.2

/-- The literal-minus raw bundled input is Borel measurable on the exact
product carrier. -/
theorem measurable_definition73AllEdgeLiteralMinusRawInput
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Measurable (definition73AllEdgeLiteralMinusRawInput hfull
      lowestLayerPositive labels tau fA initialLinks) := by
  unfold definition73AllEdgeLiteralMinusRawInput
    associatedInputQMLiteralMinusRaw
  apply Measurable.ite
  · exact (measurableSet_definition73AssociatedTimeDomain data.layers tau).preimage
      measurable_snd
  · exact (measurable_definition73AllEdgeLiteralMinusRawPhaseProduct hfull
      lowestLayerPositive labels tau fA initialLinks).comp measurable_fst
  · exact measurable_const

/-- The proof-compatible-plus, raw-value input bundled on the direct product
carrier. -/
def definition73AllEdgeProofPlusRawInput
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Definition73AllEdgeAssociatedVariables d data.incidence → ℝ :=
  fun input ↦
    associatedInputQMProofCompatiblePlus hfull lowestLayerPositive labels tau
      fA initialLinks input.1 input.2

/-- The proof-compatible-plus raw bundled input is Borel measurable. -/
theorem measurable_definition73AllEdgeProofPlusRawInput
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Measurable (definition73AllEdgeProofPlusRawInput hfull lowestLayerPositive
      labels tau fA initialLinks) := by
  unfold definition73AllEdgeProofPlusRawInput
    associatedInputQMProofCompatiblePlus
  apply Measurable.ite
  · exact (measurableSet_definition73AssociatedTimeDomain data.layers tau).preimage
      measurable_snd
  · exact (measurable_definition73AllEdgeProofPlusRawPhaseProduct hfull
      lowestLayerPositive labels tau fA initialLinks).comp measurable_fst
  · exact measurable_const

/-- The literal equation-(7.8) input bundled on the direct product carrier. -/
def definition73AllEdgeLiteralEquation78Input
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Definition73AllEdgeAssociatedVariables d data.incidence → ℝ :=
  fun input ↦
    associatedInputQMLiteralEquation78 hfull lowestLayerPositive labels
      tau fA initialLinks input.1 input.2

/-- The literal equation-(7.8) bundled input is Borel measurable. -/
theorem measurable_definition73AllEdgeLiteralEquation78Input
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Measurable (definition73AllEdgeLiteralEquation78Input hfull
      lowestLayerPositive labels tau fA initialLinks) := by
  unfold definition73AllEdgeLiteralEquation78Input
    associatedInputQMLiteralEquation78
  apply Measurable.ite
  · exact (measurableSet_definition73AssociatedTimeDomain data.layers tau).preimage
      measurable_snd
  · exact
      (measurable_definition73AllEdgeLiteralEquation78PhaseProduct hfull
        lowestLayerPositive labels tau fA initialLinks).comp measurable_fst
  · exact measurable_const

/-- The proof-compatible-plus magnitude input bundled on the direct product
carrier. -/
def definition73AllEdgeProofPlusMagnitudeInput
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Definition73AllEdgeAssociatedVariables d data.incidence → ℝ :=
  fun input ↦
    associatedInputQMProofCompatiblePlusMagnitude hfull lowestLayerPositive
      labels tau fA initialLinks input.1 input.2

/-- The proof-compatible-plus magnitude bundled input is Borel measurable. -/
theorem measurable_definition73AllEdgeProofPlusMagnitudeInput
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Measurable (definition73AllEdgeProofPlusMagnitudeInput hfull
      lowestLayerPositive labels tau fA initialLinks) := by
  unfold definition73AllEdgeProofPlusMagnitudeInput
    associatedInputQMProofCompatiblePlusMagnitude
  apply Measurable.ite
  · exact (measurableSet_definition73AssociatedTimeDomain data.layers tau).preimage
      measurable_snd
  · exact
      (measurable_definition73AllEdgeProofPlusMagnitudePhaseProduct hfull
        lowestLayerPositive labels tau fA initialLinks).comp measurable_fst
  · exact measurable_const

/-! ## Exact full-molecule carrier replacement -/

/-- For a full molecule, the actual integration variables `E_* x M` are
measurably equivalent to `E x M`.  The phase-coordinate map is the existing
carrier equivalence and the atom-time coordinate is literally unchanged. -/
def definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
    {d : ℕ} {data : MoleculeData} (hfull : data.IsFull) :
    Definition73AssociatedVariables d data.incidence ≃ᵐ
      Definition73AllEdgeAssociatedVariables d data.incidence :=
  MeasurableEquiv.prodCongr
    (definition73FullStarPhaseMeasurableEquiv hfull d)
    (MeasurableEquiv.refl (Definition73AtomTimes data.incidence))

/-- The full `E_* x M` to `E x M` coordinate replacement preserves the phase
volume product with any explicitly supplied measure on atom times.  This does
not choose or characterize the paper's time-integration measure. -/
theorem measurePreserving_definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
    {d : ℕ} {data : MoleculeData} (hfull : data.IsFull)
    (mu_t : Measure (Definition73AtomTimes data.incidence)) [SFinite mu_t] :
    MeasurePreserving
      (definition73FullAssociatedVariablesAllEdgeMeasurableEquiv hfull)
      ((volume : Measure
        (Definition73StarPhaseConfiguration d data.incidence)).prod mu_t)
      ((volume : Measure
        (Definition73AllEdgePhaseConfiguration d data.incidence)).prod mu_t) := by
  have hphase :=
    measurePreserving_definition73FullStarPhaseMeasurableEquiv hfull d
  rw [definition73StarPhaseConfiguration_volume_eq_pi] at hphase ⊢
  haveI : SigmaFinite
      (Measure.pi (fun _ : Definition73StarEdge data.incidence ↦
        (volume : Measure (Boltzmann.PhasePoint d)))) :=
    Measure.pi.sigmaFinite _
  exact MeasurePreserving.prod hphase (MeasurePreserving.id mu_t)

/-- Measurability pulls back through the genuine full-molecule carrier
equivalence. -/
theorem measurable_comp_definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
    {d : ℕ} {data : MoleculeData} (hfull : data.IsFull)
    {f : Definition73AllEdgeAssociatedVariables d data.incidence → ℝ}
    (hf : Measurable f) :
    Measurable (fun input : Definition73AssociatedVariables d data.incidence ↦
      f (definition73FullAssociatedVariablesAllEdgeMeasurableEquiv hfull
        input)) :=
  hf.comp
    (definition73FullAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable

/-- Integrability is equivalent across the exact full-molecule carrier
replacement. -/
theorem integrable_comp_definition73FullAssociatedVariablesAllEdgeMeasurableEquiv_iff
    {d : ℕ} {data : MoleculeData} (hfull : data.IsFull)
    (mu_t : Measure (Definition73AtomTimes data.incidence)) [SFinite mu_t]
    (f : Definition73AllEdgeAssociatedVariables d data.incidence → ℝ) :
    Integrable (fun input : Definition73AssociatedVariables d data.incidence ↦
      f (definition73FullAssociatedVariablesAllEdgeMeasurableEquiv hfull
        input))
        ((volume : Measure
          (Definition73StarPhaseConfiguration d data.incidence)).prod mu_t) ↔
      Integrable f
        ((volume : Measure
          (Definition73AllEdgePhaseConfiguration d data.incidence)).prod mu_t) := by
  simpa only [Function.comp_def] using
    (measurePreserving_definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
      hfull mu_t).integrable_comp_emb
        (definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
          hfull).measurableEmbedding (g := f)

/-- The totalized real integral is unchanged by the actual full-molecule
carrier replacement. -/
theorem integral_comp_definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
    {d : ℕ} {data : MoleculeData} (hfull : data.IsFull)
    (mu_t : Measure (Definition73AtomTimes data.incidence)) [SFinite mu_t]
    (f : Definition73AllEdgeAssociatedVariables d data.incidence → ℝ) :
    (∫ input : Definition73AssociatedVariables d data.incidence,
        f (definition73FullAssociatedVariablesAllEdgeMeasurableEquiv hfull
          input)
        ∂((volume : Measure
          (Definition73StarPhaseConfiguration d data.incidence)).prod mu_t)) =
      ∫ input : Definition73AllEdgeAssociatedVariables d data.incidence,
        f input
        ∂((volume : Measure
          (Definition73AllEdgePhaseConfiguration d data.incidence)).prod mu_t) := by
  exact
    (measurePreserving_definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
      hfull mu_t).integral_comp' f

/-- The extended nonnegative integral is likewise unchanged, with no
additional measurability premise on the integrand. -/
theorem lintegral_comp_definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
    {d : ℕ} {data : MoleculeData} (hfull : data.IsFull)
    (mu_t : Measure (Definition73AtomTimes data.incidence)) [SFinite mu_t]
    (f : Definition73AllEdgeAssociatedVariables d data.incidence → ℝ≥0∞) :
    (∫⁻ input : Definition73AssociatedVariables d data.incidence,
        f (definition73FullAssociatedVariablesAllEdgeMeasurableEquiv hfull
          input)
        ∂((volume : Measure
          (Definition73StarPhaseConfiguration d data.incidence)).prod mu_t)) =
      ∫⁻ input : Definition73AllEdgeAssociatedVariables d data.incidence,
        f input
        ∂((volume : Measure
          (Definition73AllEdgePhaseConfiguration d data.incidence)).prod mu_t) := by
  exact
    (measurePreserving_definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
      hfull mu_t).lintegral_comp_emb
        (definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
          hfull).measurableEmbedding f

/-! ## The four inputs on the actual Definition 7.3 carrier -/

/-- Pull the raw literal-minus input back to the actual `E_* x M` variables. -/
def definition73FullLiteralMinusRawInput
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Definition73AssociatedVariables d data.incidence → ℝ :=
  fun input ↦
    definition73AllEdgeLiteralMinusRawInput hfull lowestLayerPositive labels tau
      fA initialLinks
      (definition73FullAssociatedVariablesAllEdgeMeasurableEquiv hfull
        input)

/-- The raw literal-minus input is measurable on the actual Definition 7.3
integration carrier. -/
theorem measurable_definition73FullLiteralMinusRawInput
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Measurable (definition73FullLiteralMinusRawInput hfull lowestLayerPositive
      labels tau fA initialLinks) :=
  measurable_comp_definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
    hfull (measurable_definition73AllEdgeLiteralMinusRawInput hfull
      lowestLayerPositive labels tau fA initialLinks)

/-- Pull the raw proof-compatible-plus input back to the actual variables. -/
def definition73FullProofPlusRawInput
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Definition73AssociatedVariables d data.incidence → ℝ :=
  fun input ↦
    definition73AllEdgeProofPlusRawInput hfull lowestLayerPositive labels tau fA
      initialLinks
      (definition73FullAssociatedVariablesAllEdgeMeasurableEquiv hfull
        input)

/-- The raw proof-compatible-plus input is measurable on `E_* x M`. -/
theorem measurable_definition73FullProofPlusRawInput
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Measurable (definition73FullProofPlusRawInput hfull lowestLayerPositive
      labels tau fA initialLinks) :=
  measurable_comp_definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
    hfull (measurable_definition73AllEdgeProofPlusRawInput hfull
      lowestLayerPositive labels tau fA initialLinks)

/-- Pull the literal equation-(7.8) input back to the actual variables. -/
def definition73FullLiteralEquation78Input
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Definition73AssociatedVariables d data.incidence → ℝ :=
  fun input ↦
    definition73AllEdgeLiteralEquation78Input hfull lowestLayerPositive
      labels tau fA initialLinks
      (definition73FullAssociatedVariablesAllEdgeMeasurableEquiv hfull
        input)

/-- The literal equation-(7.8) input is measurable on `E_* x M`. -/
theorem measurable_definition73FullLiteralEquation78Input
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Measurable (definition73FullLiteralEquation78Input hfull
      lowestLayerPositive labels tau fA initialLinks) :=
  measurable_comp_definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
    hfull (measurable_definition73AllEdgeLiteralEquation78Input hfull
      lowestLayerPositive labels tau fA initialLinks)

/-- Pull the proof-compatible-plus magnitude input back to the actual
variables. -/
def definition73FullProofPlusMagnitudeInput
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Definition73AssociatedVariables d data.incidence → ℝ :=
  fun input ↦
    definition73AllEdgeProofPlusMagnitudeInput hfull lowestLayerPositive labels
      tau fA initialLinks
      (definition73FullAssociatedVariablesAllEdgeMeasurableEquiv hfull
        input)

/-- The proof-compatible-plus magnitude input is measurable on `E_* x M`. -/
theorem measurable_definition73FullProofPlusMagnitudeInput
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Measurable (definition73FullProofPlusMagnitudeInput hfull
      lowestLayerPositive labels tau fA initialLinks) :=
  measurable_comp_definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
    hfull (measurable_definition73AllEdgeProofPlusMagnitudeInput hfull
      lowestLayerPositive labels tau fA initialLinks)

end

end Boltzmann.Molecule
