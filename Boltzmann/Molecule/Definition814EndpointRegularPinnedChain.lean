module

public import Boltzmann.Molecule.Definition814OriginalBondPinnedDisintegration
public import Boltzmann.Molecule.Definition73RegularContactKernel

/-!
# Actual regular-contact endpoint coupled to the original pinned chain

The endpoint measure is the existing regular radial-time/contact kernel,
not a vector-only proxy. Its conditional extension is constructed from the
genuine two-sided original-bond residual fiber at the selected output slot.
The copy kernel is proved Markov before taking its composition-product;
the existing contact kernel is proved s-finite. No zero fallback of kernel
composition and no extra independent root volume is used.

The exact graph measure retains the original contact time, BOTH ordered
outgoing phases, and every original bond. Its original contact marginal
is unchanged. The same arbitrary measurable joint test has the original
radial-time and single incoming-flux formula. At an actual incoming event,
the original Jacobian/flux cancellation gives unit mass and keeps arbitrary
literal time-window endpoints. This is local REGULAR contact, not the
unrestricted Delta, a global shared-state construction, or the identification
of a C outgoing branch with an external raw bottom phase.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.EndpointRegularPinnedChain

open Classical MeasureTheory ProbabilityTheory OriginalBondPinnedDisintegration
open scoped ENNReal

noncomputable section

variable {M : RawIncidence}
variable (segment : M.OvSegment) (d n : ℕ)
  (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
  (pivot : OriginalBond segment) (slot : Fin 2)

private theorem measurable_outputSlot :
    Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
      definition73PhasePairAtSlot output.2 slot) := by
  unfold definition73PhasePairAtSlot
  split_ifs <;> fun_prop

/-- The conditional kernel uses both genuine recursive residual branches
pinned at the actual original bond, not a newly defined diagonal fiber. -/
def endpointPinnedCopyKernel :
    Kernel ((ℝ × (PhasePoint d × PhasePoint d)) ×
      (ℝ × (PhasePoint d × PhasePoint d)))
      (OriginalBond segment → PhasePoint d) where
  toFun pair := pinnedOriginalBondCopyFiber segment d n lengthEq pivot
    (definition73PhasePairAtSlot pair.2.2 slot)
  measurable' := (measurable_pinnedOriginalBondCopyFiber segment d n lengthEq pivot).comp
    ((measurable_outputSlot d slot).comp measurable_snd)

/-- Exact deterministic value follows from the proved two-sided residual
normalization. It is not the definition of the copy kernel. -/
theorem endpointPinnedCopyKernel_eq_deterministic :
    endpointPinnedCopyKernel segment d n lengthEq pivot slot =
      Kernel.deterministic
        (fun pair : (ℝ × (PhasePoint d × PhasePoint d)) ×
          (ℝ × (PhasePoint d × PhasePoint d)) =>
            fun _ : OriginalBond segment => definition73PhasePairAtSlot pair.2.2 slot)
        (measurable_pi_iff.mpr fun _ =>
          (measurable_outputSlot d slot).comp measurable_snd) := by
  apply Kernel.ext
  intro pair
  exact pinnedOriginalBondCopyFiber_eq_dirac segment d n lengthEq pivot _

/-- Every actual conditional fiber has precisely mass one, including a
single-bond segment. This discharges the composition-product premise. -/
theorem isMarkovKernel_endpointPinnedCopyKernel :
    IsMarkovKernel (endpointPinnedCopyKernel segment d n lengthEq pivot slot) := by
  rw [endpointPinnedCopyKernel_eq_deterministic]
  infer_instance

/-- Retain time and both genuine endpoint outputs while adjoining the
actual original pinned chain; the endpoint's scalar radial measure remains. -/
def regularEndpointPinnedChainKernel (kind : AtomKind) :
    Kernel (ℝ × (PhasePoint d × PhasePoint d))
      ((ℝ × (PhasePoint d × PhasePoint d)) × (OriginalBond segment → PhasePoint d)) :=
  (definition73RegularContactKernel d kind).compProd
    (endpointPinnedCopyKernel segment d n lengthEq pivot slot)

/-- The SAME joint test is evaluated at the complete original copy tuple,
without factoring its dependence on the two endpoint outputs or time. -/
theorem lintegral_regularEndpointPinnedChainKernel (kind : AtomKind)
    (input : ℝ × (PhasePoint d × PhasePoint d))
    (Q : (ℝ × (PhasePoint d × PhasePoint d)) ×
      (OriginalBond segment → PhasePoint d) → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ pair, Q pair ∂regularEndpointPinnedChainKernel segment d n lengthEq pivot slot kind input) =
      ∫⁻ output, Q (output, fun _ => definition73PhasePairAtSlot output.2 slot)
        ∂definition73RegularContactKernel d kind input := by
  letI := isSFiniteKernel_definition73RegularContactKernel d kind
  letI := isMarkovKernel_endpointPinnedCopyKernel segment d n lengthEq pivot slot
  rw [regularEndpointPinnedChainKernel, Kernel.lintegral_compProd _ _ _ hQ]
  apply lintegral_congr
  intro output
  change (∫⁻ phases, Q (output, phases)
    ∂pinnedOriginalBondCopyFiber segment d n lengthEq pivot
      (definition73PhasePairAtSlot output.2 slot)) = _
  rw [pinnedOriginalBondCopyFiber_eq_dirac, lintegral_dirac]

/-- Equality of the entire local joint measure, not just its support.
The actual scalar/time contact law and its full ordered output are retained. -/
theorem regularEndpointPinnedChainKernel_eq_map (kind : AtomKind)
    (input : ℝ × (PhasePoint d × PhasePoint d)) :
    regularEndpointPinnedChainKernel segment d n lengthEq pivot slot kind input =
      (definition73RegularContactKernel d kind input).map
        (fun output => (output, fun _ : OriginalBond segment =>
          definition73PhasePairAtSlot output.2 slot)) := by
  have graphMeasurable : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
      (output, fun _ : OriginalBond segment => definition73PhasePairAtSlot output.2 slot)) :=
    measurable_id.prodMk (measurable_pi_iff.mpr fun _ => measurable_outputSlot d slot)
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_regularEndpointPinnedChainKernel segment d n lengthEq pivot slot kind input Q hQ,
    MeasureTheory.lintegral_map hQ graphMeasurable]

/-- Adjoining the real normalized original chain leaves the endpoint's
entire contact-time/two-output marginal unchanged, even on zero fibers. -/
theorem regularEndpointPinnedChainKernel_map_contact (kind : AtomKind)
    (input : ℝ × (PhasePoint d × PhasePoint d)) :
    (regularEndpointPinnedChainKernel segment d n lengthEq pivot slot kind input).map Prod.fst =
      definition73RegularContactKernel d kind input := by
  have graphMeasurable : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
      (output, fun _ : OriginalBond segment => definition73PhasePairAtSlot output.2 slot)) :=
    measurable_id.prodMk (measurable_pi_iff.mpr fun _ => measurable_outputSlot d slot)
  rw [regularEndpointPinnedChainKernel_eq_map,
    Measure.map_map measurable_fst graphMeasurable]
  exact Measure.map_id

/-- The original regular radial-time measure and its incoming flux occur
literally once; no radial Jacobian or epsilon-dependent factor is dropped. -/
theorem lintegral_regularEndpointPinnedChainKernel_radial (kind : AtomKind)
    (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    (Q : (ℝ × (PhasePoint d × PhasePoint d)) ×
      (OriginalBond segment → PhasePoint d) → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ pair, Q pair
      ∂regularEndpointPinnedChainKernel segment d n lengthEq pivot slot kind (epsilon, incoming)) =
      ∫⁻ time, definition73IncomingFlux epsilon (time, incoming) *
        Q ((time, definition73SerialOutput kind epsilon (time, incoming)),
          fun _ => definition73PhasePairAtSlot
            (definition73SerialOutput kind epsilon (time, incoming)) slot)
        ∂definition73RadialTimeMeasure
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) epsilon := by
  have graphMeasurable : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
      (output, fun _ : OriginalBond segment => definition73PhasePairAtSlot output.2 slot)) :=
    measurable_id.prodMk (measurable_pi_iff.mpr fun _ => measurable_outputSlot d slot)
  have testMeasurable : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
      Q (output, fun _ : OriginalBond segment => definition73PhasePairAtSlot output.2 slot)) :=
    hQ.comp graphMeasurable
  rw [lintegral_regularEndpointPinnedChainKernel segment d n lengthEq pivot slot kind _ Q hQ,
    lintegral_definition73RegularContactKernel kind epsilon incoming testMeasurable]
  apply lintegral_congr
  intro time
  exact lintegral_definition73FluxVectorKernel kind epsilon (time, incoming) _

/-- At an actual strict incoming event, the full local radial/flux/chain
measure has native unit normalization at the SAME time and ordered outputs. -/
theorem regularEndpointPinnedChainKernel_eq_dirac (kind : AtomKind)
    (incoming : PhasePoint d × PhasePoint d) {epsilon time : ℝ}
    (incomingAt : time ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (contact : ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ = epsilon) :
    regularEndpointPinnedChainKernel segment d n lengthEq pivot slot kind (epsilon, incoming) =
      Measure.dirac ((time, definition73SerialOutput kind epsilon (time, incoming)),
        fun _ : OriginalBond segment => definition73PhasePairAtSlot
          (definition73SerialOutput kind epsilon (time, incoming)) slot) := by
  rw [regularEndpointPinnedChainKernel_eq_map,
    definition73RegularContactKernel_eq_dirac kind incoming incomingAt contact]
  exact Measure.map_dirac' (measurable_id.prodMk
    (measurable_pi_iff.mpr fun _ => measurable_outputSlot d slot)) _

/-- Arbitrary literal time windows retain their endpoints; the test need
not be measurable after the actual event measure has been identified. -/
theorem setLIntegral_regularEndpointPinnedChainKernel (kind : AtomKind)
    (incoming : PhasePoint d × PhasePoint d) {epsilon time : ℝ}
    (incomingAt : time ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (contact : ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ = epsilon)
    (window : Set ℝ)
    (Q : (ℝ × (PhasePoint d × PhasePoint d)) ×
      (OriginalBond segment → PhasePoint d) → ℝ≥0∞) :
    (∫⁻ pair in (fun pair => pair.1.1) ⁻¹' window, Q pair
      ∂regularEndpointPinnedChainKernel segment d n lengthEq pivot slot kind (epsilon, incoming)) =
      window.indicator (fun actualTime =>
        Q ((actualTime, definition73SerialOutput kind epsilon (actualTime, incoming)),
          fun _ => definition73PhasePairAtSlot
            (definition73SerialOutput kind epsilon (actualTime, incoming)) slot)) time := by
  letI : Fintype (OriginalBond segment) := Fintype.ofFinite _
  letI : MeasurableSingletonClass (OriginalBond segment → PhasePoint d) := inferInstance
  rw [regularEndpointPinnedChainKernel_eq_dirac segment d n lengthEq pivot slot kind
    incoming incomingAt contact]
  rw [setLIntegral_dirac Q ((fun pair => pair.1.1) ⁻¹' window)]
  by_cases member : time ∈ window <;> simp [member]

end
end Boltzmann.Molecule.RawIncidence.OvSegment.EndpointRegularPinnedChain
