module

public import Boltzmann.Molecule.Definition73Equation78PlusInput
public import Boltzmann.Molecule.InitialGainWeight

/-!
# Pointwise compatibility of the original PLUS magnitude with literal backends

The physical density, clock width, original links and full PLUS scalar are
unchanged. A measurable auxiliary density evaluates the literal-minus
reading at x-t*v by adding t*v twice. This is an exact pointwise equality
with the original PLUS reading x+t*v, including every absolute density
factor and the strict original clock domain. It permits reuse of proved
literal support backends only through this explicit compatibility theorem.

The corrected initial-gain scalar is multiplied once on both sides. No
AE assertion is moved to a fixed-root or fixed-normal fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92PlusMagnitudeCompatibility

open Classical MeasureTheory Boltzmann.Molecule

/-- Auxiliary representation for literal backends, not a replacement of
the original physical density used by the PLUS scalar. -/
def literalDensityForPlus {d : ℕ} (fA : ApproximateOneParticleDensity d) :
    ApproximateOneParticleDensity d where
  toFun := fun time point => fA time
    ((point.1 + (time : ℝ) • point.2) + (time : ℝ) • point.2, point.2)
  measurable_phase := fun time => (fA.measurable_phase time).comp (by fun_prop)

/-- The minus spatial reading of the auxiliary density is EXACTLY the
original PLUS spatial reading, at the same named original bottom end. -/
theorem literalDensity_phase_eq_plus
    {d : ℕ} {data : MoleculeData}
    (lowest : 1 ≤ data.layers.bounds.ellLo) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (phases : Definition73AllEdgePhaseConfiguration d data.incidence)
    (endEdge : data.incidence.BottomEnd) :
    literalDensityForPlus fA (definition73BottomEndStartTime lowest tau endEdge)
      (associatedInputQMLiteralEquation78Phase lowest tau phases endEdge) =
      fA (definition73BottomEndStartTime lowest tau endEdge)
        (associatedInputQMProofCompatiblePlusPhase lowest tau phases endEdge) := by
  simp only [literalDensityForPlus, associatedInputQMLiteralEquation78Phase,
    associatedInputQMProofCompatiblePlusPhase, Boltzmann.position, Boltzmann.velocity,
    sub_add_cancel]

/-- Compatibility on the full original associated carrier. Every original
clock and link value and every absolute density factor remain unchanged. -/
theorem fullLiteralInput_eq_originalPlusMagnitude
    {d : ℕ} {data : MoleculeData} {wf : data.WellFormed} {epsilon : ℝ}
    (full : data.IsFull) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (links : AdmissibleInitialLinkFactor (d := d) wf labels epsilon) :
    definition73FullLiteralEquation78Input full lowest labels tau (literalDensityForPlus fA) links =
      definition73FullProofPlusMagnitudeInput full lowest labels tau fA links := by
  funext input
  unfold definition73FullLiteralEquation78Input definition73FullProofPlusMagnitudeInput
    definition73AllEdgeLiteralEquation78Input definition73AllEdgeProofPlusMagnitudeInput
  simp only [associatedInputQMLiteralEquation78, associatedInputQMProofCompatiblePlusMagnitude,
    literalDensity_phase_eq_plus]

/-- The full real-time zero extension is the SAME original PLUS scalar;
this pointwise bridge is valid before any cutting or fiber restriction. -/
theorem realTimeFullLiteralInput_eq_originalPlusMagnitude
    {d : ℕ} {data : MoleculeData} {wf : data.WellFormed} {epsilon : ℝ}
    (full : data.IsFull) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (links : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (input : Definition73RealAssociatedVariables d data.incidence) :
    definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels tau (literalDensityForPlus fA) links) input =
      definition73RealTimeZeroExtension
        (definition73FullProofPlusMagnitudeInput full lowest labels tau fA links) input := by
  rw [fullLiteralInput_eq_originalPlusMagnitude]

/-- Corrected whole nonnegative Q keeps the initial-gain scalar exactly
once. This identity also holds after any common event or graph multiplier. -/
theorem correctedWholeQ_eq_originalPlus
    {d : ℕ} {data : MoleculeData} {wf : data.WellFormed} {epsilon : ℝ}
    (full : data.IsFull) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (links : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (gain : InitialGainSet data)
    (input : Definition73RealAssociatedVariables d data.incidence) :
    ENNReal.ofReal (gain.factor d epsilon) * ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input full lowest labels tau (literalDensityForPlus fA) links) input) =
      ENNReal.ofReal (gain.factor d epsilon) * ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput full lowest labels tau fA links) input) := by
  rw [realTimeFullLiteralInput_eq_originalPlusMagnitude]

end Boltzmann.Estimates.Section92PlusMagnitudeCompatibility
