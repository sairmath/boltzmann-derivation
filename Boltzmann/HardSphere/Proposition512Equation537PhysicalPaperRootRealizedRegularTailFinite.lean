module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalRegularPairTailFinite
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalPaperRootRealizedIntegralReindexing

/-!
# Finiteness of the realized regular fixed-tail index

The broad regular fixed-tail index is already known to be finite.  The
paper-root support-only index is built from the same four coordinates, with
the last two cut down to the classes actually realized by paper-root created
classes, so it is finite as well.

Each step is a subtype transport.  The realized regular pair class injects
into the broad regular pair quotient by forgetting that its representative
lies in the realized range; the realized complement fiber is a subtype of the
realized pair class; and the realized placement fiber is a subtype of the
broad placement fiber, whose finiteness is the lemma the previous module now
exposes.

Two of the three fields of the realized regular integral-reindexing boundary
follow at once: countability of its carrier, and summability of the integrated
norms.  The remaining field is termwise integrability, which finiteness does
not give.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false

noncomputable section

/-! ## The realized regular pair class -/

/-- The realized regular pair class is finite, because forgetting realization
injects it into the broad regular pair quotient. -/
theorem definition510Equation517PhysicalPaperRootRealizedRegularPairClass_finite
    {n ell s : ℕ} {parameters : Definition57Parameters}
    (s_le_N : s ≤ s + n) (two_le_Lambda : 2 ≤ parameters.Lambda) :
    Finite (Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
      (s + n) ell s parameters s_le_N two_le_Lambda) := by
  letI : Finite (Definition510Equation526PhysicalRegularPairClass
      (s + n) ell s parameters) :=
    definition510Equation526PhysicalRegularPairClass_finite n ell s parameters
  refine Finite.of_injective
    (fun realized ↦
      (⟨realized.1.1, realized.2⟩ :
        Definition510Equation526PhysicalRegularPairClass
          (s + n) ell s parameters)) ?_
  intro first second value_eq
  have step :
      (⟨first.1.1, first.2⟩ :
          Definition510Equation526PhysicalRegularPairClass
            (s + n) ell s parameters).1 =
        (⟨second.1.1, second.2⟩ :
          Definition510Equation526PhysicalRegularPairClass
            (s + n) ell s parameters).1 :=
    congrArg Subtype.val value_eq
  exact Subtype.ext (Subtype.ext step)

/-! ## The two realized fibers -/

/-- The realized complement fiber of one realized retained class is finite. -/
theorem definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber_finite
    {n ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ s + n} (two_le_Lambda : 2 ≤ parameters.Lambda)
    (retained :
      Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
        (s + n) ell s parameters s_le_N two_le_Lambda) :
    Finite
      (Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
        two_le_Lambda retained) := by
  letI := definition510Equation517PhysicalPaperRootRealizedRegularPairClass_finite
    (n := n) (ell := ell) (s := s) (parameters := parameters) s_le_N
    two_le_Lambda
  infer_instance

/-- The realized residual placement fiber of one admissible tail subset is
finite, being a subtype of the broad placement fiber. -/
theorem definition537PhysicalPaperRootRealizedRegularTailPlacementFiber_finite
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient)
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class) :
    Finite
      (Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset) := by
  letI := definition537PhysicalRegularTailPlacementFiber_finite subset
  infer_instance

/-! ## The realized fixed-tail index -/

/-- The complete realized regular fixed-tail index is finite, with no
additional premise. -/
theorem definition537PhysicalPaperRootRealizedRegularPairTailFiberIndex_finite
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i}
    (n : ℕ) (s_le_ambient : s ≤ s + n)
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient) :
    Finite (Definition537PhysicalPaperRootRealizedRegularPairTailFiberIndex
      n s_le_ambient source) := by
  letI : Finite (Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :=
    definition511F_finite
  letI (definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s) :
      Finite (Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class) :=
    inferInstance
  letI (definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class) :
      Finite
        (Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
          source subset) :=
    definition537PhysicalPaperRootRealizedRegularTailPlacementFiber_finite
      source subset
  letI (definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class)
      (placement :
        Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
          source subset) :
      Finite
        (Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
          source.core.two_le_Lambda
          (definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
            placement)) :=
    definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber_finite
      source.core.two_le_Lambda _
  infer_instance

/-! ## Two fields of the realized regular integral reindexing boundary -/

/-- Construct the realized regular integral-reindexing boundary from termwise
integrability alone.

Countability of the carrier and summability of the integrated norms are
theorems, not inputs: the carrier is finite.  This removes two hypotheses; it
does not change the shape of the third. -/
theorem Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary.of_termIntegrable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s} {n : ℕ}
    (term_integrable : ∀ indexed,
      Integrable
        (definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
          data i family sources z n indexed) volume) :
    Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary
      data i family sources z n := by
  letI : Finite (Definition537PhysicalPaperRootRealizedRegularPairTailFiberIndex
      n (by omega) (sources (s + n) (by omega))) :=
    definition537PhysicalPaperRootRealizedRegularPairTailFiberIndex_finite n
      (by omega) (sources (s + n) (by omega))
  exact
    { index_countable := Finite.to_countable
      term_integrable := term_integrable
      integral_norm_summable := Summable.of_finite }

end

end Boltzmann.HardSphere
