module

public import Boltzmann.HardSphere.ExactPenroseEquation517ErrorExpansionBoundary
public import Boltzmann.HardSphere.ExactPenroseEquation517TailMarginalO1
public import Boltzmann.HardSphere.Proposition512Equation536GrandCanonicalFullFlow

/-!
# The fixed-sector actual-error tail marginal after equation (5.38)

For a normalized no-link exact error molecule `M` with `p` particle lines,
the ambient equation-(5.17) sector contributing to its post-`L1` output has
`N = p + k` particles.  This file evaluates a concrete local actual-error
operator on that full ambient carrier, assembles the retained and tail
coordinates in their exact normalized order, and integrates the last `k`
coordinates.

The operative sector is local to this fixed supported `M` and `k`.  It does
not contain a boundary quantified over every generic retained or pair index.
Its actual operator, unsigned block, complementary-flow summability, and
Definition-1.6(7) estimate all live on the one exact ambient carrier.  The
strict global source-coherence theorem that derives these local data from the
physical equation-(5.17) quotient is deliberately a separate next module.

The resulting actual marginal is bounded by the tail integral of the local
equation-(5.17) physical majorant.  That majorant is definitionally the
supplied full-carrier unsigned block composed after the complementary flow.
This file does not identify it with an equation-(5.32) unsigned realization,
commute that realization with an integral or an infinite series, sum over
`k`, or perform the later epsilon and factorial bookkeeping.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

/-! ## Exact physical support -/

/-- The exact support of the actual physical retained-error branch: the
complete label set is normalized and the retained molecule has no links. -/
def Definition538Equation517ActualErrorPhysicalSupport
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57ExactFError parameters ell s) : Prop :=
  Remark513NormalizedLabelSet M.1 ∧
    M.1.data.incidence.linkCount = 0

/-! ## A normalized retained index in the shifted ambient sector -/

/-- A normalized exact error molecule with `p` particle lines is an honest
equation-(5.17) retained index in every shifted ambient sector `p + k`.

This is a constructor only for the generic retained carrier used by legacy
equation-(5.17) payloads and later source comparisons.  The operative local
sector below does not require such a generic index.  This constructor does
not assert `linkCount = 0` and therefore does not construct a physical
retained representative. -/
def definition538Equation517NormalizedErrorRetainedIndex
    {ell s : ℕ} (parameters : Definition57Parameters)
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1) (k : ℕ) :
    Definition510Equation517ErrorRetainedIndex
      (M.1.data.incidence.lineCount + k) ell s parameters := by
  refine ⟨M.1, M.2, ?_⟩
  intro label label_mem
  rw [normalized] at label_mem
  have bounds := Finset.mem_Icc.mp label_mem
  apply Finset.mem_Icc.mpr
  constructor
  · exact bounds.1
  · rw [M.1.data.incidence.particleLineNumber_eq_lineCount] at bounds
    omega

@[simp]
theorem definition538Equation517NormalizedErrorRetainedIndex_molecule
    {ell s : ℕ} (parameters : Definition57Parameters)
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1) (k : ℕ) :
    (definition538Equation517NormalizedErrorRetainedIndex
      parameters M normalized k).1 = M.1 :=
  rfl

/-! ## Legacy generic payload and one local physical sector -/

/-- The former generic equation-(5.17) payload over every retained and pair
index.  It is preserved only as a compatibility source for the one-way
adapter below and is not used by the operative post-`L1` construction.

The literal equality `retained_molecule_eq` is intentionally stronger than
Definition-3.3 equivalence.  No covariance theorem for the actual retained
error operator under an arbitrary labeled-molecule isomorphism is assumed. -/
structure Definition538Equation517LegacyGenericActualErrorSector
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ) where
  normalized : Remark513NormalizedLabelSet M.1
  retained : Definition510Equation517ErrorRetainedIndex
    (M.1.data.incidence.lineCount + k) (i.1 + 1) s
      (parameters.definition57ParametersAt i)
  retained_molecule_eq : retained.1 = M.1
  unsignedBlock : Definition510Equation517ErrorRetainedIndex
      (M.1.data.incidence.lineCount + k) (i.1 + 1) s
      (parameters.definition57ParametersAt i) →
    Definition57LinearOperator
      (Definition51FullConfiguration d
        (M.1.data.incidence.lineCount + k))
  pairOperators : Definition510Equation526ErrorPairIndex
      (M.1.data.incidence.lineCount + k) (i.1 + 1) s
      (parameters.definition57ParametersAt i) →
    Definition57LinearOperator
      (Definition51FullConfiguration d
        (M.1.data.incidence.lineCount + k))
  equation517 : Definition510Equation517ErrorComplementExpansionBoundary
    (family.truncated (M.1.data.incidence.lineCount + k))
    parameters.tau unsignedBlock pairOperators

/-- The exact local equation-(5.17) data used for the `k`-particle tail above
one physically supported exact error molecule.

The sector certifies normalization and absence of initial links itself.  Its
actual operator and unsigned block act on the single ambient carrier
`p + k`.  Complementary-flow summability is required only for the literal
molecule `M`, and the `O1` field compares the actual operator directly with
the physical composition used below.  Thus no linked retained index and no
unrelated pair index creates an obligation. -/
structure Definition538Equation517ActualErrorSector
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ) where
  normalized : Remark513NormalizedLabelSet M.1
  noLinks : M.1.data.incidence.linkCount = 0
  actualErrorOperator : Definition57LinearOperator
    (Definition51FullConfiguration d
      (M.1.data.incidence.lineCount + k))
  unsignedBlock : Definition57LinearOperator
    (Definition51FullConfiguration d
      (M.1.data.incidence.lineCount + k))
  complementFlowSummable :
    Definition510Equation517ComplementFlowUniversallySummable
      (family.truncated (M.1.data.incidence.lineCount + k))
      M.1 parameters.tau
  actualErrorOperator_O1_physicalMajorant :
    Definition16OperatorO1 actualErrorOperator
      (unsignedBlock.comp
        (definition510Equation517ComplementFlowLinearOperator
          (family.truncated (M.1.data.incidence.lineCount + k))
          M.1 parameters.tau complementFlowSummable))

namespace Definition538Equation517ActualErrorSector

/-- The local physical majorant in the exact composition order of equation
(5.17): the complementary flow acts first, followed by the unsigned retained
block.  This is an accessor, not an independently supplied operator. -/
def physicalMajorant
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    (sector : Definition538Equation517ActualErrorSector
      data i family M k) :
    Definition57LinearOperator
      (Definition51FullConfiguration d
        (M.1.data.incidence.lineCount + k)) :=
  sector.unsignedBlock.comp
    (definition510Equation517ComplementFlowLinearOperator
      (family.truncated (M.1.data.incidence.lineCount + k))
      M.1 parameters.tau sector.complementFlowSummable)

end Definition538Equation517ActualErrorSector

namespace Definition538Equation517LegacyGenericActualErrorSector

/-- Restrict a legacy generic payload to its literal retained molecule and
turn it into the local physical sector.  The no-link certificate is an
explicit extra argument; there is intentionally no adapter in the reverse
direction. -/
def toActualErrorSector
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    (legacy : Definition538Equation517LegacyGenericActualErrorSector
      data i family M k)
    (noLinks : M.1.data.incidence.linkCount = 0) :
    Definition538Equation517ActualErrorSector data i family M k where
  normalized := legacy.normalized
  noLinks := noLinks
  actualErrorOperator :=
    legacy.equation517.retainedActualErrorOperator legacy.retained
  unsignedBlock := legacy.unsignedBlock legacy.retained
  complementFlowSummable := by
    simpa only [legacy.retained_molecule_eq,
      Definition48Parameters.definition57ParametersAt_Lambda,
      Definition48Parameters.definition57ParametersAt_Gamma] using
      (legacy.equation517.complementEquation56
        legacy.retained).complementFlowSummable
  actualErrorOperator_O1_physicalMajorant := by
    simpa only [legacy.retained_molecule_eq,
      Definition510Equation517ErrorComplementExpansionBoundary.physicalMajorant,
      Definition48Parameters.definition57ParametersAt_Lambda,
      Definition48Parameters.definition57ParametersAt_Gamma] using
      legacy.equation517.retainedActualErrorOperator_O1_physicalMajorant
        legacy.retained

@[simp]
theorem toActualErrorSector_actualErrorOperator
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    (legacy : Definition538Equation517LegacyGenericActualErrorSector
      data i family M k)
    (noLinks : M.1.data.incidence.linkCount = 0) :
    (legacy.toActualErrorSector noLinks).actualErrorOperator =
      legacy.equation517.retainedActualErrorOperator legacy.retained :=
  rfl

/-- The one-way adapter preserves exactly the legacy physical majorant at the
selected retained index; only the proof-level transport from `retained.1` to
the literal molecule `M` is erased by proof irrelevance. -/
theorem toActualErrorSector_physicalMajorant
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    (legacy : Definition538Equation517LegacyGenericActualErrorSector
      data i family M k)
    (noLinks : M.1.data.incidence.linkCount = 0) :
    (legacy.toActualErrorSector noLinks).physicalMajorant =
      legacy.equation517.physicalMajorant legacy.retained := by
  simp only [Definition538Equation517ActualErrorSector.physicalMajorant,
    toActualErrorSector,
    Definition510Equation517ErrorComplementExpansionBoundary.physicalMajorant,
    legacy.retained_molecule_eq,
    Definition48Parameters.definition57ParametersAt_Lambda,
    Definition48Parameters.definition57ParametersAt_Gamma]

end Definition538Equation517LegacyGenericActualErrorSector

/-! ## Exact retained-plus-tail coordinates -/

/-- Assemble `p` retained coordinates followed by `k` discarded coordinates
and transport the resulting `Fin (p + k)` configuration to the literal
one-based full carrier used by equation (5.17). -/
def definition538Equation517ActualErrorAmbientConfiguration
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    (_sector : Definition538Equation517ActualErrorSector
      data i family M k)
    (retainedConfiguration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount)
    (tailConfiguration : Boltzmann.Configuration d k) :
    Definition51FullConfiguration d
      (M.1.data.incidence.lineCount + k) :=
  definition517TailMarginalFullConfiguration
    retainedConfiguration tailConfiguration

@[simp]
theorem
    definition51FullConfigurationEquiv_definition538Equation517ActualErrorAmbientConfiguration
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    (sector : Definition538Equation517ActualErrorSector
      data i family M k)
    (retainedConfiguration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount)
    (tailConfiguration : Boltzmann.Configuration d k) :
    definition51FullConfigurationEquiv d
        (M.1.data.incidence.lineCount + k)
        (definition538Equation517ActualErrorAmbientConfiguration sector
          retainedConfiguration tailConfiguration) =
      Boltzmann.Statistical.appendConfiguration
        retainedConfiguration tailConfiguration := by
  exact
    definition51FullConfigurationEquiv_definition517TailMarginalFullConfiguration
      retainedConfiguration tailConfiguration

/-- The concrete equation-(5.17) actual-error integrand on one fixed
retained configuration and one `k`-particle tail configuration. -/
def definition538Equation517ActualErrorTailIntegrand
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    (sector : Definition538Equation517ActualErrorSector
      data i family M k)
    (retainedConfiguration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount)
    (tailConfiguration : Boltzmann.Configuration d k) : ℝ :=
  definition517ActualErrorTailIntegrand
    sector.actualErrorOperator
    (definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k))
    retainedConfiguration tailConfiguration

/-- The corresponding integrand of the full equation-(5.17) physical
majorant.  The complementary flow has not been removed, and the unsigned
block still acts on the complete ambient carrier. -/
def definition538Equation517PhysicalMajorantTailIntegrand
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    (sector : Definition538Equation517ActualErrorSector
      data i family M k)
    (retainedConfiguration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount)
    (tailConfiguration : Boltzmann.Configuration d k) : ℝ :=
  definition517PhysicalMajorantTailIntegrand
    sector.physicalMajorant
    (definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k))
    retainedConfiguration tailConfiguration

/-! ## Tail-integrated outputs -/

/-- Integrate the concrete actual equation-(5.17) error over exactly the
last `k` ambient coordinates.  The result is a function on the retained
`p`-particle carrier. -/
def definition538Equation517ActualErrorTailMarginal
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    (sector : Definition538Equation517ActualErrorSector
      data i family M k) :
    Definition57Function
      (Boltzmann.Configuration d M.1.data.incidence.lineCount) :=
  definition517ActualErrorTailMarginal
    sector.actualErrorOperator
    (definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k))

/-- Integrate the complete equation-(5.17) physical majorant over the same
last `k` ambient coordinates. -/
def definition538Equation517PhysicalMajorantTailMarginal
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    (sector : Definition538Equation517ActualErrorSector
      data i family M k) :
    Definition57Function
      (Boltzmann.Configuration d M.1.data.incidence.lineCount) :=
  definition517PhysicalMajorantTailMarginal
    sector.physicalMajorant
    (definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k))

/-! ## Explicit analytic boundary and retained O1 descent -/

/-- Integrability of both tail slices at every retained configuration.

The majorant field is what the norm-integral comparison consumes directly.
The actual field additionally certifies that the displayed actual Bochner
integral is genuine and records the hypothesis needed by later Fubini
arguments; it is not inferred from the purely algebraic `O1` predicate. -/
abbrev Definition538Equation517ActualErrorTailIntegralBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    (sector : Definition538Equation517ActualErrorSector
      data i family M k) :=
  Definition517TailMarginalIntegralBoundary
    sector.actualErrorOperator
    sector.physicalMajorant
    (definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k))

/-- Tail integration preserves the concrete equation-(5.17) `O1` bound.

The right-hand side remains the integral of the full complementary-flow
majorant.  No equation-(5.32) operator identification is used. -/
theorem
    definition538Equation517ActualErrorTailMarginal_abs_le_physicalMajorant
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    (sector : Definition538Equation517ActualErrorSector
      data i family M k)
    (integrability :
      Definition538Equation517ActualErrorTailIntegralBoundary sector)
    (retainedConfiguration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    |definition538Equation517ActualErrorTailMarginal sector
        retainedConfiguration| ≤
      definition538Equation517PhysicalMajorantTailMarginal sector
        retainedConfiguration := by
  simpa only [definition538Equation517ActualErrorTailMarginal,
    definition538Equation517PhysicalMajorantTailMarginal,
    Definition538Equation517ActualErrorSector.physicalMajorant] using
    definition517ActualErrorTailMarginal_abs_le_physicalMajorant
      sector.actualErrorOperator_O1_physicalMajorant
      integrability retainedConfiguration

end

end Boltzmann.HardSphere
