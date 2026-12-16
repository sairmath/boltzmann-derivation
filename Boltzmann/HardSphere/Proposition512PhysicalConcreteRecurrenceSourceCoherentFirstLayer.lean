module

public import Boltzmann.HardSphere.Proposition512PhysicalConcreteRecurrenceHighLevelFirstLayer
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalConcreteSourceOrbitAssemblyFamily

/-!
# The first-layer recurrence constructors from source-coherent reindexing

The two highest-level first-layer constructors of the Proposition-5.12
recurrence boundary ask for the complete concrete source-orbit assembly at
every paper root.  That assembly has three fields: the rootwise integrated
normalized-tail reindexing boundary, a global regular source-orbit bridge, and
a global actual-error source-orbit bridge.

The uniform assembly family built from source-coherent reindexing supplies all
three from the rootwise reindexing boundary together with the regular
source-orbit bridges taken one Definition-5.11 class at a time.  It had no call
site.  This module wires it into both first-layer constructors.

What this changes, stated exactly.

The actual-error obligation is removed.  The caller no longer supplies a global
actual-error source-orbit bridge at any root: the source-coherent Fubini chain
derives every source-tail marginal bridge from the same rootwise reindexing
boundary and the sector family already selected by the supplied Tonelli
assembly, and finiteness of the Definition-5.11 error quotient supplies the
flattened-orbit summability.

The regular obligation changes granularity rather than disappearing.  A global
regular source-orbit bridge is replaced by the family of per-class regular
bridges.  The implication that is used runs from the per-class family, together
with the reindexing boundary, to the global bridge; the converse is not proved
here and is not claimed.  A caller who holds only the global bridge is not
served by these constructors and should keep using the existing ones, which are
unchanged.

Everything else -- the equation-(5.29) presentation or canonical sector family,
the regular and upper analytic families, the upper naturality family, and the
supplied Tonelli assembly -- is carried through verbatim, and the conclusion is
the same boundary at the same arguments.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false

noncomputable section

namespace Definition512PhysicalConcreteRecurrenceBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
  {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
  {compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data}
  {realBoundary : Definition48Equation535RealCorrelationBoundary data}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {unsignedBlocks :
    Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
      (s := s) data i}
  {realizations :
    Definition57ExactFErrorEquation532UpperRealizationFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s
      parameters.epsilon parameters.positiveLayerWidth}
  {actualAssembly :
    Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
      data i family sources unsignedBlocks realizations}

/-- The bounded carrier-exact route at paper layer `1`, with the source-orbit
assembly built from source-coherent reindexing and per-class regular bridges. -/
def of_equation529ExactSectors_finiteErrorClasses_firstLayer_sourceCoherent
    (firstLayer : i.1 = 0)
    (presentation :
      Definition510Equation529NIndexedBoundedCarrierExactPresentation
        d (i.1 + 1))
    (natural : ∀ N : ℕ,
      Definition510Equation529BoundedCarrierExactComponentNaturality
        (presentation N))
    (reindexing : ∀ z : PaperConfiguration d s,
      Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
        data i family sources (paperConfigurationToConfiguration z))
    (regularClassBridge : ∀ (z : PaperConfiguration d s)
      (definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s),
      Definition539PhysicalRegularSourceOrbitBridgeBoundary data realBoundary i
        family sources z
          (definition57NIndexedBoundedPenroseExactSectorExtension
            (definition510Equation529NIndexedBoundedArtificialPenroseFamily
              presentation))
          definition511Class)
    (regularIntegrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s
        (definition57NIndexedBoundedPenroseExactSectorExtension
          (definition510Equation529NIndexedBoundedArtificialPenroseFamily
            presentation))
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperNaturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
    Definition512PhysicalConcreteRecurrenceBoundary data decomposition
      analytic compatibility realBoundary i family sources
        (definition57NIndexedBoundedPenroseExactSectorExtension
          (definition510Equation529NIndexedBoundedArtificialPenroseFamily
            presentation))
        unsignedBlocks realizations actualAssembly :=
  Definition512PhysicalConcreteRecurrenceBoundary.of_equation529ExactSectors_finiteErrorClasses_firstLayer
    firstLayer presentation natural
    (definition539PhysicalConcreteSourceOrbitAssemblyFamily_of_sourceCoherentReindexing_finiteClasses
      (compatibility := compatibility) reindexing regularClassBridge)
    regularIntegrableFamily upperNaturality upperIntegrableFamily

/-- The canonical bounded exact-sector route at paper layer `1`, with the
source-orbit assembly built from source-coherent reindexing and per-class
regular bridges. -/
def of_canonicalBoundedExactSectors_finiteErrorClasses_firstLayer_sourceCoherent
    (firstLayer : i.1 = 0)
    (sector : Definition510Equation529CanonicalBoundedExactSectorFamily
      d (i.1 + 1) parameters.epsilon parameters.positiveLayerWidth
      (parameters.definition57ParametersAt i).Lambda
      (parameters.definition57ParametersAt i).Gamma)
    (reindexing : ∀ z : PaperConfiguration d s,
      Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
        data i family sources (paperConfigurationToConfiguration z))
    (regularClassBridge : ∀ (z : PaperConfiguration d s)
      (definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s),
      Definition539PhysicalRegularSourceOrbitBridgeBoundary data realBoundary i
        family sources z
          (definition57NIndexedBoundedPenroseExactSectorExtension
            sector.penrose)
          definition511Class)
    (regularIntegrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s
        (definition57NIndexedBoundedPenroseExactSectorExtension
          sector.penrose)
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperNaturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
    Definition512PhysicalConcreteRecurrenceBoundary data decomposition
      analytic compatibility realBoundary i family sources
        (definition57NIndexedBoundedPenroseExactSectorExtension
          sector.penrose)
        unsignedBlocks realizations actualAssembly :=
  Definition512PhysicalConcreteRecurrenceBoundary.of_canonicalBoundedExactSectors_finiteErrorClasses_firstLayer
    firstLayer sector
    (definition539PhysicalConcreteSourceOrbitAssemblyFamily_of_sourceCoherentReindexing_finiteClasses
      (compatibility := compatibility) reindexing regularClassBridge)
    regularIntegrableFamily upperNaturality upperIntegrableFamily

end Definition512PhysicalConcreteRecurrenceBoundary

end

end Boltzmann.HardSphere
