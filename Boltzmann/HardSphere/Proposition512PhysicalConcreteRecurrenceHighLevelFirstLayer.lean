module

public import Boltzmann.HardSphere.Proposition512PhysicalConcreteRecurrenceHighLevelFiniteSummability
public import Boltzmann.HardSphere.Proposition512Equation533DensityCovariance

/-!
# First-layer specializations of the high-level recurrence constructors

The two highest-level constructors of the uniform Proposition-5.12 recurrence
boundary, from an `N`-indexed bounded carrier-exact presentation and from the
canonical bounded exact-sector family, still ask for finite-coordinate
invariance of the preceding equation-(5.32) density.

At paper layer `1` that density is the zero-layer ordered product, that is the
equation-(1.7) initial density, and its invariance is a theorem.  This module
specializes both constructors there.

These are removals of a hypothesis, not changes of shape, and unlike the
first-layer specialization of the equation-(5.33) endpoint there is no caveat
about the displayed statement: the recurrence boundary carries the density
invariance as a field, and the boundary type does not mention it, so nothing
visible changes.  The source assembly, the equation-(5.29) data, and the
regular and upper analytic families are carried through verbatim.

The corresponding specialization of the lower-level `of_finiteErrorClasses`
already exists; what was missing is the high-level pair, which is what a
downstream user of the equation-(5.29) constructions actually calls.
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

/-- The bounded carrier-exact route at paper layer `1`, with no
density-invariance premise. -/
def of_equation529ExactSectors_finiteErrorClasses_firstLayer
    (firstLayer : i.1 = 0)
    (presentation :
      Definition510Equation529NIndexedBoundedCarrierExactPresentation
        d (i.1 + 1))
    (natural : ∀ N : ℕ,
      Definition510Equation529BoundedCarrierExactComponentNaturality
        (presentation N))
    (sourceAssembly : ∀ z : PaperConfiguration d s,
      Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
        decomposition analytic compatibility realBoundary i family sources
          (definition57NIndexedBoundedPenroseExactSectorExtension
            (definition510Equation529NIndexedBoundedArtificialPenroseFamily
              presentation))
          unsignedBlocks realizations actualAssembly z)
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
  Definition512PhysicalConcreteRecurrenceBoundary.of_equation529ExactSectors_finiteErrorClasses
    presentation natural sourceAssembly
    (definition533PreviousTruncatedDensity_finEquivInvariant_of_firstLayer
      data decomposition analytic i firstLayer)
    regularIntegrableFamily upperNaturality upperIntegrableFamily

/-- The canonical bounded exact-sector route at paper layer `1`, with no
density-invariance premise. -/
def of_canonicalBoundedExactSectors_finiteErrorClasses_firstLayer
    (firstLayer : i.1 = 0)
    (sector : Definition510Equation529CanonicalBoundedExactSectorFamily
      d (i.1 + 1) parameters.epsilon parameters.positiveLayerWidth
      (parameters.definition57ParametersAt i).Lambda
      (parameters.definition57ParametersAt i).Gamma)
    (sourceAssembly : ∀ z : PaperConfiguration d s,
      Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
        decomposition analytic compatibility realBoundary i family sources
          (definition57NIndexedBoundedPenroseExactSectorExtension
            sector.penrose)
          unsignedBlocks realizations actualAssembly z)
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
  Definition512PhysicalConcreteRecurrenceBoundary.of_canonicalBoundedExactSectors_finiteErrorClasses
    sector sourceAssembly
    (definition533PreviousTruncatedDensity_finEquivInvariant_of_firstLayer
      data decomposition analytic i firstLayer)
    regularIntegrableFamily upperNaturality upperIntegrableFamily

end Definition512PhysicalConcreteRecurrenceBoundary

end

end Boltzmann.HardSphere
