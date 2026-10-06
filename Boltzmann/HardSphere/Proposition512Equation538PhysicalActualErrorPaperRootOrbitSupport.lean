module

public import Boltzmann.HardSphere.Proposition512Equation536PhysicalActualErrorPaperRootMajorant
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorSourceTailMarginalBridge

/-!
# Paper-root support along the actual-error orbit

Physical support of a nonroot-permuted actual-error representative does not
by itself place that representative in the source-dependent paper-root
realized range.  The theorem below therefore consumes the explicit support
family again at the concrete representative and tail count.  It is an
accessor, not a covariance theorem for realized support.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Orbit physical support is not upgraded to paper-root support by
covariance.  Instead, the all-tail source support family is applied again to
the concrete permuted representative and its own source. -/
theorem
    definition538PhysicalActualErrorOrbitRepresentativePaperRootRealizedSupport
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (classSupport : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (permutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ) :
    let representative :=
      definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, permutation⟩
    let physicalSupport :=
      definition538PhysicalActualErrorOrbitRepresentativeSupport
        definition511Class classSupport permutation
    Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport
      representative physicalSupport k
        (sources (representative.1.data.incidence.lineCount + k)
          (definition536Equation517PhysicalActualError_rootCount_le_ambient
            representative k)) := by
  exact realizedSupport _ _ k

end

end Boltzmann.HardSphere
