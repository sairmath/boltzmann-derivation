module

public import Boltzmann.HardSphere.Definition514ActualPermutationRobustReconstruction
public import Boltzmann.HardSphere.Definition514Equation561RealizedFactorizationFromEquation560

/-!
# Equations (5.59)-(5.61) for the actual assembly of a chosen right-hand side

Locked source: arXiv:2408.07818v3, Part 2 of the proof of Proposition 5.16,
equations (5.58)-(5.64), printed pages 52-53.

The product formula of the constructed endpoint is stated against a
reconstruction certificate.  That certificate already exists for every
independent right-hand-side realization, with the actual finite assembly as
its ambient molecule.  This file reads the formula off at that assembly.

The remaining inputs are the paper's own: the Definition-5.7(2b) certificate
behind (5.59)-(5.60), the integrability of the component integrands, and
equation (5.15) for the component transports and for the Remark-5.13 orbits.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory

noncomputable section

variable {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
  {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- The ambient marked representative assembled from an independently chosen
right-hand side. -/
abbrev definition514Equation561RealizationAmbient
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514MarkedExactFAtRoot parameters ell Q :=
  (definition514Equation561ActualPermutationRobustReconstruction
    realization).ambient

set_option maxHeartbeats 1000000 in
/-- **Equations (5.59)-(5.60) for the actual assembly.**  The Remark-5.13
average of the assembled ambient representative at `z_Q` is the product of the
chosen component averages at the restrictions of `z_Q`. -/
theorem definition514Equation561AssembledMarkedOrbitAverage_eq
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {fA : Boltzmann.PhasePoint d → ℝ}
    {cumulant : Definition514NormalizedRelabelingCoherentCumulant d}
    (certificate : Definition514CanonicalMarkedEquation559Certificate d penrose
      (definition514Equation561RealizationAmbient realization) fA cumulant)
    (retainedIntegrable : Definition514MarkedEquation542Integrable penrose
      (definition514CanonicalRetainedMarkedExactFAtRoot
        (definition514Equation561RealizationAmbient realization)) fA
      (cumulant.coherent.value
        (definition514Equation561RealizationAmbient realization).previousLabels))
    (singleIntegrable : ∀ root : Definition514SingleRoot
      (definition514Equation561RealizationAmbient realization).molecule
      (definition514Equation561RealizationAmbient realization).previousLabels,
      Definition514MarkedEquation542Integrable penrose
        (definition514CanonicalSingleEmptyMarkedComponent
          (definition514Equation561RealizationAmbient realization) root)
        fA (cumulant.coherent.value ∅))
    (h515retained : Definition57Equation515DataAtPair penrose
      (source := definition514MarkedOneLayerMolecule
        (definition514CanonicalRetainedMarkedExactFAtRoot
          (definition514Equation561RealizationAmbient realization)))
      (target := definition514MarkedOneLayerMolecule
        (definition514Equation561RealizedMarkedComponent realization none))
      (definition514Equation561ActualPermutationRobustReconstruction
        realization).retainedDataIso.dataIso)
    (h515single : ∀ root : Definition514SingleRoot
      (definition514Equation561RealizationAmbient realization).molecule
      (definition514Equation561RealizationAmbient realization).previousLabels,
      Definition57Equation515DataAtPair penrose
        (source := definition514MarkedOneLayerMolecule
          (definition514CanonicalSingleEmptyMarkedComponent
            (definition514Equation561RealizationAmbient realization) root))
        (target := definition514MarkedOneLayerMolecule
          (definition514Equation561RealizedMarkedComponent realization
            (some ((definition514Equation561ActualPermutationRobustReconstruction
              realization).discardedRootEquiv root))))
        ((definition514Equation561ActualPermutationRobustReconstruction
          realization).singleDataIso root).dataIso)
    (h515ambientOrbit : Definition514MarkedOrbitEquation515Data penrose
      (definition514Equation561RealizationAmbient realization))
    (h515componentOrbit : ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514MarkedOrbitEquation515Data penrose
        (definition514Equation561RealizedMarkedComponent realization part))
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542OrbitAverage penrose
        (definition514Equation561RealizationAmbient realization) epsilon fA
        cumulant.coherent z =
      ∏ part, definition514MarkedEquation542OrbitAverage penrose
        (definition514Equation561RealizedMarkedComponent realization part)
        epsilon fA cumulant.coherent
        (definition514Equation561RootRestriction realization z part) :=
  definition514Equation561ConstructedAmbientMarkedOrbitAverage_eq_ofEquation560
    hepsilon certificate retainedIntegrable singleIntegrable h515retained
    h515single h515ambientOrbit h515componentOrbit z

end

end Boltzmann.HardSphere
