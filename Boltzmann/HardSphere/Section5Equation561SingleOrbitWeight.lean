module

public import Boltzmann.HardSphere.Section5Equation561SingleOrbitPrinted515
public import Boltzmann.HardSphere.Definition514MarkedDataIsoOrbitConstancy

/-!
# Actual nonconstant single-orbit weight transport

The two genuine one-root components are evaluated at the same phase point
z_r, on their own literal root carriers. The source permutation is retained.
Only the ORIGINAL printed equation (5.15) and positivity of the actual root
are used; no arbitrary data-isomorphism covariance and no orbit constancy.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- Constant root phase assignments commute with the actual data-isomorphism
root-coordinate map. This is a coordinate theorem, not a dynamical premise. -/
theorem section5Equation561ConstantRootAgreement
    {d : ℕ} {Q' : Finset ℕ}
    {source : Definition514MarkedExactFAtRoot parameters ell Q}
    {target : Definition514MarkedExactFAtRoot parameters ell Q'}
    (iso : Definition514MarkedDataIso source target)
    (phase : Boltzmann.PhasePoint d) :
    iso.dataIso.rootConfigurationMeasurableEquiv d
      (definition514RootConfigurationOfLabels d target (fun _ => phase)) =
      definition514RootConfigurationOfLabels d source (fun _ => phase) := by
  funext root
  rw [MoleculeDataIso.rootConfigurationMeasurableEquiv_apply]
  rfl

set_option maxHeartbeats 5000000 in
/-- Literal (5.42) single-component weight equality at z_r for each encoded
orbit permutation. It is a consequence of printed (5.15), not an extra
Penrose compatibility premise and not a constant-orbit statement. -/
theorem section5Equation561NormalizedSingleOrbitWeightOfPrinted
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice))
    {d : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (phase : Boltzmann.PhasePoint d) :
    let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
    ∀ (permutation : NonrootLinePermutation reconstructed.ambient.molecule.1)
      (root : Definition514SingleRoot reconstructed.ambient.molecule
        reconstructed.ambient.previousLabels),
      1 ≤ (reconstructed.discardedRootEquiv root).1 →
      let source := definition514MarkedRelabelByNonrootPermutation
        (definition514Equation561RealizedMarkedComponent ordered
          (some (reconstructed.discardedRootEquiv root)))
        ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv reconstructed
          permutation).2 (some (reconstructed.discardedRootEquiv root)))
      let target := definition514CanonicalSingleEmptyMarkedComponent
        (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation)
        ((definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
          permutation).singleRootEquiv root)
      definition514MarkedEquation542UncheckedPenroseWeight penrose target epsilon fA
          (cumulant.value target.previousLabels) (fun _ => phase) =
        definition514MarkedEquation542UncheckedPenroseWeight penrose source epsilon fA
          (cumulant.value source.previousLabels) (fun _ => phase) := by
  let ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction ordered
  dsimp only
  intro permutation root positive
  let source := definition514MarkedRelabelByNonrootPermutation
    (definition514Equation561RealizedMarkedComponent ordered
      (some (reconstructed.discardedRootEquiv root)))
    ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv reconstructed
      permutation).2 (some (reconstructed.discardedRootEquiv root)))
  let target := definition514CanonicalSingleEmptyMarkedComponent
    (definition514MarkedRelabelByNonrootPermutation reconstructed.ambient permutation)
    ((definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient
      permutation).singleRootEquiv root)
  let iso : Definition514MarkedDataIso source target :=
    section5Equation561NormalizedSingleOrbitMarkedDataIso ordered permutation root
  have covariance : Definition57Equation515DataAtPair penrose
      (source := definition514MarkedOneLayerMolecule source)
      (target := definition514MarkedOneLayerMolecule target) iso.dataIso :=
    section5Equation561NormalizedSingleOrbitEquation515OfPrinted
      choice realization penrose equation515 permutation root positive
  rw [cumulant.value_eq_pullback_dataIso iso]
  exact iso.uncheckedPenroseWeight_eq_of_rootAgreement covariance epsilon fA
    (cumulant.value source.previousLabels) (fun _ => phase) (fun _ => phase)
    (section5Equation561ConstantRootAgreement iso phase)

end

end Boltzmann.HardSphere
