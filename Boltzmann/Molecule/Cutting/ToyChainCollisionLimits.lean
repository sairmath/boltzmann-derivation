module

public import Boltzmann.Molecule.Cutting.ToyCollisionMomentum
public import Boltzmann.Molecule.Cutting.ToyLayerChainMomentum

/-!
# Local collision limits of the explicit chain reader

The same epsilon-independent reader used for the nonempty good singleton
and its literal-input splitting branch fails the original local serial
rule at every original lower-chain atom D_i with i < n. Its actual outgoing phases lie outside
the existing vector and flux-vector supports, and its actual output/time
coordinates lie outside the existing strict-incoming regular-contact fiber's support.
All statements use the original input phases, atom time, and edge ports.

These exclusions concern this reader, not every reader of the chain. They
do not imply that the separate input Q vanishes, that the chain has no
physical realization, or that the complete source Delta_n is constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

noncomputable section

/-- Every actual presentation of an original lower-chain atom D_i with i < n rejects the
explicit reader under the exact C serial output rule, for every epsilon. -/
theorem chainGoodnessReader_lower_ne_serialOutput
    (n : ℕ) {i : ℕ} (hi : i < n) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d)
    (presentation : (raw n).Definition73AtomBranchPresentation
      ⟨⟨i, by dsimp [raw]; omega⟩⟩) (epsilon : ℝ) :
    let reader := chainGoodnessReader n tau d hd
    presentation.outgoingPhasePair reader.1 ≠
      definition73SerialOutput ((raw n).atomKind ⟨⟨i, by dsimp [raw]; omega⟩⟩)
        epsilon (reader.2 ⟨⟨i, by dsimp [raw]; omega⟩⟩,
          presentation.incomingPhasePair reader.1) := by
  exact presentation.toy_ne_serialOutput_of_momentum_ne epsilon
    (chainGoodnessReader n tau d hd)
    (chainGoodnessReader_lower_momentum_ne n hi tau d hd presentation)

/-- The original reader's outgoing phases are outside the actual vector
Dirac support with the same atom time and incoming phases. -/
theorem chainGoodnessReader_lower_notMem_vectorDiracSupport
    (n : ℕ) {i : ℕ} (hi : i < n) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d)
    (presentation : (raw n).Definition73AtomBranchPresentation
      ⟨⟨i, by dsimp [raw]; omega⟩⟩) (epsilon : ℝ) :
    let reader := chainGoodnessReader n tau d hd
    presentation.outgoingPhasePair reader.1 ∉
      (definition73VectorDiracKernel
        ((raw n).atomKind ⟨⟨i, by dsimp [raw]; omega⟩⟩) epsilon
        (reader.2 ⟨⟨i, by dsimp [raw]; omega⟩⟩,
          presentation.incomingPhasePair reader.1)).support := by
  dsimp only
  intro hsupport
  exact (chainGoodnessReader_lower_momentum_ne n hi tau d hd presentation)
    (toy_definition73VectorDiracKernel_support_momentum
      ((raw n).atomKind ⟨⟨i, by dsimp [raw]; omega⟩⟩) epsilon
      ((chainGoodnessReader n tau d hd).2 ⟨⟨i, by dsimp [raw]; omega⟩⟩,
        presentation.incomingPhasePair (chainGoodnessReader n tau d hd).1)
      (q := presentation.outgoingPhasePair (chainGoodnessReader n tau d hd).1) hsupport)

/-- The negative-part flux weight does not place the same original
outgoing phases in the actual flux-vector support. -/
theorem chainGoodnessReader_lower_notMem_fluxVectorSupport
    (n : ℕ) {i : ℕ} (hi : i < n) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d)
    (presentation : (raw n).Definition73AtomBranchPresentation
      ⟨⟨i, by dsimp [raw]; omega⟩⟩) (epsilon : ℝ) :
    let reader := chainGoodnessReader n tau d hd
    presentation.outgoingPhasePair reader.1 ∉
      (definition73FluxVectorKernel
        ((raw n).atomKind ⟨⟨i, by dsimp [raw]; omega⟩⟩) epsilon
        (reader.2 ⟨⟨i, by dsimp [raw]; omega⟩⟩,
          presentation.incomingPhasePair reader.1)).support := by
  dsimp only
  intro hsupport
  exact (chainGoodnessReader_lower_momentum_ne n hi tau d hd presentation)
    (toy_definition73FluxVectorKernel_support_momentum
      ((raw n).atomKind ⟨⟨i, by dsimp [raw]; omega⟩⟩) epsilon
      ((chainGoodnessReader n tau d hd).2 ⟨⟨i, by dsimp [raw]; omega⟩⟩,
        presentation.incomingPhasePair (chainGoodnessReader n tau d hd).1)
      (q := presentation.outgoingPhasePair (chainGoodnessReader n tau d hd).1) hsupport)

/-- The actual output/time coordinates of this reader are outside the
existing local regular-contact support over its own incoming edge phases. -/
theorem chainGoodnessReader_lower_notMem_regularContactSupport
    (n : ℕ) {i : ℕ} (hi : i < n) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d)
    (presentation : (raw n).Definition73AtomBranchPresentation
      ⟨⟨i, by dsimp [raw]; omega⟩⟩) (epsilon : ℝ) :
    let reader := chainGoodnessReader n tau d hd
    presentation.kernelOutputCoordinates reader ∉
      (presentation.phaseTimeRegularContactFiber (epsilon, reader.1)).support := by
  exact presentation.toy_notMem_phaseTimeRegularContactFiber_support_of_momentum_ne
    epsilon (chainGoodnessReader n tau d hd)
    (chainGoodnessReader_lower_momentum_ne n hi tau d hd presentation)

/-- The original lower-chain atom D_i with i < n has an actual branch presentation witnessing
the local exclusion; the universal presentation statements are nonvacuous. -/
theorem chainGoodnessReader_lower_exists_notMem_regularContactSupport
    (n : ℕ) {i : ℕ} (hi : i < n) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d) (epsilon : ℝ) :
    ∃ presentation : (raw n).Definition73AtomBranchPresentation
        ⟨⟨i, by dsimp [raw]; omega⟩⟩,
      let reader := chainGoodnessReader n tau d hd
      presentation.kernelOutputCoordinates reader ∉
        (presentation.phaseTimeRegularContactFiber (epsilon, reader.1)).support := by
  obtain ⟨presentation⟩ := chain_lower_branchPresentation_nonempty n hi
  exact ⟨presentation,
    chainGoodnessReader_lower_notMem_regularContactSupport n hi tau d hd presentation epsilon⟩

end
end Boltzmann.Molecule.ToyLayerChainFixture
