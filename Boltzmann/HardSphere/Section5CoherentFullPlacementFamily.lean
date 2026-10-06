module

public import Boltzmann.HardSphere.Section5NormalizedAnchorSectors
public import Boltzmann.HardSphere.Section5RetainedRepresentativePhysical

/-!
# Full original placement families with a fixed physical molecule

Use the same normalized anchor and each of its original nonroot permutations
in every containing sector. Fullness is unchanged, and the existing chosen
native representative is physically isomorphic to this fixed molecule, with
exactly the original Definition 5.11 particle count.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

/-- The complete regular class of one fixed original permutation in any
containing sector, with its original full-end condition. -/
def regularAnchorFullSectorClass
    {ell s oldN : ℕ} {parameters : Definition57Parameters} (cls : Definition511F parameters ell s)
    (oldFits : definition537Definition511FParticleCount cls - s ≤ oldN)
    (anchor : Definition537PhysicalRegularTailPlacementAnchor cls
      (definition537PhysicalRegularNormalizedAdmissibleTailSubset oldN cls oldFits))
    (full : anchor.representative.1.data.IsFull) (permutation : NonrootLinePermutation anchor.representative.1)
    (newN : ℕ) (newFits : definition537Definition511FParticleCount cls - s ≤ newN) :
    FullRegularRetainedClass (N := s + newN) (ell := ell) (s := s) (parameters := parameters) := by
  let placed := regularNormalizedAnchor_inSector cls oldFits anchor newN newFits
  refine ⟨definition510Equation517PhysicalRetainedClass (placed.relabeledRepresentative permutation),
    placed.relabeledRepresentative_regular permutation, ?_⟩
  exact full

/-- The selected native regular molecule of the coherent family is
physically the same fixed permutation, with the exact original class size. -/
theorem regularAnchorFullSectorClass_native
    {ell s oldN : ℕ} {parameters : Definition57Parameters} (cls : Definition511F parameters ell s)
    (oldFits : definition537Definition511FParticleCount cls - s ≤ oldN)
    (anchor : Definition537PhysicalRegularTailPlacementAnchor cls
      (definition537PhysicalRegularNormalizedAdmissibleTailSubset oldN cls oldFits))
    (full : anchor.representative.1.data.IsFull) (permutation : NonrootLinePermutation anchor.representative.1)
    (newN : ℕ) (newFits : definition537Definition511FParticleCount cls - s ≤ newN)
    (two : 2 ≤ parameters.Lambda) :
    let retained := regularAnchorFullSectorClass cls oldFits anchor full permutation newN newFits
    let M := retainedCanonicalOneLayer (actualRealizedPairSplit two
      (fullRegularRetainedPair (s_le_N := Nat.le_add_right s newN) two retained))
    Nonempty (PhysicalLabeledMoleculeIso M.molecule (anchor.representative.1.relabelByNonrootPermutation permutation)) ∧
      M.molecule.data.incidence.lineCount = definition537Definition511FParticleCount cls := by
  let retained := regularAnchorFullSectorClass cls oldFits anchor full permutation newN newFits
  let placed := regularNormalizedAnchor_inSector cls oldFits anchor newN newFits
  have physical := fullRegularRetained_physicalIso_of_representative (fits := Nat.le_add_right s newN) two
    retained (placed.relabeledRepresentative permutation) rfl
  obtain ⟨iso⟩ := physical
  have particles : anchor.representative.1.data.incidence.particleLineNumber = definition537Definition511FParticleCount cls := by
    simpa only [definition510Equation517PhysicalRegularRetainedClassToDefinition511F_mk,
      definition537Definition511FParticleCount_mk] using congrArg definition537Definition511FParticleCount anchor.definition511_eq
  refine ⟨⟨iso⟩, ?_⟩
  exact iso.dataIso.lineCount_eq.symm.trans
    (anchor.representative.1.data.incidence.particleLineNumber_eq_lineCount.symm.trans particles)

/-- The entire error class of the same original permutation in every
containing sector, keeping the broad original error carrier. -/
def errorAnchorFullSectorClass
    {ell s oldN : ℕ} {parameters : Definition57Parameters} (cls : Definition511FError parameters ell s)
    (oldFits : definition537Definition511FErrorParticleCount cls - s ≤ oldN)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset oldN cls oldFits))
    (full : anchor.representative.1.data.IsFull) (permutation : NonrootLinePermutation anchor.representative.1)
    (newN : ℕ) (newFits : definition537Definition511FErrorParticleCount cls - s ≤ newN) :
    FullErrorRetainedClass (N := s + newN) (ell := ell) (s := s) (parameters := parameters) := by
  let placed := errorNormalizedAnchor_inSector cls oldFits anchor newN newFits
  refine ⟨definition510Equation517PhysicalRetainedClass (placed.relabeledRepresentative permutation),
    placed.relabeledRepresentative_error permutation, ?_⟩
  exact full

/-- The chosen full error molecule is physically the same fixed
permutation in every sector, with its exact original class particle count. -/
theorem errorAnchorFullSectorClass_native
    {ell s oldN : ℕ} {parameters : Definition57Parameters} (cls : Definition511FError parameters ell s)
    (oldFits : definition537Definition511FErrorParticleCount cls - s ≤ oldN)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset oldN cls oldFits))
    (full : anchor.representative.1.data.IsFull) (permutation : NonrootLinePermutation anchor.representative.1)
    (newN : ℕ) (newFits : definition537Definition511FErrorParticleCount cls - s ≤ newN) :
    let retained := errorAnchorFullSectorClass cls oldFits anchor full permutation newN newFits
    let M := fullErrorRetainedOneLayer retained
    Nonempty (PhysicalLabeledMoleculeIso M.molecule (anchor.representative.1.relabelByNonrootPermutation permutation)) ∧
      M.molecule.data.incidence.lineCount = definition537Definition511FErrorParticleCount cls := by
  let retained := errorAnchorFullSectorClass cls oldFits anchor full permutation newN newFits
  let placed := errorNormalizedAnchor_inSector cls oldFits anchor newN newFits
  have physical := fullErrorRetained_physicalIso_of_representative retained (placed.relabeledRepresentative permutation) rfl
  obtain ⟨iso⟩ := physical
  have particles : anchor.representative.1.data.incidence.particleLineNumber = definition537Definition511FErrorParticleCount cls := by
    simpa only [definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk,
      definition537Definition511FErrorParticleCount_mk] using congrArg definition537Definition511FErrorParticleCount anchor.definition511_eq
  refine ⟨⟨iso⟩, ?_⟩
  exact iso.dataIso.lineCount_eq.symm.trans
    (anchor.representative.1.data.incidence.particleLineNumber_eq_lineCount.symm.trans particles)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
