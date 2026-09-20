import Boltzmann.HardSphere.Definition514PermutationRobustReconstruction
import Boltzmann.HardSphere.Definition514AssembledRetainedMarkedRecovery
import Boltzmann.HardSphere.Definition514AssembledNormalizedSingleRecovery
import Boltzmann.HardSphere.Definition514AssembledComponentSelections

/-!
# The equation-(5.61) reconstruction, with no certificate

Locked source: arXiv:2408.07818v3, Part 2 of the proof of Proposition 5.16,
equations (5.58)-(5.64), printed pages 52-53.

The right-hand side of (5.61) chooses a retained marked class, one normalized
single-root class per discarded root, and an allocation of the ambient
non-root labels.  Reading that choice back as one ambient molecule is the
inverse direction of the correspondence, and the ambient endpoints of the
(5.61) chain were stated against a reconstruction certificate carrying it.

Every field of that certificate is available for the actual finite assembly:
the assembled molecule is an exact Definition-5.7 representative at `Q`, the
canonical residual recovers the retained representative, the canonical single
components recover the normalized single representatives, and the discarded
roots correspond.  The one field with no supplier is the identification of
the assembled component label blocks with the allocated blocks, and the
physical recovery isomorphisms give it.

This file proves that block identification and assembles the certificate, so
the reconstruction exists for every independent right-hand-side realization.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- A physical-label isomorphism preserves the nonroot label set. -/
theorem PhysicalLabeledMoleculeIso.nonrootLabelSet_eq
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    target.labels.nonrootLabelSet target.data.layers =
      source.labels.nonrootLabelSet source.data.layers := by
  ext label
  constructor
  · intro hlabel
    obtain ⟨targetLine, hroot, hvalue⟩ :=
      (target.labels.mem_nonrootLabelSet target.data.layers label).1 hlabel
    refine (source.labels.mem_nonrootLabelSet source.data.layers label).2
      ⟨iso.dataIso.incidenceIso.lineEquiv.symm targetLine, ?_, ?_⟩
    · intro hsource
      exact hroot (by
        have := (iso.dataIso.isRootLine_iff
          (iso.dataIso.incidenceIso.lineEquiv.symm targetLine)).mpr hsource
        rwa [Equiv.apply_symm_apply] at this)
    · have hmap := iso.label_map (iso.dataIso.incidenceIso.lineEquiv.symm targetLine)
      rw [Equiv.apply_symm_apply] at hmap
      exact hmap.symm.trans hvalue
  · intro hlabel
    obtain ⟨sourceLine, hroot, hvalue⟩ :=
      (source.labels.mem_nonrootLabelSet source.data.layers label).1 hlabel
    refine (target.labels.mem_nonrootLabelSet target.data.layers label).2
      ⟨iso.dataIso.incidenceIso.lineEquiv sourceLine, ?_, ?_⟩
    · exact fun htarget => hroot ((iso.dataIso.isRootLine_iff sourceLine).mp htarget)
    · exact (iso.label_map sourceLine).trans hvalue

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- The actual Definition-5.14 component is the canonical restriction at its
component set. -/
theorem definition514ComponentPart_eq_restriction
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot M Hprev)) :
    definition514ComponentPart M Hprev part =
      canonicalComponentRestrictionLabeledMolecule M.1
        (definition514ActualComponentSet M Hprev part) := by
  cases part <;> rfl

/-- **The assembled molecule's component blocks are the allocated blocks.** -/
theorem definition514Equation561Assembled_componentBlock_eq
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Option (Definition514SingleRoot
      (definition514Equation561AssembledExactFAtRoot realization
        (definition514Equation561FiniteAssembly_structuralClosure realization))
      (definition514Equation561AssembledPreviousLabels realization))) :
    definition514ActualComponentNonrootLabelSet
        (definition514Equation561AssembledExactFAtRoot realization
          (definition514Equation561FiniteAssembly_structuralClosure realization))
        (definition514Equation561AssembledPreviousLabels realization) part =
      realization.componentBlocks
        ((Equiv.optionCongr
          (definition514Equation561AssembledDiscardedRootEquiv realization)) part) := by
  classical
  have hset := definition514Equation561Assembled_canonicalComponentSet_eq_componentImage
    realization part
  unfold definition514ActualComponentNonrootLabelSet
  rw [definition514ComponentPart_eq_restriction, hset]
  cases part with
  | none =>
      refine (definition514Equation561AssembledComponentPhysicalIso realization
        none).nonrootLabelSet_eq.trans ?_
      exact definition514Equation561AllocatedRetainedMolecule_nonrootLabelSet realization
  | some root =>
      refine (definition514Equation561AssembledComponentPhysicalIso realization
        (some (definition514Equation561AssembledDiscardedRootEquiv realization
          root))).nonrootLabelSet_eq.trans ?_
      exact definition514Equation561AllocatedSingleMolecule_nonrootLabelSet realization _

/-- **The decoder closure of the actual finite assembly.**  Every field is a
theorem about the assembly; none is assumed. -/
def definition514Equation561AssembledPermutationRobustDecoderClosure
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514Equation561FiniteAssemblyPermutationRobustDecoderClosure
      realization
      (definition514Equation561FiniteAssembly_structuralClosure realization) where
  retainedIso := definition514Equation561AssembledRetainedMarkedIso realization
  discardedRootEquiv :=
    definition514Equation561AssembledDiscardedRootEquiv realization
  discardedRootEquiv_label :=
    definition514Equation561AssembledDiscardedRootEquiv_apply_val realization
  singleIso := definition514Equation561AssembledNormalizedSingleComponentIso realization
  componentBlock_eq := definition514Equation561Assembled_componentBlock_eq realization

/-- **The equation-(5.61) reconstruction exists for every independent
right-hand-side realization.**  The ambient molecule is the actual finite
assembly of the chosen representatives. -/
def definition514Equation561PermutationRobustReconstruction_ofRealization
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514Equation561PermutationRobustExactFComponentReconstruction
      realization :=
  definition514Equation561PermutationRobustReconstruction_of_finiteAssembly
    realization (definition514Equation561FiniteAssembly_structuralClosure realization)
    (definition514Equation561AssembledPermutationRobustDecoderClosure realization)

/-- The reconstructed ambient molecule is the actual finite assembly. -/
@[simp] theorem definition514Equation561PermutationRobustReconstruction_ofRealization_ambient
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561PermutationRobustReconstruction_ofRealization
      realization).ambient =
      definition514Equation561AssembledMarkedExactFAtRoot realization
        (definition514Equation561FiniteAssembly_structuralClosure realization) :=
  rfl

end

end Boltzmann.HardSphere
