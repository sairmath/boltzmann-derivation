module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525SourceCoherence

/-!
# Final-O-atom naturality for equation (5.25) source coherence

The remaining paper-facing source-coherence law compares two maps on the
selected-overlap subtype.  One map is induced by the physical isomorphism of
the reconstructed C-molecule bases.  The other is reconstructed from the
final O-atoms through two certified creation traces and the physical target
isomorphism.

This file gives two exact naturality forms of that law.  First, the square is
reindexed by the final O-atoms of the first target.  Second, equality of the
reconstructed possible overlaps is reduced to commutation of its two ordered
base-edge ancestry slots.  Both reductions are equivalences; no endpoint
information is discarded and no creation-witness transport is introduced.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Final-O-atom overlap square -/

/-- The selected-overlap source-coherence square reindexed by final O-atoms.

The upper route reconstructs the selected overlap through the first trace and
then maps its base edges through the physical base isomorphism.  The lower
route first maps the final O-atom through the physical target isomorphism and
then reconstructs its selected overlap through the second trace. -/
def Definition510Equation525PhysicalFinalOAtomOverlapNaturality
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase first.1))
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase second.1)))
    (targetIso : PhysicalLabeledMoleculeIso first.2.2.1 second.2.2.1)
    (firstWitness : Definition510Equation525PhysicalCreationWitness
      first.1 s_le_N first.2.1 first.2.2.1)
    (secondWitness : Definition510Equation525PhysicalCreationWitness
      second.1 s_le_N second.2.1 second.2.2.1) : Prop :=
  ∀ atom : first.2.2.1.data.incidence.OAtom,
    definition510PossibleOverlapEquivOfPhysicalBaseIso baseIso
        (firstWitness.2.canonicalTargetOAtomEquivSet atom).1 =
      (secondWitness.2.canonicalTargetOAtomEquivSet
        (targetIso.dataIso.incidenceIso.oAtomEquiv atom)).1

/-- The original selected-subtype coherence law is exactly the final-O-atom
overlap naturality square. -/
theorem
    definition510Equation525PhysicalSelectedOverlapBaseCompatible_iff_finalOAtomOverlapNaturality
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    {baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase first.1))
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase second.1))}
    {targetIso : PhysicalLabeledMoleculeIso first.2.2.1 second.2.2.1}
    {firstWitness : Definition510Equation525PhysicalCreationWitness
      first.1 s_le_N first.2.1 first.2.2.1}
    {secondWitness : Definition510Equation525PhysicalCreationWitness
      second.1 s_le_N second.2.1 second.2.2.1} :
    Definition510Equation525PhysicalSelectedOverlapBaseCompatible
        baseIso targetIso firstWitness secondWitness ↔
      Definition510Equation525PhysicalFinalOAtomOverlapNaturality
        baseIso targetIso firstWitness secondWitness := by
  constructor
  · intro compatible atom
    let selectedFirst := firstWitness.2.canonicalTargetOAtomEquivSet atom
    have hagree := compatible selectedFirst
    have htarget :
        Definition510CreationTrace.selectedOverlapEquivOfTargetIso
            firstWitness.2 secondWitness.2 targetIso selectedFirst =
          secondWitness.2.canonicalTargetOAtomEquivSet
            (targetIso.dataIso.incidenceIso.oAtomEquiv atom) := by
      exact
        Definition510CreationTrace.selectedOverlapEquivOfTargetIso_apply_targetOAtom
            firstWitness.2 secondWitness.2 targetIso atom
    exact hagree.trans (congrArg Subtype.val htarget)
  · intro naturality overlap
    let atom := firstWitness.2.canonicalTargetOAtomEquivSet.symm overlap
    have hfirst : firstWitness.2.canonicalTargetOAtomEquivSet atom = overlap :=
      firstWitness.2.canonicalTargetOAtomEquivSet.apply_symm_apply overlap
    have htarget :
        Definition510CreationTrace.selectedOverlapEquivOfTargetIso
            firstWitness.2 secondWitness.2 targetIso overlap =
          secondWitness.2.canonicalTargetOAtomEquivSet
            (targetIso.dataIso.incidenceIso.oAtomEquiv atom) := by
      have hmap :=
        Definition510CreationTrace.selectedOverlapEquivOfTargetIso_apply_targetOAtom
            firstWitness.2 secondWitness.2 targetIso atom
      simpa [hfirst] using hmap
    have hnaturality := naturality atom
    rw [hfirst] at hnaturality
    exact hnaturality.trans (congrArg Subtype.val htarget).symm

/-! ## Ordered base-edge ancestry square -/

/-- The explicit ordered base-edge ancestry square for every final O-atom.

The two conjuncts retain the orientation of a possible overlap: the first
and second source-edge slots commute separately with the physical base and
target isomorphisms and with both trace reconstructions. -/
def Definition510Equation525PhysicalFinalOAtomBaseEdgeNaturality
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase first.1))
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase second.1)))
    (targetIso : PhysicalLabeledMoleculeIso first.2.2.1 second.2.2.1)
    (firstWitness : Definition510Equation525PhysicalCreationWitness
      first.1 s_le_N first.2.1 first.2.2.1)
    (secondWitness : Definition510Equation525PhysicalCreationWitness
      second.1 s_le_N second.2.1 second.2.2.1) : Prop :=
  ∀ atom : first.2.2.1.data.incidence.OAtom,
    baseIso.dataIso.incidenceIso.edgeEquiv
          (firstWitness.2.canonicalTargetOAtomEquivSet atom).1.firstEdge =
        (secondWitness.2.canonicalTargetOAtomEquivSet
          (targetIso.dataIso.incidenceIso.oAtomEquiv atom)).1.firstEdge ∧
      baseIso.dataIso.incidenceIso.edgeEquiv
          (firstWitness.2.canonicalTargetOAtomEquivSet atom).1.secondEdge =
        (secondWitness.2.canonicalTargetOAtomEquivSet
          (targetIso.dataIso.incidenceIso.oAtomEquiv atom)).1.secondEdge

/-- Equality in the final-O-atom overlap square is exactly commutation of
both ordered base-edge ancestry slots. -/
theorem
    definition510Equation525PhysicalFinalOAtomOverlapNaturality_iff_baseEdgeNaturality
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    {baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase first.1))
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase second.1))}
    {targetIso : PhysicalLabeledMoleculeIso first.2.2.1 second.2.2.1}
    {firstWitness : Definition510Equation525PhysicalCreationWitness
      first.1 s_le_N first.2.1 first.2.2.1}
    {secondWitness : Definition510Equation525PhysicalCreationWitness
      second.1 s_le_N second.2.1 second.2.2.1} :
    Definition510Equation525PhysicalFinalOAtomOverlapNaturality
        baseIso targetIso firstWitness secondWitness ↔
      Definition510Equation525PhysicalFinalOAtomBaseEdgeNaturality
        baseIso targetIso firstWitness secondWitness := by
  constructor
  · intro naturality atom
    have h := naturality atom
    exact
      ⟨by
        simpa using congrArg
          (fun overlap : Definition510PossibleOverlap
            (definition510Equation525PhysicalUnderlyingBase second.1) =>
              overlap.firstEdge) h,
       by
        simpa using congrArg
          (fun overlap : Definition510PossibleOverlap
            (definition510Equation525PhysicalUnderlyingBase second.1) =>
              overlap.secondEdge) h⟩
  · intro naturality atom
    rcases naturality atom with ⟨hfirst, hsecond⟩
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext hfirst hsecond

/-- Paper-facing source coherence is exactly the ordered final-O-atom
base-edge ancestry square.  This is the strongest local reduction: it is an
iff with the original relation, not a sufficient approximation. -/
theorem
    definition510Equation525PhysicalSelectedOverlapBaseCompatible_iff_finalOAtomBaseEdgeNaturality
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    {baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase first.1))
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase second.1))}
    {targetIso : PhysicalLabeledMoleculeIso first.2.2.1 second.2.2.1}
    {firstWitness : Definition510Equation525PhysicalCreationWitness
      first.1 s_le_N first.2.1 first.2.2.1}
    {secondWitness : Definition510Equation525PhysicalCreationWitness
      second.1 s_le_N second.2.1 second.2.2.1} :
    Definition510Equation525PhysicalSelectedOverlapBaseCompatible
        baseIso targetIso firstWitness secondWitness ↔
      Definition510Equation525PhysicalFinalOAtomBaseEdgeNaturality
        baseIso targetIso firstWitness secondWitness :=
  definition510Equation525PhysicalSelectedOverlapBaseCompatible_iff_finalOAtomOverlapNaturality.trans
    definition510Equation525PhysicalFinalOAtomOverlapNaturality_iff_baseEdgeNaturality

end

end Boltzmann.HardSphere
