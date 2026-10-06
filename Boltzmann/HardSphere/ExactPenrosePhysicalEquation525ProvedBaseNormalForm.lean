module

public import Boltzmann.Molecule.ODeletionGlobalConfluence
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525DeletionNormalForm

/-!
# Proved equation-(5.25) base normal form

The proved global coherence of complete O-deletion chains instantiates the
previously conditional base-normal-form reduction.  This removes the base
normal-form conjunct from strict equation-(5.25) raw uniqueness.  Its residual
source-coherence criterion still includes every field of the strict source
relation, including creation-witness transport.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Physical equivalence of two trace-created targets now unconditionally
implies physical equivalence of their base C-molecules. -/
theorem definition510Equation525PhysicalBaseNormalFormCriterion_proved
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalBaseNormalFormCriterion
      N ell s parameters s_le_N :=
  definition510Equation525PhysicalBaseNormalFormCriterion_of_allODeletionIsoNormalForm
    allODeletionIsoNormalFormCriterion_proved

/-- With base normal form proved, strict equation-(5.25) raw uniqueness is
equivalent to the residual strict source-coherence criterion. -/
theorem
    definition510Equation525PhysicalRawUniquenessCriterion_iff_sourceCoherence
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalRawUniquenessCriterion
        N ell s parameters s_le_N ↔
      Definition510Equation525PhysicalSourceCoherenceCriterion
        N ell s parameters s_le_N := by
  constructor
  · exact
      definition510Equation525PhysicalRawUniquenessCriterion_implies_sourceCoherence
  · intro sourceCoherence
    exact
      definition510Equation525PhysicalRawUniquenessCriterion_of_baseNormalForm_and_sourceCoherence
        definition510Equation525PhysicalBaseNormalFormCriterion_proved
        sourceCoherence

end

end Boltzmann.HardSphere
