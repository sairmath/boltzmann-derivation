module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ProvedBaseNormalForm
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ExtensionalReconstruction

/-!
# Residual extensional forest coherence in equation (5.25)

At the paper-facing extensional quotient, base and target physical
isomorphisms already determine the endpoint and physical-order transport of
all possible overlaps.  After the proved base normal form, the only remaining
reconstruction law is existence of a base isomorphism that carries the first
selected Penrose forest to the second.  This file isolates that law and does
not prove it.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The exact residual paper-facing equation-(5.25) obligation after base
normal form: target equivalence and the now-proved base equivalence must admit
a base isomorphism that transports the selected Penrose forest. -/
def Definition510Equation525PhysicalExtensionalForestCoherenceCriterion
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop :=
  ∀ first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N,
    PhysicalLabeledMoleculeEquivalent
        (definition510Equation525PhysicalForget first).1
        (definition510Equation525PhysicalForget second).1 →
      PhysicalLabeledMoleculeEquivalent
          (definition510BaseLabeledMolecule
            (definition510Equation525PhysicalUnderlyingBase first.1))
          (definition510BaseLabeledMolecule
            (definition510Equation525PhysicalUnderlyingBase second.1)) →
        ∃ baseIso : PhysicalLabeledMoleculeIso
            (definition510BaseLabeledMolecule
              (definition510Equation525PhysicalUnderlyingBase first.1))
            (definition510BaseLabeledMolecule
              (definition510Equation525PhysicalUnderlyingBase second.1)),
          Definition510Equation525PhysicalCanonicalForestCompatible baseIso

/-- The paper-facing equation-(5.25) quotient bijection is now equivalent to
selected-forest coherence; complete-deletion normal form supplies its former
base-equivalence part. -/
theorem
    definition510Equation525PhysicalExtensionalForestCoherenceCriterion_iff_bijectionBoundary
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalExtensionalForestCoherenceCriterion
        N ell s parameters s_le_N ↔
      Definition510Equation525PhysicalExtensionalBijectionBoundary
        N ell s parameters s_le_N := by
  constructor
  · intro forestCoherence
    apply
      Definition510Equation525PhysicalExtensionalBijectionBoundary.ofReconstruction
    intro first second targetsEquivalent
    have basesEquivalent :=
      definition510Equation525PhysicalBaseNormalFormCriterion_proved
        first second targetsEquivalent
    exact forestCoherence first second targetsEquivalent basesEquivalent
  · intro boundary first second targetsEquivalent _basesEquivalent
    exact boundary.reconstruction first second targetsEquivalent

end

end Boltzmann.HardSphere
