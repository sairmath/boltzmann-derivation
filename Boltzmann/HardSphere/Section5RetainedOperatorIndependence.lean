module

public import Boltzmann.HardSphere.Section5RetainedMultiplierNaturality
public import Boltzmann.HardSphere.Section5CanonicalUpdatePhysical
public import Boltzmann.HardSphere.Section5RetainedActualPenroseOperator
public import Boltzmann.HardSphere.Section5RetainedCanonicalUnsignedOperator

/-!
# Actual retained operators are independent of the discarded presentation

A physical isomorphism of the retained molecules determines the complete
signed Penrose operator and the unsigned ordered error majorant. No
isomorphism of their discarded parts or original full C-bases is assumed.
The output conull set precedes every signed input density.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  {first second : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
  (iso : PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer first).molecule
    (retainedCanonicalOneLayer second).molecule)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

include iso in
/-- The retained molecule's full chronological unsigned paper weight is
independent of the discarded presentation, in either Penrose regime. -/
theorem ae_retainedPaperWeight_physical :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      paperWeight (retainedCanonicalOneLayer first) (retainedCanonicalBoundary first)
          hd positive parameters.Lambda parameters.Gamma tau.1 initial (retainedCanonicalIndex first) =
        paperWeight (retainedCanonicalOneLayer second) (retainedCanonicalBoundary second)
          hd positive parameters.Lambda parameters.Gamma tau.1 initial (retainedCanonicalIndex second) :=
  ae_canonicalPhysical_paperWeight_eq hd positive parameters.Lambda parameters.Gamma tau.1
    (retainedCanonicalDeletion first) (retainedCanonicalDeletion second)
    (retainedCanonical_labelBounds first) (retainedCanonical_labelBounds second) iso
    (retainedCanonicalIndex first) (retainedCanonicalIndex second)

include iso in
/-- The actual unsigned retained operator, including the entire original
chronological order, depends only on the retained physical molecule. -/
theorem ae_retainedUnsignedOperator_physical :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        retainedCanonicalUnsignedOperator hd positive tau first density output =
          retainedCanonicalUnsignedOperator hd positive tau second density output :=
  ae_canonicalWeightedOperator_physical
    (retainedCanonicalDeletion first) (retainedCanonicalDeletion second)
    (retainedCanonical_labelBounds first) (retainedCanonical_labelBounds second) iso hd positive tau
    (fun initial => paperWeight (retainedCanonicalOneLayer first) (retainedCanonicalBoundary first)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial (retainedCanonicalIndex first))
    (fun initial => paperWeight (retainedCanonicalOneLayer second) (retainedCanonicalBoundary second)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial (retainedCanonicalIndex second))
    (ae_retainedPaperWeight_physical iso hd positive tau)

variable
  (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) s_le_N).AllRootComponentsSmall
    parameters.Lambda first.source.2.1.1)
  (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) s_le_N).AllRootComponentsSmall
    parameters.Lambda second.source.2.1.1)

include iso in
/-- O parity, the complete chronological paper weight, and every AL-prime
factor all depend only on the retained physical molecule. -/
theorem ae_retainedActualPenroseWeight_physical :
    retainedActualPenroseWeight hd positive tau first firstSmall =ᵐ[volume]
      retainedActualPenroseWeight hd positive tau second secondSmall := by
  filter_upwards [ae_retainedPaperWeight_physical iso hd positive tau] with initial paper
  unfold retainedActualPenroseWeight
  rw [overlapAtomSign_eq_of_moleculeDataIso iso.dataIso, paper,
    retainedPhysicalAllowedMultiplier_physical iso hd positive tau.1 initial firstSmall secondSmall]

include iso in
/-- The complete actual regular retained Penrose operator is independent
of the discarded presentation, on ONE output conull set for ALL densities. -/
theorem ae_retainedActualPenroseOperator_physical :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        retainedActualPenroseOperator hd positive tau first firstSmall density output =
          retainedActualPenroseOperator hd positive tau second secondSmall density output :=
  ae_canonicalWeightedOperator_physical
    (retainedCanonicalDeletion first) (retainedCanonicalDeletion second)
    (retainedCanonical_labelBounds first) (retainedCanonical_labelBounds second) iso hd positive tau
    (retainedActualPenroseWeight hd positive tau first firstSmall)
    (retainedActualPenroseWeight hd positive tau second secondSmall)
    (ae_retainedActualPenroseWeight_physical iso hd positive tau firstSmall secondSmall)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
