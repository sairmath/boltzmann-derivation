module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525SourceOperator
public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalCarrierBoundary
public import Boltzmann.HardSphere.RootedPenroseCreationDeletion

/-!
# Constructing the geometric boundary of an actual physical created source

The existing created-target predicate contains an actual creation trace.
Reversing that trace supplies its complete O-deletion. The proved canonical
cluster reconstruction and joined-pair construction then fill the EXISTING
physical carrier boundary, with every label bound discharged from the
target's actual full physical label set. No geometric boundary is an input.

This constructs the geometric part of the source producer. It does not
construct the legacy total prescribed-flow or universal-summability fields.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

private theorem created_deletion_exists
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    Nonempty (AllODeletedCMolecule target.1.data) := by
  obtain ⟨base, forest, schedule, ⟨trace⟩⟩ := target.2
  exact ⟨trace.allODeletedCMolecule⟩

/-- The genuine geometric boundary of an existing physical created target,
constructed from its creation witness, its actual labels and the proved
canonical reconstruction. No boundary or reconstruction clauses are supplied. -/
def definition510PhysicalCreatedCanonicalCarrierBoundary
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    Definition510Equation525PhysicalCreatedCarrierBoundary target := by
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  let deleted := Classical.choice (created_deletion_exists target)
  have bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N := by
    intro line
    apply definition510Equation525PhysicalCreatedTarget_labels_subset target
    exact (target.1.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  let constructed := definition57ExactCanonicalCarrierBoundary_of_labels
    M deleted bounds target.1.labels.injective
  exact { clusters := constructed.clusters, joinedPair := constructed.joinedPair }

end
end Boltzmann.HardSphere
