module

public import Boltzmann.HardSphere.Section5FullRegularNormalization
public import Boltzmann.HardSphere.Section5FullErrorRetainedOperator

/-!
# Chosen complete retained molecules represent their original physical class

Read the existing actual regular representative and full error representative
back to any original physical representative of the same retained quotient.
This identifies the native molecule selected by a full term with the unchanged
normalized anchor used across containing sectors.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

/-- The actual native regular molecule is physically isomorphic to any
original representative of its complete retained quotient class. -/
theorem fullRegularRetained_physicalIso_of_representative
    {N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
    (two : 2 ≤ parameters.Lambda)
    (retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
    (representative : Definition510Equation517PhysicalRetainedRepresentative N ell s parameters)
    (same : definition510Equation517PhysicalRetainedClass representative = retained.1) :
    Nonempty (PhysicalLabeledMoleculeIso
      (retainedCanonicalOneLayer (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := fits) two retained))).molecule
      representative.1) := by
  let pair := fullRegularRetainedPair (s_le_N := fits) two retained
  have classes : actualPairRetainedClass two pair = definition510Equation517PhysicalRetainedClass representative := by
    rw [same]
    exact actualRetainedImageRepresentative_class two (fullRegularRetainedToActualImage (s_le_N := fits) two retained)
  unfold actualPairRetainedClass at classes
  rw [← actualRealizedPairSplit_pairProjection two pair] at classes
  obtain ⟨physical⟩ := (definition510Equation517PhysicalRetainedClass_eq_iff _ _).mp classes
  exact ⟨(actualRealizedPairRetainedPhysicalIso two pair).trans physical⟩

/-- The independently chosen full error molecule represents any original
representative of the same broad physical error quotient class. -/
theorem fullErrorRetained_physicalIso_of_representative
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
    (representative : Definition510Equation517PhysicalRetainedRepresentative N ell s parameters)
    (same : definition510Equation517PhysicalRetainedClass representative = retained.1) :
    Nonempty (PhysicalLabeledMoleculeIso (fullErrorRetainedOneLayer retained).molecule representative.1) := by
  exact (definition510Equation517PhysicalRetainedClass_eq_iff _ _).mp
    ((fullErrorRetainedRepresentative_class retained).trans same.symm)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
