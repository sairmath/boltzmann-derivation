module

public import Boltzmann.HardSphere.Proposition512Equation536PhysicalEquation517Source
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526RetainedNormalization
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526Definition511Bridge
public import Boltzmann.HardSphere.Definition514ComponentRestrictionTransport
public import Boltzmann.Molecule.ODeletionComponentRestrictionNormalization
public import Boltzmann.Molecule.AllODeletionSourceIsoTransport

/-!
# Genuine physical source support supplies deletion on original components

The EXISTING physical pair operator vanishes outside the genuine paper-root
creation range. A nonzero operator therefore recovers an actual selected
split and an actual physical-label-preserving retained isomorphism, obtained
from equality in the existing pair quotient. The creation trace and actual
whole-component restriction supply a complete deletion, transported back to
the ORIGINAL retained representative. The SAME original Definition-5.14
component projections inherit deletion, including the residual none slot.

The existing source boundary remains an explicit input. No arbitrary
static-index coverage, source iso, Full or no-fixed-end condition is supplied.
Nonzero activity refers to the existing concrete physical source object;
no operator or weight is redefined. This is a support theorem for that
source, not a proof that every static LiteralInitialForestIndex is in it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
noncomputable section

namespace Definition536Equation517PhysicalAmbientSourceData

variable {d s : ℕ} {parameters : Definition48Parameters}
variable {data : Definition48GrandCanonicalDynamics d parameters}
variable {i : Fin parameters.L}
variable {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
variable {N : ℕ} {s_le_N : s ≤ N}

/-- Nonzero activity of the actual source operator recovers a real creation
and split, together with a genuine retained physical isomorphism to the
original pair representative. No identification premise is supplied. -/
theorem physicalPairOperators_original_retained_source_of_ne_zero
    (boundary : Definition536Equation517PhysicalAmbientSourceData data i family N s_le_N)
    (pair : Definition510Equation526PhysicalPairRepresentative
      N (i.1 + 1) s (parameters.definition57ParametersAt i))
    (active : boundary.physicalPairOperators (definition510Equation526PhysicalPairClass pair) ≠ 0) :
    ∃ split : Definition510Equation525526PhysicalSplitBoundary
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N,
      Nonempty (PhysicalLabeledMoleculeIso
        split.realization.retainedWithExternalRoots pair.retained.1) := by
  have inRange : definition510Equation526PhysicalPairClass pair ∈ Set.range
      (definition510Equation526PhysicalPaperRootForwardMap
        (N := N) (ell := i.1 + 1) (s := s)
        (parameters := parameters.definition57ParametersAt i)
        (s_le_N := s_le_N) boundary.core.two_le_Lambda) := by
    by_contra outside
    exact active (boundary.physicalPairOperators_eq_zero_of_not_mem_paperRoot_range _ outside)
  obtain ⟨created, equal⟩ := inRange
  let split := definition510Equation526PhysicalSelectedSplit boundary.core.two_le_Lambda created.1
  have classEq : definition510Equation526PhysicalPairClass split.physicalEquation526Pair =
      definition510Equation526PhysicalPairClass pair := equal
  have actualIso : Definition510Equation526PhysicalPairEquivalent split.physicalEquation526Pair pair :=
    Quotient.exact classEq
  exact ⟨split, actualIso.1⟩

/-- A nonzero existing physical pair operator constructs complete O-deletion
of its ORIGINAL retained molecule. The actual creation/restriction chain is
transported through the recovered physical source map. -/
theorem physicalPairOperators_original_retained_allODeletedCMolecule_of_ne_zero
    (boundary : Definition536Equation517PhysicalAmbientSourceData data i family N s_le_N)
    (pair : Definition510Equation526PhysicalPairRepresentative
      N (i.1 + 1) s (parameters.definition57ParametersAt i))
    (active : boundary.physicalPairOperators (definition510Equation526PhysicalPairClass pair) ≠ 0) :
    Nonempty (AllODeletedCMolecule pair.retained.1.data) := by
  obtain ⟨split, ⟨iso⟩⟩ := boundary.physicalPairOperators_original_retained_source_of_ne_zero pair active
  obtain ⟨deleted⟩ := split.realization.retainedWithExternalRoots_allODeletedCMolecule_nonempty
  let witness := AllODeletion.transportSourceIso iso.dataIso.symm deleted.deletion
  exact ⟨⟨witness.transportedTarget, witness.transported⟩⟩

/-- If an original retained representative has no complete deletion, its
EXISTING physical source operator is zero for every density and output.
This follows from genuine source support, without a new zero extension. -/
theorem physicalPairOperators_eq_zero_of_original_retained_not_allODeleted
    (boundary : Definition536Equation517PhysicalAmbientSourceData data i family N s_le_N)
    (pair : Definition510Equation526PhysicalPairRepresentative
      N (i.1 + 1) s (parameters.definition57ParametersAt i))
    (absent : ¬ Nonempty (AllODeletedCMolecule pair.retained.1.data)) :
    boundary.physicalPairOperators (definition510Equation526PhysicalPairClass pair) = 0 := by
  by_contra active
  exact absent (boundary.physicalPairOperators_original_retained_allODeletedCMolecule_of_ne_zero pair active)

/-- Actual source activity supplies deletion for EVERY original regular
Definition-5.14 component, including the residual none slot and all single
slots. The component projection is the existing literal one, with the
original molecule and labels unchanged. -/
theorem physicalRegularPairOperators_original_components_allODeleted_of_ne_zero
    (boundary : Definition536Equation517PhysicalAmbientSourceData data i family N s_le_N)
    (pair : Definition510Equation526PhysicalRegularPairRepresentative
      N (i.1 + 1) s (parameters.definition57ParametersAt i))
    (active : boundary.physicalPairOperators (definition510Equation526PhysicalPairClass pair.1) ≠ 0) :
    let M : Definition57ExactFAtRoot (parameters.definition57ParametersAt i) (i.1 + 1) (Finset.Icc 1 s) :=
      ⟨pair.1.retained.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff _ _ _ _).mpr pair.2.1⟩
    ∀ (Hprev : Finset ℕ) (part : Option (Definition514SingleRoot M Hprev)),
      Nonempty (AllODeletedCMolecule (definition514ComponentPart M Hprev part).data) := by
  let M : Definition57ExactFAtRoot (parameters.definition57ParametersAt i) (i.1 + 1) (Finset.Icc 1 s) :=
    ⟨pair.1.retained.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff _ _ _ _).mpr pair.2.1⟩
  obtain ⟨deleted⟩ := boundary.physicalPairOperators_original_retained_allODeletedCMolecule_of_ne_zero pair.1 active
  dsimp only
  intro Hprev part
  exact allODeletedCMolecule_nonempty_of_noFixedEndIncidentToOAtom _
    (definition514ComponentPart M Hprev part).wellFormed
    ((definition514ActualComponentRestriction M Hprev part).target_noFixedEndIncidentToOAtom
      deleted.deletion.source_noFixedEndIncidentToOAtom)

end Definition536Equation517PhysicalAmbientSourceData
end
end Boltzmann.HardSphere
