module

public import Boltzmann.HardSphere.Section5PhysicalSourceDeletionSupport
public import Boltzmann.HardSphere.Remark513Equation534OrbitSum
public import Boltzmann.HardSphere.Remark513Definition511SubtypeAverage

/-!
# Actual source activity on the existing normalized orbit representatives

The existing regular source operator determines its strict pair class and
its actual Definition-5.11 projection. Equality of the chosen normalized
representative's class with that projection recovers a real data isomorphism
to the original retained molecule. Genuine source deletion therefore
transfers to every actual non-root permutation used by (5.34), and to each
literal Definition-5.14 component of that representative.

The physical source boundary remains an input. Neither an arbitrary class
identification nor static literal-forest coverage is assumed or concluded.
No orbit-sum cancellation argument or new operator is used.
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

/-- Nonzero activity gives complete deletion on EVERY actual permutation of
the chosen normalized representative of this source's retained class. The
class projection is constructed from the supplied strict pair class. -/
theorem physicalRegularPairOperators_normalized_orbit_allODeleted_of_ne_zero
    (boundary : Definition536Equation517PhysicalAmbientSourceData data i family N s_le_N)
    (pairClass : Definition510Equation526PhysicalRegularPairClass
      N (i.1 + 1) s (parameters.definition57ParametersAt i))
    (active : boundary.physicalRegularPairOperators pairClass ≠ 0) :
    let M := definition511FRemark513ChosenNormalizedRepresentative
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      (definition510Equation526PhysicalRegularPairClassToDefinition511F pairClass)
    ∀ permutation : NonrootLinePermutation M.1,
      Nonempty (AllODeletedCMolecule (M.1.relabelByNonrootPermutation permutation).data) := by
  rcases pairClass with ⟨pairClass, regular⟩
  revert regular
  refine Quotient.inductionOn pairClass ?_
  intro pair regular active
  let M := definition511FRemark513ChosenNormalizedRepresentative
    (parameters.definition57ParametersAt i) (i.1 + 1) s
    (definition510Equation526PhysicalRegularPairClassToDefinition511F
      ⟨definition510Equation526PhysicalPairClass pair, regular⟩)
  have classEq : definition511FClass (parameters.definition57ParametersAt i) (i.1 + 1) s M =
      definition511FClass (parameters.definition57ParametersAt i) (i.1 + 1) s
        ⟨pair.retained.1, regular.1⟩ :=
    definition511FClass_chosenNormalizedRepresentative _ _ _ _
  obtain ⟨iso⟩ : LabeledMoleculeEquivalent M.1 pair.retained.1 := Quotient.exact classEq
  obtain ⟨deleted⟩ := boundary.physicalPairOperators_original_retained_allODeletedCMolecule_of_ne_zero
    pair active
  let witness := AllODeletion.transportSourceIso iso.dataIso deleted.deletion
  dsimp only
  intro permutation
  exact ⟨⟨witness.transportedTarget, witness.transported⟩⟩

/-- Every original residual or single component of every normalized orbit
representative in the actual active source is deletable. The components
are the existing literal projections after the actual label permutation. -/
theorem physicalRegularPairOperators_normalized_orbit_components_allODeleted_of_ne_zero
    (boundary : Definition536Equation517PhysicalAmbientSourceData data i family N s_le_N)
    (pairClass : Definition510Equation526PhysicalRegularPairClass
      N (i.1 + 1) s (parameters.definition57ParametersAt i))
    (active : boundary.physicalRegularPairOperators pairClass ≠ 0) :
    let normalized := definition511FRemark513ChosenNormalizedRepresentative
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      (definition510Equation526PhysicalRegularPairClassToDefinition511F pairClass)
    ∀ permutation : NonrootLinePermutation normalized.1,
      let relabeled := definition57ExactFRelabelByNonrootPermutation
        (parameters.definition57ParametersAt i) (i.1 + 1) s normalized permutation
      let M : Definition57ExactFAtRoot (parameters.definition57ParametersAt i)
          (i.1 + 1) (Finset.Icc 1 s) :=
        ⟨relabeled.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff _ _ _ _).mpr relabeled.2⟩
      ∀ (Hprev : Finset ℕ) (part : Option (Definition514SingleRoot M Hprev)),
        Nonempty (AllODeletedCMolecule (definition514ComponentPart M Hprev part).data) := by
  let normalized := definition511FRemark513ChosenNormalizedRepresentative
    (parameters.definition57ParametersAt i) (i.1 + 1) s
    (definition510Equation526PhysicalRegularPairClassToDefinition511F pairClass)
  dsimp only
  intro permutation
  let relabeled := definition57ExactFRelabelByNonrootPermutation
    (parameters.definition57ParametersAt i) (i.1 + 1) s normalized permutation
  let M : Definition57ExactFAtRoot (parameters.definition57ParametersAt i)
      (i.1 + 1) (Finset.Icc 1 s) :=
    ⟨relabeled.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff _ _ _ _).mpr relabeled.2⟩
  obtain ⟨deleted⟩ :=
    boundary.physicalRegularPairOperators_normalized_orbit_allODeleted_of_ne_zero pairClass active permutation
  intro Hprev part
  exact allODeletedCMolecule_nonempty_of_noFixedEndIncidentToOAtom _
    (definition514ComponentPart M Hprev part).wellFormed
    ((definition514ActualComponentRestriction M Hprev part).target_noFixedEndIncidentToOAtom
      deleted.deletion.source_noFixedEndIncidentToOAtom)

end Definition536Equation517PhysicalAmbientSourceData
end
end Boltzmann.HardSphere
