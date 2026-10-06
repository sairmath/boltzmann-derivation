module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalPaperRootRealizedPlacementOrbit
public import Boltzmann.HardSphere.Section5PhysicalSourceDeletionSupport

/-!
# Creation readback on the existing equation-(5.37) placement carrier

An existing realized placement already has a genuine retained-image witness.
Read that witness through the original strict pair projection and the actual
chosen anchor's quotient representative. This recovers an actual creation
split and a physical isomorphism to the SAME anchor used by (5.37).

The source deletion and all literal components are then constructed without
a nonzero-operator hypothesis. This includes supported source terms whose
operator happens to vanish. The existing placement carrier is unchanged;
there is no new origin predicate or assumed representative identification.
Deletion after a label permutation asserts geometry only, not that every
permuted placement belongs to the physical source range.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
noncomputable section

variable {d s : ℕ} {parameters : Definition48Parameters}
variable {data : Definition48GrandCanonicalDynamics d parameters}
variable {i : Fin parameters.L}
variable {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
variable {n : ℕ} {s_le_ambient : s ≤ s + n}
variable {source : Definition536Equation517PhysicalAmbientSourceData data i family (s + n) s_le_ambient}
variable {definition511Class : Definition511F (parameters.definition57ParametersAt i) (i.1 + 1) s}
variable {subset : Definition537PhysicalRegularAdmissibleTailSubset n definition511Class}

/-- The original (5.37) chosen placement anchor is physically isomorphic to
an actual creation split, and has an actual complete deletion. Both are
derived from this existing placement, including when its source term is zero. -/
theorem definition537PhysicalRealizedPlacement_original_source_and_allODeletion
    (placement : Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber source subset) :
    let anchor := definition537PhysicalPaperRootRealizedRegularPlacementAnchor placement
    (∃ split : Definition510Equation525526PhysicalSplitBoundary
        (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_ambient,
      Nonempty (PhysicalLabeledMoleculeIso split.realization.retainedWithExternalRoots
        anchor.representative.1)) ∧
      Nonempty (AllODeletedCMolecule anchor.representative.1.data) := by
  let anchor := definition537PhysicalPaperRootRealizedRegularPlacementAnchor placement
  obtain ⟨pairClass, retainedEq⟩ := placement.2
  obtain ⟨created, sourceEq⟩ := pairClass.1.2
  let split := definition510Equation526PhysicalSelectedSplit source.core.two_le_Lambda created.1
  have pairEq : definition510Equation526PhysicalPairClass split.physicalEquation526Pair =
      pairClass.1.1 := sourceEq
  have anchorEq : definition510Equation517PhysicalRetainedClass anchor.representative =
      placement.1.1.1.1 := Quotient.out_eq _
  have actualRetainedEq : definition510Equation517PhysicalRetainedClass
      (definition510Equation517PhysicalPairRetainedRepresentative split.physicalEquation526Pair) =
      definition510Equation517PhysicalRetainedClass anchor.representative := by
    calc
      _ = definition510Equation517PhysicalPairClassToRetainedClass pairClass.1.1 :=
        congrArg definition510Equation517PhysicalPairClassToRetainedClass pairEq
      _ = placement.1.1.1.1 := congrArg Subtype.val retainedEq
      _ = _ := anchorEq.symm
  obtain ⟨iso⟩ : PhysicalLabeledMoleculeEquivalent
      split.realization.retainedWithExternalRoots anchor.representative.1 :=
    Quotient.exact actualRetainedEq
  obtain ⟨deleted⟩ := split.realization.retainedWithExternalRoots_allODeletedCMolecule_nonempty
  let witness := AllODeletion.transportSourceIso iso.dataIso.symm deleted.deletion
  exact ⟨⟨split, ⟨iso⟩⟩, ⟨⟨witness.transportedTarget, witness.transported⟩⟩⟩

/-- Every literal residual or single component of the actual placement's
anchor, after any of its original non-root label permutations, is deletable.
This does not assert source-range membership of the permuted placement. -/
theorem definition537PhysicalRealizedPlacement_original_orbit_components_allODeleted
    (placement : Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber source subset) :
    let anchor := definition537PhysicalPaperRootRealizedRegularPlacementAnchor placement
    ∀ permutation : NonrootLinePermutation anchor.representative.1,
      let relabeled := definition57ExactFRelabelByNonrootPermutation
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        ⟨anchor.representative.1, anchor.regular.1⟩ permutation
      let M : Definition57ExactFAtRoot (parameters.definition57ParametersAt i)
          (i.1 + 1) (Finset.Icc 1 s) :=
        ⟨relabeled.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff _ _ _ _).mpr relabeled.2⟩
      ∀ (Hprev : Finset ℕ) (part : Option (Definition514SingleRoot M Hprev)),
        Nonempty (AllODeletedCMolecule (definition514ComponentPart M Hprev part).data) := by
  let anchor := definition537PhysicalPaperRootRealizedRegularPlacementAnchor placement
  dsimp only
  intro permutation
  let relabeled := definition57ExactFRelabelByNonrootPermutation
    (parameters.definition57ParametersAt i) (i.1 + 1) s
    ⟨anchor.representative.1, anchor.regular.1⟩ permutation
  let M : Definition57ExactFAtRoot (parameters.definition57ParametersAt i)
      (i.1 + 1) (Finset.Icc 1 s) :=
    ⟨relabeled.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff _ _ _ _).mpr relabeled.2⟩
  obtain ⟨deleted⟩ :=
    (definition537PhysicalRealizedPlacement_original_source_and_allODeletion placement).2
  intro Hprev part
  exact allODeletedCMolecule_nonempty_of_noFixedEndIncidentToOAtom _
    (definition514ComponentPart M Hprev part).wellFormed
    ((definition514ActualComponentRestriction M Hprev part).target_noFixedEndIncidentToOAtom
      deleted.deletion.source_noFixedEndIncidentToOAtom)

end
end Boltzmann.HardSphere
