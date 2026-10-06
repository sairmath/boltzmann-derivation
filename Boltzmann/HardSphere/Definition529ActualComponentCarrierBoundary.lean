module

public import Boltzmann.HardSphere.Definition529PhysicalComponentChart
public import Boltzmann.HardSphere.Definition514ArbitraryInputTransportComposition
public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalCarrierBoundary
public import Boltzmann.Molecule.ODeletionComponentRestrictionNormalization

/-!
# Actual equation-(5.10) carrier boundaries on Definition-5.14 components

The supplied retained equation-(5.29) boundary already contains a complete
O-deletion. Its exact edge-local admissibility condition reflects to the
retained source and passes to every actual complete-component restriction.
The proved all-O normalization theorem therefore constructs a deletion for
each Definition-5.14 component, including an empty residual, without a
new deletion, fullness, or docking premise.

The existing canonical equation-(5.10) construction supplies the complete
cluster reconstructions and joined-edge presentations. Its ambient field is
installed using the explicit physical component chart: the particle subset
and its line-label equivalence are EXACTLY the inherited ones in the original
`[N]`, not a normalized replacement of that physical carrier. All component
labels and molecule data remain unchanged.

This constructs actual boundary data, not a compatibility theorem between
the original boundary's reconstructed clusters and the newly constructed
component reconstructions. No cluster-indicator comparison, certified-order
split, local selected forest, or complete equation-(5.14)/(5.59) identity is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)

/-- The supplied boundary's complete deletion excludes fixed ends at
O-atoms, and the actual component restriction preserves this exact domain. -/
theorem retainedActualComponent_noFixedEndIncidentToOAtom
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) :
    NoFixedEndIncidentToOAtom
      (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).data := by
  have sourceNoFixed : NoFixedEndIncidentToOAtom
      realization.retained.molecule.data :=
    realization.equation510Boundary.clusters.globalDeletion.deletion
      |>.source_noFixedEndIncidentToOAtom
  exact (definition514ActualComponentRestriction
    realization.retainedExactFAtRoot Hprev part).target_noFixedEndIncidentToOAtom
      sourceNoFixed

/-- Every actual component has a complete O-deletion, derived only from
the original supplied boundary and its genuine restriction realization. -/
theorem retainedActualComponent_allODeletedCMolecule_nonempty
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) :
    Nonempty (AllODeletedCMolecule
      (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).data) :=
  allODeletedCMolecule_nonempty_of_noFixedEndIncidentToOAtom
    (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).data
    (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).wellFormed
    (realization.retainedActualComponent_noFixedEndIncidentToOAtom Hprev part)

/-- A component-local deletion chosen from the proved existence theorem.
No commuting law with the original all-O deletion is asserted here. -/
def retainedActualComponentAllODeletion
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) :
    AllODeletedCMolecule
      (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).data :=
  Classical.choice
    (realization.retainedActualComponent_allODeletedCMolecule_nonempty Hprev part)

/-- The actual component on its inherited physical particle subset of
the ORIGINAL `[N]`, using the already proved line-to-subset equivalence. -/
def retainedActualComponentAmbientRealization
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) :
    Definition57ExactAmbientRealization N
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part) where
  particleSet := realization.retainedComponentParticleSubset Hprev part
  lineLabelEquiv := realization.retainedComponentLineEquivSubset Hprev part
  label_eq line := by
    change (realization.equation510Boundary.ambient.lineLabelEquiv
        (definition514ComponentLineEmbedding realization.retainedExactFAtRoot
          Hprev part line)).1.1 =
      (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).labels line
    exact (realization.equation510Boundary.ambient.label_eq _).trans
      (definition514ComponentLineEmbedding_label
        realization.retainedExactFAtRoot Hprev part line)

private theorem retainedActualComponent_labelBounds
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (line : (definition514ActualComponentOneLayerMolecule
      realization.retainedExactFAtRoot Hprev part).molecule.data.incidence.Line) :
    (definition514ActualComponentOneLayerMolecule
      realization.retainedExactFAtRoot Hprev part).molecule.labels line ∈ Finset.Icc 1 N := by
  rw [← (realization.retainedActualComponentAmbientRealization Hprev part).label_eq line]
  exact ((realization.retainedActualComponentAmbientRealization Hprev part).lineLabelEquiv
    line).1.2

/-- A complete existing equation-(5.10) carrier boundary for the actual
component. Canonical deletion/reconstruction supplies every cluster and
joined-pair field; the physical ambient field is the inherited chart above. -/
def retainedActualComponentCarrierBoundary
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) :
    Definition57ExactEquation510CarrierBoundary N ell
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part) :=
  { (definition57ExactCanonicalCarrierBoundary_of_labels
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)
      (realization.retainedActualComponentAllODeletion Hprev part)
      (realization.retainedActualComponent_labelBounds Hprev part)
      (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).labels.injective)
    with ambient := realization.retainedActualComponentAmbientRealization Hprev part }

/-- The component boundary has exactly the original physical component
particle subset, with no cardinality cast or ambient renumbering. -/
@[simp]
theorem retainedActualComponentCarrierBoundary_particleSet
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) :
    (realization.retainedActualComponentCarrierBoundary Hprev part).ambient.particleSet =
      realization.retainedComponentParticleSubset Hprev part :=
  rfl

/-- The component boundary uses the exact line chart already shown to
commute with retained normalized component readers. -/
@[simp]
theorem retainedActualComponentCarrierBoundary_lineLabelEquiv
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) :
    (realization.retainedActualComponentCarrierBoundary Hprev part).ambient.lineLabelEquiv =
      realization.retainedComponentLineEquivSubset Hprev part :=
  rfl

/-- Coordinate-level physical reader of the newly constructed boundary:
it reads the SAME original ambient particle as the genuine component embedding. -/
theorem retainedActualComponentCarrierBoundary_restrict_apply_line
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (z0 : Definition51FullConfiguration d N)
    (line : (definition514ComponentPart
      realization.retainedExactFAtRoot Hprev part).data.incidence.Line) :
    definition51RestrictConfiguration
        (realization.retainedActualComponentCarrierBoundary Hprev part).ambient.particleSet z0
        ((realization.retainedActualComponentCarrierBoundary Hprev part).ambient.lineLabelEquiv line) =
      z0 ((realization.equation510Boundary.ambient.lineLabelEquiv
        (definition514ComponentLineEmbedding realization.retainedExactFAtRoot
          Hprev part line)).1) :=
  rfl

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
