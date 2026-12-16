module

public import Boltzmann.HardSphere.RootedPenroseCanonicalComponentRestrictions
public import Boltzmann.HardSphere.RootedPenroseRetainedIntrinsic
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526RestrictionChoiceIndependence

/-!
# Canonical restriction independence on a fixed target

The intrinsic retained-component theorem shows that the complete-component
partition selected by a certified creation trace depends only on the literal
target molecule and the external label interval `[1,s]`.  This file applies
that equality to the canonical complete-component restrictions.

Two traces ending at the same literal target therefore give physically
identical canonical retained restrictions after the common external
rerooting, and physically identical canonical discarded restrictions.  The
bases, selected overlap sets, schedules, and trace certificates may differ.

This is a same-target theorem.  It does not transport restrictions across a
physical isomorphism between distinct target presentations, and hence does
not yet establish quotient-level split naturality.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510CreationTrace

variable {s : ℕ}
  {N₁ ell₁ Lambda₁ : ℕ}
  {N₂ ell₂ Lambda₂ : ℕ}
  {base₁ : Definition55FullOneLayerCMolecule N₁ ell₁}
  {base₂ : Definition55FullOneLayerCMolecule N₂ ell₂}
  {s_le_N₁ : s ≤ N₁} {s_le_N₂ : s ≤ N₂}
  {F₁ : Definition510SelectionForest base₁ s_le_N₁ Lambda₁}
  {F₂ : Definition510SelectionForest base₂ s_le_N₂ Lambda₂}
  {schedule₁ : Definition510OverlapSchedule base₁ F₁.1}
  {schedule₂ : Definition510OverlapSchedule base₂ F₂.1}
  {target : LabeledMolecule}

/-- Canonical retained restrictions from any two certified traces with the
same literal target and cutoff are physically isomorphic after external
rerooting. -/
def canonicalRetainedWithExternalRootsPhysicalIsoOfSameTarget
    (trace₁ : Definition510CreationTrace base₁ F₁.1 schedule₁ target)
    (trace₂ : Definition510CreationTrace base₂ F₂.1 schedule₂ target)
    (base₁NoInitialLinks : base₁.1.data.incidence.linkCount = 0)
    (base₂NoInitialLinks : base₂.1.data.incidence.linkCount = 0) :
    PhysicalLabeledMoleculeIso
      (trace₁.retainedDiscardedRestrictionRealizationOfCanonicalComponentsOfNoLinks
        base₁NoInitialLinks).retainedWithExternalRoots
      (trace₂.retainedDiscardedRestrictionRealizationOfCanonicalComponentsOfNoLinks
        base₂NoInitialLinks).retainedWithExternalRoots := by
  have hcomponents := trace₁.targetRetainedComponents_eq_of_sameTarget trace₂
    s_le_N₁ s_le_N₂
  change PhysicalLabeledMoleculeIso
    (definition57RerootLabeledMolecule
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        target (trace₁.targetRetainedComponents s_le_N₁))
      (Finset.Icc 1 s))
    (definition57RerootLabeledMolecule
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        target (trace₂.targetRetainedComponents s_le_N₂))
      (Finset.Icc 1 s))
  rw [hcomponents]
  exact PhysicalLabeledMoleculeIso.refl _

/-- Canonical discarded restrictions from any two certified traces with the
same literal target and cutoff are physically isomorphic. -/
def canonicalDiscardedPhysicalIsoOfSameTarget
    (trace₁ : Definition510CreationTrace base₁ F₁.1 schedule₁ target)
    (trace₂ : Definition510CreationTrace base₂ F₂.1 schedule₂ target)
    (base₁NoInitialLinks : base₁.1.data.incidence.linkCount = 0)
    (base₂NoInitialLinks : base₂.1.data.incidence.linkCount = 0) :
    PhysicalLabeledMoleculeIso
      (trace₁.retainedDiscardedRestrictionRealizationOfCanonicalComponentsOfNoLinks
        base₁NoInitialLinks).discarded
      (trace₂.retainedDiscardedRestrictionRealizationOfCanonicalComponentsOfNoLinks
        base₂NoInitialLinks).discarded := by
  have hcomponents := trace₁.targetDiscardedComponents_eq_of_sameTarget trace₂
    s_le_N₁ s_le_N₂
  change PhysicalLabeledMoleculeIso
    (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
      target (trace₁.targetDiscardedComponents s_le_N₁))
    (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
      target (trace₂.targetDiscardedComponents s_le_N₂))
  rw [hcomponents]
  exact PhysicalLabeledMoleculeIso.refl _

/-- The two canonical equation-(5.26) molecule coordinates are jointly
physically equivalent for traces with the same literal target and cutoff.

This conjunction is the raw componentwise relation used by the strict
physical pair quotient, stated before packaging branch-classification and
ambient-complement certificates. -/
theorem canonicalRestrictionPairEquivalentOfSameTarget
    (trace₁ : Definition510CreationTrace base₁ F₁.1 schedule₁ target)
    (trace₂ : Definition510CreationTrace base₂ F₂.1 schedule₂ target)
    (base₁NoInitialLinks : base₁.1.data.incidence.linkCount = 0)
    (base₂NoInitialLinks : base₂.1.data.incidence.linkCount = 0) :
    PhysicalLabeledMoleculeEquivalent
        (trace₁.retainedDiscardedRestrictionRealizationOfCanonicalComponentsOfNoLinks
          base₁NoInitialLinks).retainedWithExternalRoots
        (trace₂.retainedDiscardedRestrictionRealizationOfCanonicalComponentsOfNoLinks
          base₂NoInitialLinks).retainedWithExternalRoots ∧
      PhysicalLabeledMoleculeEquivalent
        (trace₁.retainedDiscardedRestrictionRealizationOfCanonicalComponentsOfNoLinks
          base₁NoInitialLinks).discarded
        (trace₂.retainedDiscardedRestrictionRealizationOfCanonicalComponentsOfNoLinks
          base₂NoInitialLinks).discarded :=
  ⟨⟨trace₁.canonicalRetainedWithExternalRootsPhysicalIsoOfSameTarget trace₂
      base₁NoInitialLinks base₂NoInitialLinks⟩,
    ⟨trace₁.canonicalDiscardedPhysicalIsoOfSameTarget trace₂
      base₁NoInitialLinks base₂NoInitialLinks⟩⟩

end Definition510CreationTrace

end

end Boltzmann.HardSphere
