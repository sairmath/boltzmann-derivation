module

public import Boltzmann.HardSphere.ExactPenroseNoInitialLinkPreservation
public import Boltzmann.Molecule.ComponentRestrictionWellFormed

/-!
# Canonical retained and discarded component restrictions

The finite carriers and primitive molecule fields of a complete-component
restriction are fixed canonically in `ComponentRestrictionConstruction`.
This file adds the equally canonical inherited physical labeling and packages
two such restrictions as the retained/discarded realization used in equation
(5.26).

The low-level builder retains exactly three explicit hypotheses: ordinary
`MoleculeData.WellFormed` certificates for the two already constructed
canonical restrictions, and the exact statement that every initial link of
the creation target is internal to one side of the component partition.  It
does not assume alternative carrier presentations or creation-witness
transports.  The unconditional builder discharges both well-formedness fields
through complete-component inheritance, and the no-link builder derives the
last hypothesis from preservation of the initial-link count along the fixed
certified creation trace.

This module remains local to one supplied schedule and creation trace: it
neither compares different traces nor constructs the global equation-(5.26)
bijection.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace ComponentRestrictionConstruction

/-! ## Canonical inherited labeling -/

/-- The physical labeling on a canonical complete-component restriction.

Every canonically named target line is sent back through the inverse line
naming equivalence and receives the literal label of that retained source
line. -/
def componentRestrictionLabeling
    (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent) :
    LineLabeling
      (componentRestrictionIncidence source.data source.wellFormed components)
      ℕ where
  toEmbedding :=
    { toFun := fun line =>
        source.labels
          ((componentRestrictionLineNaming source.data source.wellFormed
            components).symm line).1
      inj' := by
        intro first second heq
        apply (componentRestrictionLineNaming source.data source.wellFormed
          components).symm.injective
        apply Subtype.ext
        exact source.labels.injective heq }

/-- Canonical line naming preserves the literal inherited physical label. -/
@[simp]
theorem componentRestrictionLabeling_naming
    (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (line : ComponentRestrictionLine source.data
      source.wellFormed.lineEndWellFormed components) :
    componentRestrictionLabeling source components
        (componentRestrictionLineNaming source.data source.wellFormed
          components line) =
      source.labels line.1 := by
  simp [componentRestrictionLabeling]

/-- The canonically named and canonically labeled restriction to complete
components, conditional only on well-formedness of its already fixed
underlying `MoleculeData` value. -/
abbrev componentRestrictionLabeledMolecule
    (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (hrestriction : CanonicalRestrictionWellFormed source.wellFormed
      components) : LabeledMolecule where
  data := componentRestrictionData source.data source.wellFormed components
  wellFormed := hrestriction
  labels := componentRestrictionLabeling source components

@[simp]
theorem componentRestrictionLabeledMolecule_data
    (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (hrestriction : CanonicalRestrictionWellFormed source.wellFormed
      components) :
    (componentRestrictionLabeledMolecule source components
      hrestriction).data =
      componentRestrictionData source.data source.wellFormed components :=
  rfl

@[simp]
theorem componentRestrictionLabeledMolecule_labels_naming
    (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (hrestriction : CanonicalRestrictionWellFormed source.wellFormed
      components)
    (line : ComponentRestrictionLine source.data
      source.wellFormed.lineEndWellFormed components) :
    (componentRestrictionLabeledMolecule source components hrestriction).labels
        (componentRestrictionLineNaming source.data source.wellFormed
          components line) =
      source.labels line.1 :=
  componentRestrictionLabeling_naming source components line

/-- The unconditional canonically named and labeled restriction to complete
components. -/
abbrev canonicalComponentRestrictionLabeledMolecule
    (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent) :
    LabeledMolecule :=
  componentRestrictionLabeledMolecule source components
    (canonicalRestrictionWellFormed source.wellFormed components)

end ComponentRestrictionConstruction

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510CreationTrace

variable {N ell s Lambda : ℕ}
  {base : Definition55FullOneLayerCMolecule N ell}
  {s_le_N : s ≤ N}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {schedule : Definition510OverlapSchedule base F.1}
  {target : LabeledMolecule}

/-! ## Canonical equation-(5.26) restriction realization -/

/-- Package the two canonical complete-component restrictions selected by a
fixed creation trace as the retained/discarded realization for equation
(5.26).

The first two hypotheses are precisely the remaining ordinary
well-formedness obligations for the already fixed canonical molecule data.
The last hypothesis is necessary in the presence of initial links: a link
crossing the component partition belongs to neither internal-link
restriction. -/
def retainedDiscardedRestrictionRealizationOfCanonicalRestrictions
    (trace : Definition510CreationTrace base F.1 schedule target)
    (hretained :
      ComponentRestrictionConstruction.CanonicalRestrictionWellFormed
        target.wellFormed (trace.targetRetainedComponents s_le_N))
    (hdiscarded :
      ComponentRestrictionConstruction.CanonicalRestrictionWellFormed
        target.wellFormed (trace.targetDiscardedComponents s_le_N))
    (hlinks :
      target.data.initialLinksInternalToMoleculeComponents
            (trace.targetRetainedComponents s_le_N) ∪
          target.data.initialLinksInternalToMoleculeComponents
            (trace.targetDiscardedComponents s_le_N) =
        target.data.incidence.linkFinset) :
    Definition510RetainedDiscardedRestrictionRealization F trace where
  retained :=
    ComponentRestrictionConstruction.componentRestrictionLabeledMolecule
      target (trace.targetRetainedComponents s_le_N) hretained
  discarded :=
    ComponentRestrictionConstruction.componentRestrictionLabeledMolecule
      target (trace.targetDiscardedComponents s_le_N) hdiscarded
  retainedRestriction :=
    ComponentRestrictionConstruction.realizationOfWellFormed
      target.wellFormed (trace.targetRetainedComponents s_le_N) hretained
  discardedRestriction :=
    ComponentRestrictionConstruction.realizationOfWellFormed
      target.wellFormed (trace.targetDiscardedComponents s_le_N) hdiscarded
  retainedLabel_map line :=
    ComponentRestrictionConstruction.componentRestrictionLabeling_naming
      target (trace.targetRetainedComponents s_le_N) line
  discardedLabel_map line :=
    ComponentRestrictionConstruction.componentRestrictionLabeling_naming
      target (trace.targetDiscardedComponents s_le_N) line
  initialLinkPartition := hlinks

/-- In the no-initial-link case, preservation along the fixed creation trace
supplies the exact link-partition hypothesis automatically.  The two
canonical restriction well-formedness certificates remain explicit. -/
def retainedDiscardedRestrictionRealizationOfCanonicalRestrictionsOfNoLinks
    (trace : Definition510CreationTrace base F.1 schedule target)
    (hretained :
      ComponentRestrictionConstruction.CanonicalRestrictionWellFormed
        target.wellFormed (trace.targetRetainedComponents s_le_N))
    (hdiscarded :
      ComponentRestrictionConstruction.CanonicalRestrictionWellFormed
        target.wellFormed (trace.targetDiscardedComponents s_le_N))
    (baseNoInitialLinks : base.1.data.incidence.linkCount = 0) :
    Definition510RetainedDiscardedRestrictionRealization F trace :=
  trace.retainedDiscardedRestrictionRealizationOfCanonicalRestrictions
    hretained hdiscarded
      (trace.targetRetainedDiscarded_initialLinkPartition s_le_N
        baseNoInitialLinks)

/-- Package the two unconditional canonical restrictions when the exact
initial-link partition is supplied. -/
def retainedDiscardedRestrictionRealizationOfCanonicalComponents
    (trace : Definition510CreationTrace base F.1 schedule target)
    (hlinks :
      target.data.initialLinksInternalToMoleculeComponents
            (trace.targetRetainedComponents s_le_N) ∪
          target.data.initialLinksInternalToMoleculeComponents
            (trace.targetDiscardedComponents s_le_N) =
        target.data.incidence.linkFinset) :
    Definition510RetainedDiscardedRestrictionRealization F trace :=
  trace.retainedDiscardedRestrictionRealizationOfCanonicalRestrictions
    (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      target.wellFormed (trace.targetRetainedComponents s_le_N))
    (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      target.wellFormed (trace.targetDiscardedComponents s_le_N))
    hlinks

/-- In the no-initial-link case, the fixed creation trace has an
unconditional canonical retained/discarded restriction realization. -/
def retainedDiscardedRestrictionRealizationOfCanonicalComponentsOfNoLinks
    (trace : Definition510CreationTrace base F.1 schedule target)
    (baseNoInitialLinks : base.1.data.incidence.linkCount = 0) :
    Definition510RetainedDiscardedRestrictionRealization F trace :=
  trace.retainedDiscardedRestrictionRealizationOfCanonicalComponents
    (trace.targetRetainedDiscarded_initialLinkPartition s_le_N
      baseNoInitialLinks)

end Definition510CreationTrace

end

end Boltzmann.HardSphere
