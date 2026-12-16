module

public import Boltzmann.Molecule.ODeletionSelectedComponentCarriers

/-!
# Actual selected atom, port and line carriers under one O-deletion

The selected target component union is the exact image of the selected
original edges under the supplied deletion. Retained atom incidence and
actual port rerouting preserve and reflect the corresponding selection
predicates. This includes remote ports of removed bonds: only ports based
at the deleted atom are absent from the original deletion port equivalence.

Particle-line selection is transported through the actual line equivalence,
using a certified source bottom end and the actual edge-owner law. Both
well-formedness certificates are those of the supplied deletion. Empty lines
and empty component selections require no exceptional premise.

Restricting these genuine maps gives equivalences of selected retained
atoms, selected retained ports and selected lines. When the deletion site
is outside the original selected union, no selected atom or port is lost,
so the atom and port equivalences have the original selected carriers as
their domains. All forward and inverse readers remain literal surgery maps.

No full restricted molecule-data isomorphism, local inside-site deletion,
initial-link square or prescribed-flow identity is supplied or assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace ODeletion

variable {source target : MoleculeData} (deletion : ODeletion source target)
    (components : Finset source.incidence.MoleculeComponent)

/-- A retained atom is selected after the actual deletion exactly when
its original identity belongs to the original selected component union. -/
theorem atomIn_selectedTargetComponents_iff
    (atom : RetainedODeletionAtom deletion.site) :
    target.AtomInMoleculeComponents (deletion.selectedTargetComponents components)
        (deletion.atomEquiv atom) ↔
      source.AtomInMoleculeComponents components atom.1 := by
  constructor
  · rintro ⟨targetEdge, side, hselected, hincidence⟩
    obtain ⟨sourceEdge, hsourceIncidence, hmap⟩ :=
      deletion.exists_edgeAtAtomOnSide_of_target (deletion.atomEquiv atom)
        side targetEdge hincidence
    refine ⟨sourceEdge, side, ?_, ?_⟩
    · apply (deletion.edgeIn_selectedTargetComponents_iff components sourceEdge).mp
      rw [hmap]
      exact hselected
    · simpa only [Equiv.symm_apply_apply] using hsourceIncidence
  · rintro ⟨sourceEdge, side, hselected, hincidence⟩
    exact ⟨deletion.edgeMap sourceEdge, side,
      (deletion.edgeIn_selectedTargetComponents_iff components sourceEdge).mpr hselected,
      deletion.edgeAtAtomOnSide_map atom.1 atom.2 hincidence⟩

/-- Exact selected-port membership follows the actual rerouted edge, not
an assumption that every retained port belongs to an unchanged edge. -/
theorem portIn_selectedTargetComponents_iff
    (port : RetainedODeletionPort deletion.site) :
    target.PortInMoleculeComponents (deletion.selectedTargetComponents components)
        (deletion.portEquiv port) ↔
      source.PortInMoleculeComponents components port.1 := by
  change target.EdgeInMoleculeComponents (deletion.selectedTargetComponents components)
      (target.incidence.portEdge (deletion.portEquiv port)) ↔
    source.EdgeInMoleculeComponents components (source.incidence.portEdge port.1)
  rw [deletion.portEdge_map]
  exact deletion.edgeIn_selectedTargetComponents_iff components
    (source.incidence.portEdge port.1)

/-- Exact line selection uses the real line map and the complete-component
owner of an actual mapped source bottom edge. -/
theorem lineIn_selectedTargetComponents_iff (line : source.incidence.Line) :
    target.LineInMoleculeComponents deletion.targetWellFormed.lineEndWellFormed
        (deletion.selectedTargetComponents components) (deletion.lineEquiv line) ↔
      source.LineInMoleculeComponents deletion.sourceWellFormed.lineEndWellFormed
        components line := by
  let bottom := deletion.sourceWellFormed.lineEndWellFormed.bottomEndOf line
  have hline : target.incidence.lineOfEdge (deletion.edgeMap bottom.1) =
      deletion.lineEquiv line := by
    rw [deletion.lineOfEdge_map]
    exact congrArg deletion.lineEquiv
      (deletion.sourceWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line)
  have htargetOwner := target.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
    deletion.targetWellFormed.linePathWellFormed (deletion.lineEquiv line)
    (deletion.edgeMap bottom.1) hline
  change target.incidence.moleculeComponentOfLine
      deletion.targetWellFormed.lineEndWellFormed (deletion.lineEquiv line) ∈
        deletion.selectedTargetComponents components ↔
    source.incidence.moleculeComponentOfEdge bottom.1 ∈ components
  rw [← htargetOwner]
  exact deletion.edgeIn_selectedTargetComponents_iff components bottom.1

/-- The genuine retained-atom equivalence restricted by exact component
membership. The domain still explicitly excludes the deleted atom. -/
def selectedRetainedAtomEquiv :
    {atom : RetainedODeletionAtom deletion.site //
      atom.1 ∈ source.atomsInMoleculeComponents components} ≃
      ComponentRestrictionAtom target (deletion.selectedTargetComponents components) :=
  Equiv.subtypeEquiv deletion.atomEquiv (fun atom => by
    rw [source.mem_atomsInMoleculeComponents_iff,
      target.mem_atomsInMoleculeComponents_iff]
    exact (deletion.atomIn_selectedTargetComponents_iff components atom).symm)

/-- Forward literal reader of the selected retained-atom equivalence. -/
@[simp]
theorem selectedRetainedAtomEquiv_coe
    (atom : {atom : RetainedODeletionAtom deletion.site //
      atom.1 ∈ source.atomsInMoleculeComponents components}) :
    (deletion.selectedRetainedAtomEquiv components atom).1 =
      deletion.atomEquiv atom.1 :=
  rfl

/-- Inverse literal reader retains the source atom and its original
not-the-deletion-site certificate. -/
@[simp]
theorem selectedRetainedAtomEquiv_symm_coe
    (atom : ComponentRestrictionAtom target
      (deletion.selectedTargetComponents components)) :
    ((deletion.selectedRetainedAtomEquiv components).symm atom).1 =
      deletion.atomEquiv.symm atom.1 :=
  rfl

/-- The actual retained-port equivalence restricted to the selected union,
including retained remote ports attached to a spliced edge. -/
def selectedRetainedPortEquiv :
    {port : RetainedODeletionPort deletion.site //
      port.1 ∈ source.portsInMoleculeComponents components} ≃
      ComponentRestrictionPort target (deletion.selectedTargetComponents components) :=
  Equiv.subtypeEquiv deletion.portEquiv (fun port => by
    rw [source.mem_portsInMoleculeComponents_iff,
      target.mem_portsInMoleculeComponents_iff]
    exact (deletion.portIn_selectedTargetComponents_iff components port).symm)

/-- Forward literal reader of the selected retained-port equivalence. -/
@[simp]
theorem selectedRetainedPortEquiv_coe
    (port : {port : RetainedODeletionPort deletion.site //
      port.1 ∈ source.portsInMoleculeComponents components}) :
    (deletion.selectedRetainedPortEquiv components port).1 =
      deletion.portEquiv port.1 :=
  rfl

/-- Inverse literal reader of the selected retained-port equivalence. -/
@[simp]
theorem selectedRetainedPortEquiv_symm_coe
    (port : ComponentRestrictionPort target
      (deletion.selectedTargetComponents components)) :
    ((deletion.selectedRetainedPortEquiv components).symm port).1 =
      deletion.portEquiv.symm port.1 :=
  rfl

/-- The actual line equivalence restricted to the exact selected carriers
with the two well-formedness certificates from this deletion. -/
def selectedLineEquiv :
    ComponentRestrictionLine source deletion.sourceWellFormed.lineEndWellFormed
        components ≃
      ComponentRestrictionLine target deletion.targetWellFormed.lineEndWellFormed
        (deletion.selectedTargetComponents components) :=
  Equiv.subtypeEquiv deletion.lineEquiv (fun line => by
    rw [source.mem_linesInMoleculeComponents_iff,
      target.mem_linesInMoleculeComponents_iff]
    exact (deletion.lineIn_selectedTargetComponents_iff components line).symm)

/-- Forward literal line reader. -/
@[simp]
theorem selectedLineEquiv_coe
    (line : ComponentRestrictionLine source
      deletion.sourceWellFormed.lineEndWellFormed components) :
    (deletion.selectedLineEquiv components line).1 = deletion.lineEquiv line.1 :=
  rfl

/-- Inverse literal line reader. -/
@[simp]
theorem selectedLineEquiv_symm_coe
    (line : ComponentRestrictionLine target deletion.targetWellFormed.lineEndWellFormed
      (deletion.selectedTargetComponents components)) :
    ((deletion.selectedLineEquiv components).symm line).1 =
      deletion.lineEquiv.symm line.1 :=
  rfl

/-- If the site is outside the original selected union, every selected atom
belongs to the retained domain of the actual surgery atom equivalence. -/
theorem selectedAtom_ne_site_of_site_not_selected
    (houtside : ¬ source.AtomInMoleculeComponents components deletion.site.atom)
    (atom : ComponentRestrictionAtom source components) :
    atom.1 ≠ deletion.site.atom := by
  intro heq
  apply houtside
  have hselected :=
    (source.mem_atomsInMoleculeComponents_iff components atom.1).mp atom.2
  exact heq ▸ hselected

/-- A selected port is based at a selected atom, so an outside-site
deletion removes none of the original selected ports. -/
theorem selectedPort_not_at_site_of_site_not_selected
    (houtside : ¬ source.AtomInMoleculeComponents components deletion.site.atom)
    (port : ComponentRestrictionPort source components) :
    source.incidence.portAtom port.1 ≠ deletion.site.atom := by
  intro heq
  apply houtside
  have hselected : source.AtomInMoleculeComponents components
      (source.incidence.portAtom port.1) :=
    (source.mem_atomsInMoleculeComponents_iff components
      (source.incidence.portAtom port.1)).mp port.atom.2
  exact heq ▸ hselected

/-- For an outside-site deletion, the original selected atom carrier maps
bijectively through the actual retained-atom equivalence. -/
def selectedAtomEquivOfSiteNotSelected
    (houtside : ¬ source.AtomInMoleculeComponents components deletion.site.atom) :
    ComponentRestrictionAtom source components ≃
      ComponentRestrictionAtom target (deletion.selectedTargetComponents components) where
  toFun atom := deletion.selectedRetainedAtomEquiv components
    ⟨⟨atom.1,
      deletion.selectedAtom_ne_site_of_site_not_selected components houtside atom⟩,
      atom.2⟩
  invFun atom :=
    ⟨((deletion.selectedRetainedAtomEquiv components).symm atom).1.1,
      ((deletion.selectedRetainedAtomEquiv components).symm atom).2⟩
  left_inv atom := by
    apply Subtype.ext
    change (deletion.atomEquiv.symm (deletion.atomEquiv
      ⟨atom.1,
        deletion.selectedAtom_ne_site_of_site_not_selected components houtside atom⟩)).1 =
      atom.1
    rw [deletion.atomEquiv.symm_apply_apply]
  right_inv atom := by
    apply Subtype.ext
    exact deletion.atomEquiv.apply_symm_apply atom.1

/-- Forward literal reader of the outside-site atom equivalence. -/
@[simp]
theorem selectedAtomEquivOfSiteNotSelected_apply_coe
    (houtside : ¬ source.AtomInMoleculeComponents components deletion.site.atom)
    (atom : ComponentRestrictionAtom source components) :
    (deletion.selectedAtomEquivOfSiteNotSelected components houtside atom).1 =
      deletion.atomEquiv
        ⟨atom.1,
          deletion.selectedAtom_ne_site_of_site_not_selected components houtside atom⟩ :=
  rfl

/-- Inverse literal reader of the outside-site atom equivalence. -/
@[simp]
theorem selectedAtomEquivOfSiteNotSelected_symm_coe
    (houtside : ¬ source.AtomInMoleculeComponents components deletion.site.atom)
    (atom : ComponentRestrictionAtom target
      (deletion.selectedTargetComponents components)) :
    ((deletion.selectedAtomEquivOfSiteNotSelected components houtside).symm atom).1 =
      (deletion.atomEquiv.symm atom.1).1 :=
  rfl

/-- For an outside-site deletion, the original selected port carrier maps
bijectively through the actual retained-port equivalence. -/
def selectedPortEquivOfSiteNotSelected
    (houtside : ¬ source.AtomInMoleculeComponents components deletion.site.atom) :
    ComponentRestrictionPort source components ≃
      ComponentRestrictionPort target (deletion.selectedTargetComponents components) where
  toFun port := deletion.selectedRetainedPortEquiv components
    ⟨⟨port.1,
      deletion.selectedPort_not_at_site_of_site_not_selected components houtside port⟩,
      port.2⟩
  invFun port :=
    ⟨((deletion.selectedRetainedPortEquiv components).symm port).1.1,
      ((deletion.selectedRetainedPortEquiv components).symm port).2⟩
  left_inv port := by
    apply Subtype.ext
    change (deletion.portEquiv.symm (deletion.portEquiv
      ⟨port.1,
        deletion.selectedPort_not_at_site_of_site_not_selected components houtside port⟩)).1 =
      port.1
    rw [deletion.portEquiv.symm_apply_apply]
  right_inv port := by
    apply Subtype.ext
    exact deletion.portEquiv.apply_symm_apply port.1

/-- Forward literal reader of the outside-site port equivalence. -/
@[simp]
theorem selectedPortEquivOfSiteNotSelected_apply_coe
    (houtside : ¬ source.AtomInMoleculeComponents components deletion.site.atom)
    (port : ComponentRestrictionPort source components) :
    (deletion.selectedPortEquivOfSiteNotSelected components houtside port).1 =
      deletion.portEquiv
        ⟨port.1,
          deletion.selectedPort_not_at_site_of_site_not_selected components houtside port⟩ :=
  rfl

/-- Inverse literal reader of the outside-site port equivalence. -/
@[simp]
theorem selectedPortEquivOfSiteNotSelected_symm_coe
    (houtside : ¬ source.AtomInMoleculeComponents components deletion.site.atom)
    (port : ComponentRestrictionPort target
      (deletion.selectedTargetComponents components)) :
    ((deletion.selectedPortEquivOfSiteNotSelected components houtside).symm port).1 =
      (deletion.portEquiv.symm port.1).1 :=
  rfl

end ODeletion

end

end Boltzmann.Molecule
