module

public import Boltzmann.HardSphere.Definition514MarkedExactFRelabeling
public import Boltzmann.HardSphere.Definition514ComponentRestrictionTransport

/-!
# Canonical initial-link coverage under genuine marked isomorphism

Definition 3.3, printed pp. 26--27, permits nonroot labels to change.
Definition 5.14, printed p. 49, uses the simultaneous previous-label
marking to distinguish residual components and discarded single roots.
The existing marked isomorphism transports precisely this marking and
the literal root labels; no all-physical-label preservation is assumed.

Here each original initial link and each canonical slot are transported
through those same actual maps. Residual membership and singleton root
ownership give the exact component-membership correspondence. The genuine
data-isomorphism endpoint map then transports both unordered link ends.
Surjectivity of the original Link and canonical-slot equivalences yields
invariance of coverage of the complete original link carrier.

This is an iff for existing isomorphic marked representatives, at every
layer. It does not assert coverage of arbitrary representatives, replace
the original component convention, or establish decoder injectivity or
an analytic/operator identity. Empty slots, atom-free lines, diagonal
links, and shared endpoints are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Definition514MarkedExactFAtRootIso

open Boltzmann.Molecule
open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {source target : Definition514MarkedExactFAtRoot parameters ell Q}

/-- A genuine marked isomorphism preserves and reflects internality of
each original link in the corresponding actual canonical component slot. -/
theorem initialLinkInternal_canonicalPart_iff
    (iso : Definition514MarkedExactFAtRootIso source target)
    (part : Option (Definition514SingleRoot source.molecule source.previousLabels))
    (link : source.molecule.1.data.incidence.Link) :
    target.molecule.1.data.InitialLinkInternalToMoleculeComponents
        (definition514ActualComponentSet target.molecule target.previousLabels
          (part.map iso.singleRootEquiv))
        (iso.moleculeIso.dataIso.incidenceIso.linkEquiv link) ↔
      source.molecule.1.data.InitialLinkInternalToMoleculeComponents
        (definition514ActualComponentSet source.molecule source.previousLabels part)
        link := by
  let raw := iso.moleculeIso.dataIso.incidenceIso
  have componentMem (component : source.molecule.1.data.incidence.MoleculeComponent) :
      iso.componentEquiv component ∈
          definition514ActualComponentSet target.molecule target.previousLabels
            (part.map iso.singleRootEquiv) ↔
        component ∈ definition514ActualComponentSet
          source.molecule source.previousLabels part := by
    cases part with
    | none => exact iso.canonicalResidualComponent_mem_iff component
    | some root =>
        change iso.componentEquiv component ∈
            {definition57ExactComponentOfLine target.molecule.1
              (iso.singleRootEquiv root).1} ↔
          component ∈ {definition57ExactComponentOfLine source.molecule.1 root.1}
        rw [Finset.mem_singleton, Finset.mem_singleton,
          iso.singleRootEquiv_apply, ← iso.componentEquiv_componentOfLine]
        exact iso.componentEquiv.injective.eq_iff
  have edgeMem (edge : source.molecule.1.data.incidence.Edge) :
      target.molecule.1.data.EdgeInMoleculeComponents
          (definition514ActualComponentSet target.molecule target.previousLabels
            (part.map iso.singleRootEquiv)) (raw.edgeEquiv edge) ↔
        source.molecule.1.data.EdgeInMoleculeComponents
          (definition514ActualComponentSet source.molecule source.previousLabels part)
          edge := by
    unfold MoleculeData.EdgeInMoleculeComponents
    rw [← raw.moleculeComponentEquiv_componentOfEdge]
    exact componentMem _
  constructor
  · intro internal endEdge incident
    have mapped := (iso.moleculeIso.dataIso.endIncident_iff link endEdge).mpr incident
    have selected := internal (raw.bottomEndEquiv endEdge) mapped
    exact (edgeMem endEdge.1).mp selected
  · intro internal endEdge incident
    obtain ⟨originalEnd, rfl⟩ := raw.bottomEndEquiv.surjective endEdge
    have originalIncident :=
      (iso.moleculeIso.dataIso.endIncident_iff link originalEnd).mp incident
    exact (edgeMem originalEnd.1).mpr (internal originalEnd originalIncident)

/-- Coverage of every original initial link by some canonical slot is
invariant under the existing marked isomorphism. No link is omitted or
renamed using a mere cardinality comparison. -/
theorem linksInternal_canonicalParts_iff
    (iso : Definition514MarkedExactFAtRootIso source target) :
    (∀ link : target.molecule.1.data.incidence.Link,
      ∃ part : Option (Definition514SingleRoot target.molecule target.previousLabels),
        target.molecule.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet target.molecule target.previousLabels part)
          link) ↔
      (∀ link : source.molecule.1.data.incidence.Link,
        ∃ part : Option (Definition514SingleRoot source.molecule source.previousLabels),
          source.molecule.1.data.InitialLinkInternalToMoleculeComponents
            (definition514ActualComponentSet source.molecule source.previousLabels part)
            link) := by
  constructor
  · intro covered link
    obtain ⟨targetPart, internal⟩ :=
      covered (iso.moleculeIso.dataIso.incidenceIso.linkEquiv link)
    obtain ⟨part, rfl⟩ := (Equiv.optionCongr iso.singleRootEquiv).surjective targetPart
    exact ⟨part, (iso.initialLinkInternal_canonicalPart_iff part link).mp internal⟩
  · intro covered targetLink
    obtain ⟨link, rfl⟩ := iso.moleculeIso.dataIso.incidenceIso.linkEquiv.surjective targetLink
    obtain ⟨part, internal⟩ := covered link
    exact ⟨part.map iso.singleRootEquiv,
      (iso.initialLinkInternal_canonicalPart_iff part link).mpr internal⟩

end

end Boltzmann.HardSphere.Definition514MarkedExactFAtRootIso
