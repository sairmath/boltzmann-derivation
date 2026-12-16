module

public import Boltzmann.HardSphere.Equation588InitialForestSummandBridge
public import Boltzmann.Molecule.InitialLinkEndpointIsomorphism
public import Boltzmann.Molecule.PhysicalLabelIsomorphism

/-!
# Exact initial-forest naturality under supported label preservation

Source: initial links and root-label equivalence in Definitions 3.1(3)
and 3.3, printed page 26; the literal forest L after (5.71), printed page
54; and the same L in (5.87), printed page 57, of the locked v3 paper.

The complete molecule-data isomorphism transports every actual link and
its full unordered line pair. The only labeling premise fixes labels on
source lines incident to an initial link. No root-label law, lowest-layer
condition, support equality, or target realization is assumed.

Each full label pair and the complete pair finset are preserved. The SAME
literal forest realizes the target exactly when it realizes the source.
Moreover, its actual edge-to-link equivalence commutes with the stored
link map; the target realization is derived from the source realization.

These claims retain diagonal pairs, shared endpoints, and every raw link
identity. Physical-label isomorphisms supply the supported label premise.
Bare root-label-only equivalence does not. No forest existence, full
(5.71) summation, source-quotient coherence, or (5.88) identity is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Actual bottom-end pair transport gives actual line-pair transport for
every raw link, including diagonal pairs and shared endpoints. -/
theorem equation571InitialLinkLines_map
    {source target : LabeledMolecule}
    (iso : MoleculeDataIso source.data target.data)
    (link : source.data.incidence.Link) :
    target.data.links.linkLines target.wellFormed.lineEndWellFormed
        (iso.incidenceIso.linkEquiv link) =
      Sym2.map iso.incidenceIso.lineEquiv
        (source.data.links.linkLines source.wellFormed.lineEndWellFormed link) :=
  (iso.incidenceIso.linkEnds_map_iff_linkLines_map
    source.data.links target.data.links
    source.wellFormed.lineEndWellFormed target.wellFormed.lineEndWellFormed link).mp
      (iso.linkEnds_map link)

/-- Labels are needed only on the actual source initial-link-incident
lines, not on arbitrary non-root lines. -/
theorem equation571InitialLinkLabelPair_map_of_incidentLabelPreservingIso
    {source target : LabeledMolecule}
    (iso : MoleculeDataIso source.data target.data)
    (labelMap : ∀ line, source.data.LineHasInitialLink source.wellFormed line →
      target.labels (iso.incidenceIso.lineEquiv line) = source.labels line)
    (link : source.data.incidence.Link) :
    equation571InitialLinkLabelPair target (iso.incidenceIso.linkEquiv link) =
      equation571InitialLinkLabelPair source link := by
  unfold equation571InitialLinkLabelPair
  rw [equation571InitialLinkLines_map iso, Sym2.map_map]
  apply Sym2.map_congr
  intro line incident
  exact labelMap line ⟨link, incident⟩

/-- The actual link equivalence transports the entire endpoint-pair
finset. No inference from a support or an aggregate count is made. -/
theorem equation571InitialLinkLabelPairs_eq_of_incidentLabelPreservingIso
    {source target : LabeledMolecule}
    (iso : MoleculeDataIso source.data target.data)
    (labelMap : ∀ line, source.data.LineHasInitialLink source.wellFormed line →
      target.labels (iso.incidenceIso.lineEquiv line) = source.labels line) :
    equation571InitialLinkLabelPairs target = equation571InitialLinkLabelPairs source := by
  classical
  ext pair
  unfold equation571InitialLinkLabelPairs
  constructor
  · intro belongs
    obtain ⟨targetLink, _mem, equal⟩ := Finset.mem_image.mp belongs
    obtain ⟨sourceLink, rfl⟩ := iso.incidenceIso.linkEquiv.surjective targetLink
    exact Finset.mem_image.mpr
      ⟨sourceLink, source.data.incidence.mem_linkFinset sourceLink,
        (equation571InitialLinkLabelPair_map_of_incidentLabelPreservingIso iso labelMap sourceLink).symm.trans equal⟩
  · intro belongs
    obtain ⟨sourceLink, _mem, equal⟩ := Finset.mem_image.mp belongs
    exact Finset.mem_image.mpr
      ⟨iso.incidenceIso.linkEquiv sourceLink,
        target.data.incidence.mem_linkFinset _,
        (equation571InitialLinkLabelPair_map_of_incidentLabelPreservingIso iso labelMap sourceLink).trans equal⟩

/-- The same literal forest realizes the target exactly when it realizes
the source. Neither realization direction is imposed as a premise. -/
theorem Equation571InitialForestSummand.realizes_iff_of_incidentLabelPreservingIso
    {source target : LabeledMolecule}
    (iso : MoleculeDataIso source.data target.data)
    (labelMap : ∀ line, source.data.LineHasInitialLink source.wellFormed line →
      target.labels (iso.incidenceIso.lineEquiv line) = source.labels line)
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0) :
    forest.Realizes target ↔ forest.Realizes source := by
  unfold Equation571InitialForestSummand.Realizes
  rw [equation571InitialLinkLabelPairs_eq_of_incidentLabelPreservingIso iso labelMap]

/-- The actual edge-to-link equivalence for the same literal forest
commutes with the molecule-data isomorphism. No edge or forest is reselected. -/
theorem Equation571InitialForestSummand.linkEquivOfRealizes_natural
    {source target : LabeledMolecule}
    (iso : MoleculeDataIso source.data target.data)
    (labelMap : ∀ line, source.data.LineHasInitialLink source.wellFormed line →
      target.labels (iso.incidenceIso.lineEquiv line) = source.labels line)
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (identification : forest.Realizes source) (edge : forest.Edge) :
    iso.incidenceIso.linkEquiv
        (forest.linkEquivOfRealizes source identification edge) =
      forest.linkEquivOfRealizes target
        ((Equation571InitialForestSummand.realizes_iff_of_incidentLabelPreservingIso iso labelMap forest).mpr
          identification) edge := by
  apply equation571InitialLinkLabelPair_injective target
  rw [equation571InitialLinkLabelPair_map_of_incidentLabelPreservingIso iso labelMap,
    forest.linkEquivOfRealizes_labelPair,
    forest.linkEquivOfRealizes_labelPair]

/-- Full physical-label preservation supplies the exact incident-label
premise for each actual initial link. -/
theorem equation571InitialLinkLabelPair_map_of_physicalIso
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (link : source.data.incidence.Link) :
    equation571InitialLinkLabelPair target (iso.dataIso.incidenceIso.linkEquiv link) =
      equation571InitialLinkLabelPair source link :=
  equation571InitialLinkLabelPair_map_of_incidentLabelPreservingIso iso.dataIso
    (fun line _incident => iso.label_map line) link

/-- Complete natural-label pair-finset equality under a physical-label
isomorphism, with the target finset on the left. -/
theorem equation571InitialLinkLabelPairs_eq_of_physicalIso
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    equation571InitialLinkLabelPairs target = equation571InitialLinkLabelPairs source :=
  equation571InitialLinkLabelPairs_eq_of_incidentLabelPreservingIso iso.dataIso
    (fun line _incident => iso.label_map line)

/-- Physical-label isomorphisms preserve realization of the same literal
forest on the same complete vertex carrier H0. -/
theorem Equation571InitialForestSummand.realizes_iff_of_physicalIso
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0) :
    forest.Realizes target ↔ forest.Realizes source :=
  Equation571InitialForestSummand.realizes_iff_of_incidentLabelPreservingIso iso.dataIso
    (fun line _incident => iso.label_map line) forest

end

end Boltzmann.HardSphere
