module

public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalLayers
public import Boltzmann.Molecule.ComponentRestrictionNaturality
public import Boltzmann.Molecule.Definition71IsomorphismInvariance

/-!
# Section 15 tree, file 9: the removal is a class operation

Locked source: arXiv:2408.07818v3, Definition 3.3 (printed page 26), the
author initial-gain correction C1729, and the removal on printed page 178.

The Chapter 15 count runs over gain-preserving Definition 3.3 classes. A
gain-preserving isomorphism `M ≃ M'` maps the isolated empty top roots of `M`
exactly onto those of `M'` (root status, top occurrence, emptiness, birth
layer, initial links and gain marks are all transported). Hence it maps the
kept complete components of `M` onto those of `M'`, and the existing
naturality of canonical complete-component restrictions gives an isomorphism
`M° ≃ M'°`. Root labels are compared on the root lines only, as Definition
3.3 requires; the gain ends are transported exactly (target R7).

Nonclaims: no count and no integral statement is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeRemoval

open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open Boltzmann.Estimates.Section15QuantitativeCount

noncomputable section

variable {first second : InitialGainMolecule} (iso : InitialGainMoleculeIso first second)

/-- The data isomorphism underlying a gain-preserving isomorphism. -/
abbrev dataIsoOf : MoleculeDataIso first.molecule.data second.molecule.data :=
  iso.moleculeIso.dataIso

/-! ## Isolated top roots are transported -/

theorem iso_top_cast :
    AtomLayer.cast (dataIsoOf iso).bounds_eq first.molecule.data.layers.bounds.top =
      second.molecule.data.layers.bounds.top := by
  apply Subtype.ext
  rw [AtomLayer.val_cast]
  exact (dataIsoOf iso).ellHi_eq

theorem iso_mem_atomsAt_top_iff (atom : first.molecule.data.incidence.Atom) :
    (dataIsoOf iso).incidenceIso.atomEquiv atom ∈
        second.molecule.data.layers.atomsAt second.molecule.data.layers.bounds.top ↔
      atom ∈ first.molecule.data.layers.atomsAt first.molecule.data.layers.bounds.top := by
  rw [LayerData.mem_atomsAt, LayerData.mem_atomsAt]
  constructor
  · intro equal
    apply Subtype.ext
    have values := congrArg Subtype.val equal
    rw [(dataIsoOf iso).atomLayer_map] at values
    exact values.trans (dataIsoOf iso).ellHi_eq.symm
  · intro equal
    apply Subtype.ext
    rw [(dataIsoOf iso).atomLayer_map, equal]
    exact (dataIsoOf iso).ellHi_eq

theorem iso_lineIntersects_top_iff (line : first.molecule.data.incidence.Line) :
    second.molecule.data.incidence.LineIntersectsAtomSet
        (second.molecule.data.layers.atomsAt second.molecule.data.layers.bounds.top)
        ((dataIsoOf iso).incidenceIso.lineEquiv line) ↔
      first.molecule.data.incidence.LineIntersectsAtomSet
        (first.molecule.data.layers.atomsAt first.molecule.data.layers.bounds.top) line := by
  constructor
  · rintro ⟨atom, member, on⟩
    obtain ⟨original, rfl⟩ := (dataIsoOf iso).incidenceIso.atomEquiv.surjective atom
    exact ⟨original, (iso_mem_atomsAt_top_iff iso original).mp member,
      ((dataIsoOf iso).incidenceIso.atomOnLine_iff original line).mp on⟩
  · rintro ⟨atom, member, on⟩
    exact ⟨(dataIsoOf iso).incidenceIso.atomEquiv atom, (iso_mem_atomsAt_top_iff iso atom).mpr member,
      ((dataIsoOf iso).incidenceIso.atomOnLine_iff atom line).mpr on⟩

theorem iso_lineHasGain_iff (line : first.molecule.data.incidence.Line) :
    second.gain.LineHasGain second.molecule.wellFormed
        ((dataIsoOf iso).incidenceIso.lineEquiv line) ↔
      first.gain.LineHasGain first.molecule.wellFormed line := by
  unfold InitialGainSet.LineHasGain
  have bottom := (dataIsoOf iso).incidenceIso.bottomEndOf_map
    first.molecule.wellFormed.lineEndWellFormed line
  change second.molecule.wellFormed.lineEndWellFormed.bottomEndOf
      ((dataIsoOf iso).incidenceIso.lineEquiv line) =
    (dataIsoOf iso).incidenceIso.bottomEndEquiv
      (first.molecule.wellFormed.lineEndWellFormed.bottomEndOf line) at bottom
  rw [bottom, ← iso.gain_map, Finset.mem_map]
  constructor
  · rintro ⟨other, member, same⟩
    rw [(dataIsoOf iso).incidenceIso.bottomEndEquiv.injective same] at member
    exact member
  · intro member
    exact ⟨_, member, rfl⟩

theorem iso_lineHasInitialSupport_iff (line : first.molecule.data.incidence.Line) :
    second.gain.LineHasInitialSupport second.molecule.wellFormed
        ((dataIsoOf iso).incidenceIso.lineEquiv line) ↔
      first.gain.LineHasInitialSupport first.molecule.wellFormed line := by
  unfold InitialGainSet.LineHasInitialSupport
  rw [(dataIsoOf iso).lineHasInitialLink_iff first.molecule.wellFormed second.molecule.wellFormed,
    iso_lineHasGain_iff iso]

/-- Isolated empty top roots correspond under a gain-preserving isomorphism. -/
theorem iso_isolated_iff (line : first.molecule.data.incidence.Line) :
    IsIsolatedTopRootLine second ((dataIsoOf iso).incidenceIso.lineEquiv line) ↔
      IsIsolatedTopRootLine first line := by
  unfold IsIsolatedTopRootLine
  have occurs := (dataIsoOf iso).lineOccursAt_iff line first.molecule.data.layers.bounds.top
  rw [iso_top_cast iso] at occurs
  rw [(dataIsoOf iso).isRootLine_iff, MoleculeData.isInducedEmptyLineAt_iff,
    MoleculeData.isInducedEmptyLineAt_iff, LayerData.mem_linesOccurringAt,
    LayerData.mem_linesOccurringAt, occurs, iso_lineIntersects_top_iff iso,
    (dataIsoOf iso).startLayer_map, ← (dataIsoOf iso).ellHi_eq, iso_lineHasInitialSupport_iff iso]

theorem iso_isoLines_map :
    (isoLines first).map (dataIsoOf iso).incidenceIso.lineEquiv.toEmbedding = isoLines second := by
  rw [isoLines_eq_filter, isoLines_eq_filter]
  ext line
  simp only [Finset.mem_map, Finset.mem_filter, RawIncidence.mem_lineFinset, true_and,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨original, isolated, rfl⟩
    exact (iso_isolated_iff iso original).mpr isolated
  · intro isolated
    obtain ⟨original, rfl⟩ := (dataIsoOf iso).incidenceIso.lineEquiv.surjective line
    exact ⟨original, (iso_isolated_iff iso original).mp isolated, rfl⟩

theorem iso_isoLines_card (iso : InitialGainMoleculeIso first second) :
    (isoLines first).card = (isoLines second).card := by
  rw [← iso_isoLines_map iso, Finset.card_map]

/-! ## Kept components are transported -/

/-- The second molecule relabeled through the isomorphism, so that the data
isomorphism preserves every physical label. -/
abbrev relabeledSecond : LabeledMolecule where
  data := second.molecule.data
  wellFormed := second.molecule.wellFormed
  labels := ⟨(dataIsoOf iso).incidenceIso.lineEquiv.symm.toEmbedding.trans
    first.molecule.labels.toEmbedding⟩

/-- The data isomorphism as a physical-label isomorphism onto the relabeled
second molecule. -/
def relabeledPhysicalIso : PhysicalLabeledMoleculeIso first.molecule (relabeledSecond iso) where
  dataIso := dataIsoOf iso
  label_map line := by
    change first.molecule.labels ((dataIsoOf iso).incidenceIso.lineEquiv.symm
      ((dataIsoOf iso).incidenceIso.lineEquiv line)) = first.molecule.labels line
    rw [Equiv.symm_apply_apply]

theorem iso_keptComponents_map :
    (keptComponents first).map (dataIsoOf iso).incidenceIso.moleculeComponentEquiv.toEmbedding =
      keptComponents second := by
  apply Finset.ext
  intro component
  rw [Finset.mem_map]
  constructor
  · rintro ⟨original, member, equal⟩
    obtain ⟨line, lineMember, lineEq⟩ := Finset.mem_image.mp member
    have notIsolated := (Finset.mem_filter.mp lineMember).2
    refine Finset.mem_image.mpr ⟨(dataIsoOf iso).incidenceIso.lineEquiv line,
      Finset.mem_filter.mpr ⟨RawIncidence.mem_lineFinset _ _, ?_⟩, ?_⟩
    · rw [iso_isolated_iff iso]
      exact notIsolated
    · rw [← equal, ← lineEq, Equiv.coe_toEmbedding,
        RawIncidenceIso.moleculeComponentEquiv_componentOfLine]
  · intro member
    obtain ⟨line, lineMember, lineEq⟩ := Finset.mem_image.mp member
    obtain ⟨original, rfl⟩ := (dataIsoOf iso).incidenceIso.lineEquiv.surjective line
    have notIsolated := (Finset.mem_filter.mp lineMember).2
    refine ⟨first.molecule.data.incidence.moleculeComponentOfLine
      first.molecule.wellFormed.lineEndWellFormed original,
      Finset.mem_image.mpr ⟨original, Finset.mem_filter.mpr ⟨RawIncidence.mem_lineFinset _ _, ?_⟩,
        rfl⟩, ?_⟩
    · rw [← iso_isolated_iff iso]
      exact notIsolated
    · rw [Equiv.coe_toEmbedding, RawIncidenceIso.moleculeComponentEquiv_componentOfLine]
      exact lineEq

/-! ## The isomorphism of the removals -/

/-- The restriction of `M'` to an arbitrary component set equal to the image
of the kept components of `M`. Generalizing the component set allows the
naturality isomorphism to be used without casts. -/
theorem removal_equivalent_aux
    (components : Finset second.molecule.data.incidence.MoleculeComponent)
    (image : (keptComponents first).map
        (dataIsoOf iso).incidenceIso.moleculeComponentEquiv.toEmbedding = components) :
    InitialGainMoleculeEquivalent (removal first)
      ⟨canonicalComponentRestrictionLabeledMolecule second.molecule components,
        (canonicalComponentRestrictionRealization second.molecule.wellFormed
          components).restrictInitialGain second.gain⟩ := by
  subst image
  let physical := relabeledPhysicalIso iso
  let natural := physical.canonicalComponentRestrictionPhysicalIso (keptComponents first)
  refine ⟨⟨⟨natural.dataIso, ?_⟩, ?_⟩⟩
  · -- Root labels: compare the two labelings of the second restriction on roots.
    intro line root
    have physicalLabel := natural.label_map line
    have targetRoot := (natural.dataIso.isRootLine_iff line).mpr root
    let target := natural.dataIso.incidenceIso.lineEquiv line
    let original := ((componentRestrictionLineNaming second.molecule.data second.molecule.wellFormed
      ((keptComponents first).map
        (dataIsoOf iso).incidenceIso.moleculeComponentEquiv.toEmbedding)).symm target).1
    have originalRoot : second.molecule.data.layers.IsRootLine original := targetRoot
    have back : first.molecule.data.layers.IsRootLine
        ((dataIsoOf iso).incidenceIso.lineEquiv.symm original) := by
      rw [← (dataIsoOf iso).isRootLine_iff, Equiv.apply_symm_apply]
      exact originalRoot
    have rootLabel := iso.moleculeIso.rootLabel_map _ back
    rw [Equiv.apply_symm_apply] at rootLabel
    change second.molecule.labels original = _
    rw [rootLabel]
    exact physicalLabel
  · -- Gains: the retained marks correspond.
    apply Finset.ext
    intro bottom
    rw [Finset.mem_map]
    constructor
    · rintro ⟨named, member, rfl⟩
      obtain ⟨retained, marked, rfl⟩ := Finset.mem_map.mp member
      have marked' := (ComponentRestrictionRealization.mem_retainedGainEnds _ _).mp marked
      refine Finset.mem_map.mpr ⟨physical.retainedBottomEndEquiv (keptComponents first) retained,
        (ComponentRestrictionRealization.mem_retainedGainEnds _ _).mpr ?_, ?_⟩
      · rw [PhysicalLabeledMoleculeIso.retainedBottomEndEquiv_val, ← iso.gain_map]
        exact Finset.mem_map_of_mem _ marked'
      · exact (physical.componentRestrictionIncidenceIso_bottomEndEquiv_naming
          (keptComponents first) retained).symm
    · intro member
      obtain ⟨retained, marked, rfl⟩ := Finset.mem_map.mp member
      obtain ⟨original, rfl⟩ :=
        (physical.retainedBottomEndEquiv (keptComponents first)).surjective retained
      have marked' := (ComponentRestrictionRealization.mem_retainedGainEnds _ _).mp marked
      rw [PhysicalLabeledMoleculeIso.retainedBottomEndEquiv_val, ← iso.gain_map,
        Finset.mem_map] at marked'
      obtain ⟨other, otherMember, same⟩ := marked'
      have equal : other = original.1 :=
        (dataIsoOf iso).incidenceIso.bottomEndEquiv.injective same
      refine ⟨bottomEndNaming first.molecule.wellFormed (keptComponents first) original,
        Finset.mem_map.mpr ⟨original,
          (ComponentRestrictionRealization.mem_retainedGainEnds _ _).mpr (equal ▸ otherMember),
          rfl⟩, ?_⟩
      exact physical.componentRestrictionIncidenceIso_bottomEndEquiv_naming
        (keptComponents first) original

/-- Target R7. -/
theorem removalClass : RemovalClass := by
  intro first second equivalent
  obtain ⟨iso⟩ := equivalent
  exact ⟨removal_equivalent_aux iso (keptComponents second) (iso_keptComponents_map iso),
    iso_isoLines_card iso⟩

end

end Boltzmann.Estimates.Section15QuantitativeTreeRemoval
