module

public import Boltzmann.Molecule.Equation588AdjacentInterface

/-!
# Author-corrected initial gain decoration

The correction recorded in C1729 keeps ordinary initial links and marks the
isolated vertices of the selected initial forest separately. A mark belongs
to an actual bottom end starting at layer one and cannot also be a link end.
This extension preserves the old molecule and its dynamics. The decoration
is part of the new source identity, and its isomorphisms transport every mark.
It does not assert an initial cumulant estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical
noncomputable section

/-- The selected isolated initial vertices, carried by actual bottom ends.
Unselected isolated bottom ends are not automatically included. -/
structure InitialGainSet (data : MoleculeData) where
  ends : Finset data.incidence.BottomEnd
  lowestLayer : ends.Nonempty → data.layers.bounds.ellLo = 1
  startsAtOne : ∀ edge ∈ ends, (data.layers.startLayerOfBottomEnd edge).1 = 1
  unlinked : ∀ edge ∈ ends, ∀ link, ¬ data.links.EndIncident link edge

namespace InitialGainSet

variable {data : MoleculeData}

/-- Old sources have the empty additional decoration. -/
def empty (data : MoleculeData) : InitialGainSet data where
  ends := ∅
  lowestLayer h := False.elim (Finset.not_nonempty_empty h)
  startsAtOne _ h := False.elim (Finset.notMem_empty _ h)
  unlinked _ h := False.elim (Finset.notMem_empty _ h)

/-- Exact pushforward along the old, already certified molecule isomorphism. -/
def map {target : MoleculeData} (gain : InitialGainSet data)
    (iso : MoleculeDataIso data target) : InitialGainSet target where
  ends := gain.ends.map iso.incidenceIso.bottomEndEquiv.toEmbedding
  lowestLayer h := by
    have inhabited : gain.ends.Nonempty := by
      obtain ⟨edge, belongs⟩ := h
      obtain ⟨old, member, _⟩ := Finset.mem_map.mp belongs
      exact ⟨old, member⟩
    rw [← iso.bounds_eq]
    exact gain.lowestLayer inhabited
  startsAtOne edge belongs := by
    obtain ⟨old, member, rfl⟩ := Finset.mem_map.mp belongs
    exact (iso.bottomEndStartLayer_map old).trans (gain.startsAtOne old member)
  unlinked edge belongs link incident := by
    obtain ⟨old, member, rfl⟩ := Finset.mem_map.mp belongs
    obtain ⟨oldLink, rfl⟩ := iso.incidenceIso.linkEquiv.surjective link
    exact gain.unlinked old member oldLink ((iso.endIncident_iff oldLink old).mp incident)

@[simp] theorem map_card {target : MoleculeData} (gain : InitialGainSet data)
    (iso : MoleculeDataIso data target) : (gain.map iso).ends.card = gain.ends.card :=
  Finset.card_map _

/-- Gain incidence uses the unique real bottom end of the line. -/
def LineHasGain (gain : InitialGainSet data) (wellFormed : data.WellFormed)
    (line : data.incidence.Line) : Prop :=
  wellFormed.lineEndWellFormed.bottomEndOf line ∈ gain.ends

/-- Total initial support has two disjoint origins: a link or a gain mark. -/
def LineHasInitialSupport (gain : InitialGainSet data) (wellFormed : data.WellFormed)
    (line : data.incidence.Line) : Prop :=
  data.LineHasInitialLink wellFormed line ∨ gain.LineHasGain wellFormed line

@[simp] theorem empty_lineHasInitialSupport (wellFormed : data.WellFormed)
    (line : data.incidence.Line) :
    (empty data).LineHasInitialSupport wellFormed line ↔
      data.LineHasInitialLink wellFormed line := by
  simp [LineHasInitialSupport, LineHasGain, empty]

/-- The link and gain branches cannot spend the same bottom end. -/
theorem not_linked_of_gain (gain : InitialGainSet data) (wellFormed : data.WellFormed)
    (line : data.incidence.Line) (member : gain.LineHasGain wellFormed line) :
    ¬ data.LineHasInitialLink wellFormed line := by
  rintro ⟨link, incident⟩
  obtain ⟨edge, atEdge, owner⟩ :=
    (data.links.lineIncident_iff_exists_end wellFormed.lineEndWellFormed link line).mp incident
  have same : edge = wellFormed.lineEndWellFormed.bottomEndOf line := by
    apply wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm.injective
    exact owner.trans (wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line).symm
  rw [same] at atEdge
  exact gain.unlinked _ member link atEdge

/-- Labels of selected gains, retaining the actual end-to-line ownership. -/
def labelSet (M : LabeledMolecule) (gain : InitialGainSet M.data) : Finset ℕ :=
  gain.ends.image (fun edge => M.labels (M.data.incidence.lineOfEdge edge.1))

/-- The H0 support used in the corrected bottom root-descent condition. -/
def supportLabelSet (M : LabeledMolecule) (gain : InitialGainSet M.data) : Finset ℕ :=
  initialLinkLabelSet M ∪ gain.labelSet M

@[simp] theorem empty_supportLabelSet (M : LabeledMolecule) :
    (empty M.data).supportLabelSet M = initialLinkLabelSet M := by
  simp [supportLabelSet, labelSet, empty]

end InitialGainSet

/-- The corrected source carries the decoration as data, not an external
integral parameter. Its unadorned molecule is exactly the old physical object. -/
structure InitialGainMolecule where
  molecule : LabeledMolecule
  gain : InitialGainSet molecule.data

/-- Original source isomorphism together with exact gain-set transport.
Thus quotienting cannot identify sources which differ only by their gains. -/
structure InitialGainMoleculeIso (source target : InitialGainMolecule) where
  moleculeIso : LabeledMoleculeIso source.molecule target.molecule
  gain_map : source.gain.ends.map moleculeIso.dataIso.incidenceIso.bottomEndEquiv.toEmbedding =
    target.gain.ends

theorem InitialGainMoleculeIso.gain_card {source target : InitialGainMolecule}
    (iso : InitialGainMoleculeIso source target) :
    source.gain.ends.card = target.gain.ends.card := by
  rw [← iso.gain_map, Finset.card_map]

end
end Boltzmann.Molecule
