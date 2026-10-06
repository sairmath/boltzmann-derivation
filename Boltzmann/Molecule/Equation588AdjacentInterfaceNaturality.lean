module

public import Boltzmann.Molecule.Equation588AdjacentInterface
public import Boltzmann.Molecule.PhysicalLabelIsomorphism

/-!
# Exact adjacent-interface naturality under supported label preservation

Source: root-label equivalence in Definition 3.3, printed page 26; the
literal same-label matching between (5.87) and (5.88) and Figure 11,
printed pages 57--58, of the locked arXiv:2408.07818v3 paper.

The left map preserves root labels. The right map is an actual
MoleculeDataIso with an explicit label law ONLY on source lines carrying
labels in H. Source H coverage and target label injectivity derive both
directions of interface membership, not just a map into the target.

The resulting equivalence restricts the actual stored line map. Both raw
line and full restricted-line matching commute. Physical-label-preserving
isomorphisms discharge the explicit supported label law.

The four source/target root-set and coverage certificates specify the two
existing interfaces being compared. No extra target coverage is needed for
the incoming carrier equivalence itself. Bare Definition-3.3 equivalence
does not supply the right incoming-label law. This is input-level naturality,
not arbitrary source-class descent or the complete (5.88) identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace LineLabeling

/-- One-way label preservation on the source interface, together with
complete source label coverage, gives the exact membership equivalence. -/
theorem linesLabeledBy_map_mem_iff_of_labelPreservingOn
    {source target : LabeledMolecule}
    (iso : MoleculeDataIso source.data target.data)
    (H : Finset ℕ) (hsource : H ⊆ source.labels.labelSet)
    (hlabels : ∀ line : source.data.incidence.Line,
      source.labels line ∈ H →
      target.labels (iso.incidenceIso.lineEquiv line) =
        source.labels line)
    (line : source.data.incidence.Line) :
    iso.incidenceIso.lineEquiv line ∈ target.labels.linesLabeledBy H ↔
      line ∈ source.labels.linesLabeledBy H := by
  rw [target.labels.mem_linesLabeledBy, source.labels.mem_linesLabeledBy]
  constructor
  · intro htarget
    obtain ⟨preimage, hpreimage⟩ :=
      (source.labels.mem_labelSet
        (target.labels (iso.incidenceIso.lineEquiv line))).mp
          (hsource htarget)
    have hpreimageH : source.labels preimage ∈ H := by
      rw [hpreimage]
      exact htarget
    have hmapped : iso.incidenceIso.lineEquiv preimage =
        iso.incidenceIso.lineEquiv line :=
      target.labels.injective ((hlabels preimage hpreimageH).trans hpreimage)
    have heq : preimage = line := iso.incidenceIso.lineEquiv.injective hmapped
    exact heq ▸ hpreimageH
  · intro hline
    rw [hlabels line hline]
    exact hline

/-- Restrict the actual stored line equivalence to the complete literal
interface pullbacks, using derived membership reflection. -/
def linesLabeledByLineEquivOfLabelPreservingOn
    {source target : LabeledMolecule}
    (iso : MoleculeDataIso source.data target.data)
    (H : Finset ℕ) (hsource : H ⊆ source.labels.labelSet)
    (hlabels : ∀ line : source.data.incidence.Line,
      source.labels line ∈ H →
      target.labels (iso.incidenceIso.lineEquiv line) =
        source.labels line) :
    {line : source.data.incidence.Line // line ∈ source.labels.linesLabeledBy H} ≃
      {line : target.data.incidence.Line // line ∈ target.labels.linesLabeledBy H} :=
  Equiv.subtypeEquiv iso.incidenceIso.lineEquiv fun line =>
    (linesLabeledBy_map_mem_iff_of_labelPreservingOn iso H hsource hlabels line).symm

/-- The restricted equivalence keeps the exact underlying line map. -/
@[simp] theorem linesLabeledByLineEquivOfLabelPreservingOn_apply_val
    {source target : LabeledMolecule}
    (iso : MoleculeDataIso source.data target.data)
    (H : Finset ℕ) (hsource : H ⊆ source.labels.labelSet)
    (hlabels : ∀ line : source.data.incidence.Line,
      source.labels line ∈ H →
      target.labels (iso.incidenceIso.lineEquiv line) =
        source.labels line)
    (line : {line : source.data.incidence.Line //
      line ∈ source.labels.linesLabeledBy H}) :
    (linesLabeledByLineEquivOfLabelPreservingOn iso H hsource hlabels line).1 =
      iso.incidenceIso.lineEquiv line.1 :=
  rfl

/-- Same-label matching commutes with the actual left and right molecule
isomorphisms when the right source-interface labels are preserved. -/
theorem adjacentInterfaceLineEquiv_natural
    {left right left' right' : LabeledMolecule}
    (leftIso : LabeledMoleculeIso left left')
    (rightIso : MoleculeDataIso right.data right'.data)
    (H : Finset ℕ)
    (hleft : left.labels.rootLabelSet left.data.layers = H)
    (hright : H ⊆ right.labels.labelSet)
    (hleft' : left'.labels.rootLabelSet left'.data.layers = H)
    (hright' : H ⊆ right'.labels.labelSet)
    (hlabels : ∀ line : right.data.incidence.Line,
      right.labels line ∈ H →
      right'.labels (rightIso.incidenceIso.lineEquiv line) =
        right.labels line)
    (line : RootLine left.data.layers) :
    rightIso.incidenceIso.lineEquiv
        ((adjacentInterfaceLineEquiv left right H hleft hright line).1) =
      (adjacentInterfaceLineEquiv left' right' H hleft' hright'
        (leftIso.dataIso.rootLineEquiv line)).1 := by
  apply right'.labels.injective
  have hmatched : right.labels
      ((adjacentInterfaceLineEquiv left right H hleft hright line).1) ∈ H :=
    (right.labels.mem_linesLabeledBy H _).mp
      (adjacentInterfaceLineEquiv left right H hleft hright line).2
  rw [hlabels _ hmatched, adjacentInterfaceLineEquiv_label,
    adjacentInterfaceLineEquiv_label]
  exact (leftIso.rootLabel_map line.1 line.2).symm

/-- The naturality square also holds on the exact restricted line carriers,
not merely after forgetting their interface-membership certificates. -/
theorem adjacentInterfaceLineEquiv_natural_subtype
    {left right left' right' : LabeledMolecule}
    (leftIso : LabeledMoleculeIso left left')
    (rightIso : MoleculeDataIso right.data right'.data)
    (H : Finset ℕ)
    (hleft : left.labels.rootLabelSet left.data.layers = H)
    (hright : H ⊆ right.labels.labelSet)
    (hleft' : left'.labels.rootLabelSet left'.data.layers = H)
    (hright' : H ⊆ right'.labels.labelSet)
    (hlabels : ∀ line : right.data.incidence.Line,
      right.labels line ∈ H →
      right'.labels (rightIso.incidenceIso.lineEquiv line) =
        right.labels line)
    (line : RootLine left.data.layers) :
    linesLabeledByLineEquivOfLabelPreservingOn rightIso H hright hlabels
        (adjacentInterfaceLineEquiv left right H hleft hright line) =
      adjacentInterfaceLineEquiv left' right' H hleft' hright'
        (leftIso.dataIso.rootLineEquiv line) := by
  apply Subtype.ext
  exact adjacentInterfaceLineEquiv_natural leftIso rightIso H
    hleft hright hleft' hright' hlabels line

/-- Physical-label-preserving isomorphisms supply the incoming-label law.
The explicit forgetful map supplies the genuine root-only isomorphisms. -/
theorem adjacentInterfaceLineEquiv_natural_of_physicalIso
    {left right left' right' : LabeledMolecule}
    (leftIso : PhysicalLabeledMoleculeIso left left')
    (rightIso : PhysicalLabeledMoleculeIso right right')
    (H : Finset ℕ)
    (hleft : left.labels.rootLabelSet left.data.layers = H)
    (hright : H ⊆ right.labels.labelSet)
    (hleft' : left'.labels.rootLabelSet left'.data.layers = H)
    (hright' : H ⊆ right'.labels.labelSet)
    (line : RootLine left.data.layers) :
    rightIso.dataIso.incidenceIso.lineEquiv
        ((adjacentInterfaceLineEquiv left right H hleft hright line).1) =
      (adjacentInterfaceLineEquiv left' right' H hleft' hright'
        (leftIso.dataIso.rootLineEquiv line)).1 :=
  adjacentInterfaceLineEquiv_natural
    leftIso.toLabeledMoleculeIso rightIso.dataIso H
    hleft hright hleft' hright' (fun matched _ => rightIso.label_map matched) line

end LineLabeling

end

end Boltzmann.Molecule
