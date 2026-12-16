module

public import Boltzmann.Molecule.Section15RootPaddingCore
public import Boltzmann.Molecule.CumulantFormula

/-!
# Literal root padding of the selected collision component

Source: (5.96)--(5.97), printed pages 59--60 of arXiv:2408.07818v3.
The construction is the genuine disjoint union of the original component
and the empty-word particles H minus its original labels. All original
incidence identities embed explicitly; every atom is an original atom.
Its particle-label set is H union p(component), and its root set is H,
including when H is the literal paper set [s]. The printed 3 Lambda
particle cap is proved from the actual component bound 2 Lambda.

No indicator, physical realizability, or multi-layer truncation-class
membership is assumed or concluded. In particular the earlier regular
layer expansion and the exceptional temporal splice remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

/-- Exactly the missing original root labels, with no overlap between the
component and spectator summands. -/
theorem section15RootPadding_labels_disjoint (M : LabeledMolecule) (ell : ℕ)
    (H : Finset ℕ) (noLinks : M.data.incidence.linkCount = 0) :
    Disjoint (section15RootLayerMolecule M ell H noLinks).labels.labelSet
      (section15RootSpectators ell (H \ M.labels.labelSet)).labels.labelSet := by
  rw [section15RootSpectators_labelSet]
  exact Finset.disjoint_left.mpr (fun _ inside outside => (Finset.mem_sdiff.mp outside).2 inside)

/-- The actual one-layer padded molecule. The left summand keeps every
original atom, edge, port, line and label; only its layer/root data changes. -/
def section15RootPadding (M : LabeledMolecule) (ell : ℕ) (H : Finset ℕ)
    (noLinks : M.data.incidence.linkCount = 0) : LabeledMolecule :=
  LabeledMolecule.disjointUnion (section15RootLayerMolecule M ell H noLinks)
    (section15RootSpectators ell (H \ M.labels.labelSet)) rfl
    (section15RootPadding_labels_disjoint M ell H noLinks)

variable (M : LabeledMolecule) (ell : ℕ) (H : Finset ℕ)
variable (noLinks : M.data.incidence.linkCount = 0)

local notation "Spectators" => section15RootSpectators ell (H \ M.labels.labelSet)
local notation "Padded" => section15RootPadding M ell H noLinks
local notation "Core" => section15RootLayerMolecule M ell H noLinks

theorem section15RootPadding_labelSet :
    (Padded).labels.labelSet = H ∪ M.labels.labelSet := by
  change (LabeledMolecule.disjointUnion _ _ _ _).labels.labelSet = _
  rw [LabeledMolecule.disjointUnion_labelSet, section15RootSpectators_labelSet]
  change M.labels.labelSet ∪ (H \ M.labels.labelSet) = H ∪ M.labels.labelSet
  ext label
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

/-- Root status is the ORIGINAL label test, never a compressed Fin index. -/
theorem section15RootPadding_root_iff (line : (Padded).data.incidence.Line) :
    (Padded).data.layers.IsRootLine line ↔ (Padded).labels line ∈ H := by
  obtain ⟨source, rfl⟩ :=
    (RawIncidence.disjointUnionLineEquiv M.data.incidence (Spectators).data.incidence).surjective line
  cases source with
  | inl line =>
      change (MoleculeData.disjointUnionLayers (Core).data (Spectators).data rfl).IsRootLine
        (RawIncidence.inlLine _ _ line) ↔
          LabeledMolecule.disjointUnionLabeling (Core) (Spectators)
            (section15RootPadding_labels_disjoint M ell H noLinks)
            (RawIncidence.inlLine _ _ line) ∈ H
      simp only [LayerData.IsRootLine, MoleculeData.disjointUnionLayers_finishLayer_inl,
        LabeledMolecule.disjointUnionLabeling_inl]
      exact section15RootLayerMolecule_root_iff M ell H noLinks line
  | inr line =>
      have member : (Spectators).labels line ∈ H \ M.labels.labelSet := by
        have named := (Spectators).labels.mem_labelSet _ |>.mpr ⟨line, rfl⟩
        simpa only [section15RootSpectators_labelSet] using named
      have root : (Spectators).data.layers.IsRootLine line :=
        (section15RootLayerMolecule_root_iff _ ell _ rfl line).mpr member
      change (MoleculeData.disjointUnionLayers (Core).data (Spectators).data rfl).IsRootLine
        (RawIncidence.inrLine _ _ line) ↔
          LabeledMolecule.disjointUnionLabeling (Core) (Spectators)
            (section15RootPadding_labels_disjoint M ell H noLinks)
            (RawIncidence.inrLine _ _ line) ∈ H
      simp only [LayerData.IsRootLine, MoleculeData.disjointUnionLayers_finishLayer_inr,
        LabeledMolecule.disjointUnionLabeling_inr]
      exact iff_of_true root (Finset.mem_sdiff.mp member).1

theorem section15RootPadding_rootLabelSet :
    (Padded).labels.rootLabelSet (Padded).data.layers = H := by
  ext label
  rw [LineLabeling.mem_rootLabelSet]
  constructor
  · rintro ⟨line, root, rfl⟩
    exact (section15RootPadding_root_iff M ell H noLinks line).mp root
  · intro member
    have occurs : label ∈ (Padded).labels.labelSet := by
      rw [section15RootPadding_labelSet]
      exact Finset.mem_union_left _ member
    obtain ⟨line, equal⟩ := (Padded).labels.mem_labelSet label |>.mp occurs
    exact ⟨line, (section15RootPadding_root_iff M ell H noLinks line).mpr
      (equal ▸ member), equal⟩

/-- Every source line has its explicit coproduct embedding and exactly
its original particle label. -/
def section15RootPaddingLine : M.data.incidence.Line ↪ (Padded).data.incidence.Line :=
  RawIncidence.inlLine M.data.incidence (Spectators).data.incidence

theorem section15RootPaddingLine_label (line : M.data.incidence.Line) :
    (Padded).labels (section15RootPaddingLine M ell H noLinks line) = M.labels line :=
  LabeledMolecule.disjointUnion_label_inl (Core) (Spectators) _ _ line

/-- There are NO new atoms. This equivalence is the actual left inclusion. -/
def section15RootPaddingAtomEquiv : M.data.incidence.Atom ≃ (Padded).data.incidence.Atom := by
  letI : IsEmpty (Spectators).data.incidence.Atom :=
    ⟨fun atom => (Identity.equivFin atom).elim0⟩
  exact (Equiv.sumEmpty M.data.incidence.Atom (Spectators).data.incidence.Atom).symm.trans
    (RawIncidence.disjointUnionAtomEquiv M.data.incidence (Spectators).data.incidence)

theorem section15RootPaddingAtomEquiv_apply (atom : M.data.incidence.Atom) :
    section15RootPaddingAtomEquiv M ell H noLinks atom =
      RawIncidence.inlAtom M.data.incidence (Spectators).data.incidence atom := rfl

/-- The entire original port incidence commutes with the explicit
inclusions. Parallel edges and repeated collision atoms stay distinct. -/
theorem section15RootPadding_original_port (port : M.data.incidence.Port) :
    (Padded).data.incidence.portAtom (RawIncidence.inlPort _ _ port) =
        section15RootPaddingAtomEquiv M ell H noLinks (M.data.incidence.portAtom port) ∧
      (Padded).data.incidence.portEdge (RawIncidence.inlPort _ _ port) =
        RawIncidence.inlEdge _ _ (M.data.incidence.portEdge port) ∧
      (Padded).data.incidence.portSide (RawIncidence.inlPort _ _ port) =
        M.data.incidence.portSide port :=
  ⟨RawIncidence.disjointUnion_portAtom_inl _ _ port,
    RawIncidence.disjointUnion_portEdge_inl _ _ port,
    RawIncidence.disjointUnion_portSide_inl _ _ port⟩

theorem section15RootPadding_original_edge (edge : M.data.incidence.Edge) :
    (Padded).data.incidence.edgeForm (RawIncidence.inlEdge _ _ edge) =
        M.data.incidence.edgeForm edge ∧
      (Padded).data.incidence.lineOfEdge (RawIncidence.inlEdge _ _ edge) =
        section15RootPaddingLine M ell H noLinks (M.data.incidence.lineOfEdge edge) :=
  ⟨RawIncidence.disjointUnion_edgeForm_inl _ _ edge,
    RawIncidence.disjointUnion_lineOfEdge_inl _ _ edge⟩

/-- Any ORIGINAL atom clock is transported along the actual atom
equivalence and evaluated at the same atom; no time reversal or shift. -/
theorem section15RootPadding_original_time {Time : Type*}
    (time : M.data.incidence.Atom → Time) (atom : M.data.incidence.Atom) :
    (time ∘ (section15RootPaddingAtomEquiv M ell H noLinks).symm)
        (section15RootPaddingAtomEquiv M ell H noLinks atom) = time atom := by
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- Exact raw particle count of the ORIGINAL finite label union. -/
theorem section15RootPadding_particle_count :
    (Padded).data.incidence.particleLineNumber = (H ∪ M.labels.labelSet).card := by
  rw [← LineLabeling.card_labelSet (Padded).labels, section15RootPadding_labelSet]

theorem section15RootPadding_raw_counts :
    (Padded).data.incidence.atomCount = M.data.incidence.atomCount ∧
      (Padded).data.incidence.lineCount = M.data.incidence.lineCount +
        (H \ M.labels.labelSet).card ∧
      (Padded).data.incidence.linkCount = 0 := by
  change M.data.incidence.atomCount + 0 = M.data.incidence.atomCount ∧
    M.data.incidence.lineCount + (H \ M.labels.labelSet).card = _ ∧
    M.data.incidence.linkCount + 0 = 0
  simp only [Nat.add_zero, noLinks, and_self]

/-- The bound uses actual spectators, so it is 3 Lambda, not the selected
component's smaller 2 Lambda bound. -/
theorem section15RootPadding_particle_count_le (Lambda : ℕ)
    (rootsBound : H.card ≤ Lambda)
    (componentBound : M.data.incidence.particleLineNumber ≤ 2 * Lambda) :
    (Padded).data.incidence.particleLineNumber ≤ 3 * Lambda := by
  rw [section15RootPadding_particle_count]
  have unionBound := Finset.card_union_le H M.labels.labelSet
  rw [LineLabeling.card_labelSet] at unionBound
  omega

/-- The literal equation-(3.20) root fiber [s] is preserved, while every
nonroot particle retains its original label as well. -/
theorem section15RootPadding_paper_roots (s : ℕ) :
    (section15RootPadding M ell (paperParticleLabelSet s) noLinks).labels.rootLabelSet
      (section15RootPadding M ell (paperParticleLabelSet s) noLinks).data.layers =
        paperParticleLabelSet s :=
  section15RootPadding_rootLabelSet M ell (paperParticleLabelSet s) noLinks

theorem section15RootPadding_paper_particle_count_le (s Lambda : ℕ)
    (rootsBound : s ≤ Lambda)
    (componentBound : M.data.incidence.particleLineNumber ≤ 2 * Lambda) :
    (section15RootPadding M ell (paperParticleLabelSet s) noLinks).data.incidence.particleLineNumber ≤
      3 * Lambda := by
  exact section15RootPadding_particle_count_le M ell (paperParticleLabelSet s) noLinks
    Lambda (by simpa [paperParticleLabelSet] using rootsBound) componentBound

end
end Boltzmann.Molecule
