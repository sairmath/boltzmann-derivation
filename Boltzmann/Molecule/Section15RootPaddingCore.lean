module

public import Boltzmann.Molecule.DisjointUnion
public import Boltzmann.Molecule.PhysicalCollisionWordLayers

/-!
# Genuine one-layer roots and empty spectator particles

Source: the construction between (5.96) and (5.97), printed pages 59--60
of arXiv:2408.07818v3. A selected collision component is placed in the
single absolute layer ell, with its ORIGINAL particle labels. Precisely
the labels in H are roots. The spectator molecule below is the actual
empty collision word on H, not the reversed-lifespan `emptyLineData`.

These are structural constructions only. They do not identify a physical
trajectory with a prescribed flow, prove a reduction indicator, or splice
the exceptional layer onto earlier regular layers. The source raw
incidence and initial links of the component are unchanged; the link-free
condition is necessary to place it at an arbitrary positive layer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical
open scoped NNReal

/-- Put the SAME raw carrier in one layer, with exactly the selected
original labels assigned the root finish value. -/
def section15RootLayerData (M : LabeledMolecule) (ell : ℕ) (H : Finset ℕ) :
    MoleculeData where
  incidence := M.data.incidence
  layers :=
    { bounds := ⟨ell, ell, le_rfl⟩
      atomLayer := fun _ => ⟨ell, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
      startLayer := fun _ => ⟨ell, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
      finishLayer := fun line => if M.labels line ∈ H then .rootSentinel
        else .physical ⟨ell, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ }
  links := M.data.links

theorem section15RootLayerData_wellFormed (M : LabeledMolecule) (ell : ℕ)
    (H : Finset ℕ) (noLinks : M.data.incidence.linkCount = 0) :
    (section15RootLayerData M ell H).WellFormed := by
  have noLink (link : M.data.incidence.Link) : False := by
    have bound := (Identity.equivFin link).isLt
    omega
  refine
    { linePathWellFormed := M.wellFormed.linePathWellFormed
      atomsHaveTwoTopPorts := M.wellFormed.atomsHaveTwoTopPorts
      atomsHaveTwoBottomPorts := M.wellFormed.atomsHaveTwoBottomPorts
      parentAcyclic := M.wellFormed.parentAcyclic
      layerWellFormed := ⟨?_, ?_⟩
      initialLinkWellFormed := ⟨M.wellFormed.initialLinkWellFormed.linkEnds_injective,
        fun link => (noLink link).elim, fun link => (noLink link).elim⟩ }
  · intro _parent _child _related
    exact le_rfl
  · intro _atom line _incident
    constructor
    · exact le_rfl
    · change (if M.labels line ∈ H then FinishLayer.rootSentinel
        else FinishLayer.physical _).Contains _
      split <;> simp [FinishLayer.Contains, section15RootLayerData]

/-- Relayering and rerooting changes no raw atom, edge, port, line or
original particle label. -/
def section15RootLayerMolecule (M : LabeledMolecule) (ell : ℕ) (H : Finset ℕ)
    (noLinks : M.data.incidence.linkCount = 0) : LabeledMolecule where
  data := section15RootLayerData M ell H
  wellFormed := section15RootLayerData_wellFormed M ell H noLinks
  labels := M.labels

theorem section15RootLayerMolecule_root_iff (M : LabeledMolecule) (ell : ℕ)
    (H : Finset ℕ) (noLinks : M.data.incidence.linkCount = 0)
    (line : M.data.incidence.Line) :
    (section15RootLayerMolecule M ell H noLinks).data.layers.IsRootLine line ↔
      M.labels line ∈ H := by
  change (if M.labels line ∈ H then FinishLayer.rootSentinel
    else FinishLayer.physical _) = FinishLayer.rootSentinel ↔ _
  split <;> simp_all

theorem section15RootLayerMolecule_rootLabelSet (M : LabeledMolecule) (ell : ℕ)
    (H : Finset ℕ) (noLinks : M.data.incidence.linkCount = 0) :
    (section15RootLayerMolecule M ell H noLinks).labels.rootLabelSet
      (section15RootLayerMolecule M ell H noLinks).data.layers = H ∩ M.labels.labelSet := by
  ext label
  simp only [LineLabeling.mem_rootLabelSet, Finset.mem_inter, LineLabeling.mem_labelSet]
  constructor
  · rintro ⟨line, root, rfl⟩
    exact ⟨(section15RootLayerMolecule_root_iff M ell H noLinks line).mp root,
      line, rfl⟩
  · rintro ⟨member, line, equal⟩
    exact ⟨line, (section15RootLayerMolecule_root_iff M ell H noLinks line).mpr
      (equal ▸ member), equal⟩

/-- Every actual particle occurs in the one layer, including empty roots
and nonroot particles of the collision component. -/
theorem section15RootLayerMolecule_lineOccurs (M : LabeledMolecule) (ell : ℕ)
    (H : Finset ℕ) (noLinks : M.data.incidence.linkCount = 0)
    (line : M.data.incidence.Line) :
    (section15RootLayerMolecule M ell H noLinks).data.layers.LineOccursAt line
      (section15RootLayerMolecule M ell H noLinks).data.layers.bounds.top := by
  constructor
  · exact le_rfl
  · change (if M.labels line ∈ H then FinishLayer.rootSentinel
      else FinishLayer.physical _).Contains _
    split <;> simp [FinishLayer.Contains, LayerBounds.top, section15RootLayerMolecule,
      section15RootLayerData]

/-- The empty collision word is labeled by the original finite set H;
the canonical Fin names are not substituted for these particle labels. -/
def section15EmptyWordMolecule (H : Finset ℕ) : LabeledMolecule := by
  let word : List {pair : Fin H.card × Fin H.card // pair.1 ≠ pair.2} := []
  let tau : PositiveLayerWidth := ⟨1, by norm_num⟩
  let times : Fin word.length → ℝ≥0 := fun event => event.elim0
  let bounded : ∀ event, times event ≤ ((1 : ℕ) : ℝ≥0) * tau.1 := fun event => event.elim0
  refine
    { data := physicalCollisionWordMoleculeData word 1 le_rfl tau times bounded
      wellFormed := physicalCollisionWordMoleculeData_wellFormed word 1 le_rfl tau times
        bounded (by intro event; exact event.elim0)
      labels := ⟨⟨fun line =>
        (H.equivFin.symm ((physicalCollisionWordLineEquivIdentity word).symm line)).1,
        ?_⟩⟩ }
  intro first second equal
  apply (physicalCollisionWordLineEquivIdentity word).symm.injective
  apply H.equivFin.symm.injective
  exact Subtype.ext equal

theorem section15EmptyWordMolecule_labelSet (H : Finset ℕ) :
    (section15EmptyWordMolecule H).labels.labelSet = H := by
  ext label
  rw [LineLabeling.mem_labelSet]
  constructor
  · rintro ⟨line, rfl⟩
    exact (H.equivFin.symm
      ((physicalCollisionWordLineEquivIdentity []).symm line)).2
  · intro member
    refine ⟨physicalCollisionWordLineEquivIdentity [] (H.equivFin ⟨label, member⟩), ?_⟩
    change (H.equivFin.symm ((physicalCollisionWordLineEquivIdentity []).symm
      (physicalCollisionWordLineEquivIdentity [] (H.equivFin ⟨label, member⟩)))).1 = label
    simp only [Equiv.symm_apply_apply]

/-- True root spectators in the required absolute layer. -/
def section15RootSpectators (ell : ℕ) (H : Finset ℕ) : LabeledMolecule :=
  section15RootLayerMolecule (section15EmptyWordMolecule H) ell H rfl

theorem section15RootSpectators_labelSet (ell : ℕ) (H : Finset ℕ) :
    (section15RootSpectators ell H).labels.labelSet = H :=
  section15EmptyWordMolecule_labelSet H

theorem section15RootSpectators_rootLabelSet (ell : ℕ) (H : Finset ℕ) :
    (section15RootSpectators ell H).labels.rootLabelSet
      (section15RootSpectators ell H).data.layers = H := by
  rw [section15RootSpectators, section15RootLayerMolecule_rootLabelSet,
    section15EmptyWordMolecule_labelSet, Finset.inter_self]

theorem section15RootSpectators_counts (ell : ℕ) (H : Finset ℕ) :
    (section15RootSpectators ell H).data.incidence.atomCount = 0 ∧
      (section15RootSpectators ell H).data.incidence.lineCount = H.card ∧
      (section15RootSpectators ell H).data.incidence.linkCount = 0 :=
  ⟨rfl, rfl, rfl⟩

end
end Boltzmann.Molecule
