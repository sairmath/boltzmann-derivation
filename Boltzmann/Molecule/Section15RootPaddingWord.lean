module

public import Boltzmann.Molecule.Section15RootPadding
public import Boltzmann.Molecule.Section15WordComponentBounds

/-!
# Root padding of the actual original-word component

Source: (5.96), printed pages 59--60 of arXiv:2408.07818v3. The component
is the canonical complete-component restriction already used by the
first-bad-prefix construction. Its labels below are read from the ORIGINAL
word particle through that exact restriction, using the paper's one-based
label convention. They are not chosen using a cardinality equality.

The resulting single-layer padded molecule has roots [s] and contains only
original particles when s <= N. Its clocks can be transported by the
actual atom equivalence in Section15RootPadding. No physical indicator,
prescribed-flow identity or earlier-layer splice is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical ComponentRestrictionConstruction
open scoped NNReal

variable {N : ℕ} (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (eventTime : Fin word.length → ℝ≥0)
  (bounded : ∀ event, eventTime event ≤ (ell : ℝ≥0) * tau.1)
  (chronological : StrictMono eventTime) (particle : Fin N)

local notation "source" => physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded
local notation "wf" => physicalCollisionWordMoleculeData_wellFormed word ell ellPositive tau eventTime bounded chronological
local notation "owner" => RawIncidence.moleculeComponentOfLine (physicalCollisionWordRawIncidence word)
  (MoleculeData.WellFormed.lineEndWellFormed wf) (physicalCollisionWordLineEquivIdentity word particle)
local notation "actual" => canonicalComponentRestrictionRealization wf (Singleton.singleton owner)
local notation "component" => section15WordComponentData word ell ellPositive tau eventTime bounded chronological particle

/-- The literal original physical particle labeling of the actual
component; the restriction decoder, not an arbitrary finite equivalence,
determines every particle. -/
def section15WordComponentLabeledMolecule : LabeledMolecule where
  data := component
  wellFormed := section15WordComponentData_wellFormed word ell ellPositive tau eventTime bounded
    chronological particle
  labels :=
    { toEmbedding :=
        { toFun := fun line =>
            ((physicalCollisionWordLineEquivIdentity word).symm
              ((actual).lineEquiv.symm line).1).val + 1
          inj' := by
            intro first second equal
            apply (actual).lineEquiv.symm.injective
            apply Subtype.ext
            apply (physicalCollisionWordLineEquivIdentity word).symm.injective
            apply Fin.ext
            exact Nat.add_right_cancel equal } }

theorem section15WordComponentLabeledMolecule_label
    (line : (component).incidence.Line) :
    (section15WordComponentLabeledMolecule word ell ellPositive tau eventTime bounded
      chronological particle).labels line =
        ((physicalCollisionWordLineEquivIdentity word).symm
          ((actual).lineEquiv.symm line).1).val + 1 := rfl

/-- No original event word has initial links, and the actual component
restriction cannot invent one. -/
theorem section15WordComponentLabeledMolecule_noLinks :
    (section15WordComponentLabeledMolecule word ell ellPositive tau eventTime bounded
      chronological particle).data.incidence.linkCount = 0 := by
  have empty : IsEmpty (component).incidence.Link :=
    ⟨fun link => (Identity.equivFin ((actual).linkEquiv.symm link).1).elim0⟩
  letI := empty
  exact (Identity.card (kind := .link) (count := (component).incidence.linkCount)).symm.trans
    (Fintype.card_of_isEmpty)

/-- The retained original labels are actual one-based labels in [N]. -/
theorem section15WordComponentLabeledMolecule_labels_subset :
    (section15WordComponentLabeledMolecule word ell ellPositive tau eventTime bounded
      chronological particle).labels.labelSet ⊆ paperParticleLabelSet N := by
  intro label member
  obtain ⟨line, rfl⟩ := LineLabeling.mem_labelSet _ _ |>.mp member
  rw [section15WordComponentLabeledMolecule_label]
  exact Finset.mem_Icc.mpr ⟨by omega, by
    have bound := ((physicalCollisionWordLineEquivIdentity word).symm
      ((actual).lineEquiv.symm line).1).isLt
    omega⟩

/-- Apply the genuine spectator construction to the SAME component.
The absolute output layer is supplied separately from the original
closed-layer bookkeeping; no atom clock is altered here. -/
def section15WordComponentRootPadding (outputLayer s : ℕ) : LabeledMolecule :=
  section15RootPadding
    (section15WordComponentLabeledMolecule word ell ellPositive tau eventTime bounded
      chronological particle) outputLayer (paperParticleLabelSet s)
    (section15WordComponentLabeledMolecule_noLinks word ell ellPositive tau eventTime bounded
      chronological particle)

theorem section15WordComponentRootPadding_roots (outputLayer s : ℕ) :
    (section15WordComponentRootPadding word ell ellPositive tau eventTime bounded chronological
      particle outputLayer s).labels.rootLabelSet
        (section15WordComponentRootPadding word ell ellPositive tau eventTime bounded chronological
          particle outputLayer s).data.layers = paperParticleLabelSet s :=
  section15RootPadding_paper_roots _ _ _ _

/-- Padded spectators remain original particles; even their labels are not
renumbered. The hypothesis s <= N is the actual root/ambient inclusion. -/
theorem section15WordComponentRootPadding_labels_subset (outputLayer s : ℕ) (roots : s ≤ N) :
    (section15WordComponentRootPadding word ell ellPositive tau eventTime bounded chronological
      particle outputLayer s).labels.labelSet ⊆ paperParticleLabelSet N := by
  change (section15RootPadding _ _ _ _).labels.labelSet ⊆ _
  rw [section15RootPadding_labelSet]
  apply Finset.union_subset
  · intro label member
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp member).1,
      (Finset.mem_Icc.mp member).2.trans roots⟩
  · exact section15WordComponentLabeledMolecule_labels_subset word ell ellPositive tau eventTime
      bounded chronological particle

/-- The actual original word-component size supplies the printed padded
3 Lambda cap, not a replacement whole-history particle count. -/
theorem section15WordComponentRootPadding_particle_count_le (outputLayer s Lambda : ℕ)
    (rootBound : s ≤ Lambda)
    (componentBound : Fintype.card ((orderedPhysicalCollisionWordGraph word).ComponentVertex
      ((orderedPhysicalCollisionWordGraph word).componentOf particle)) ≤ 2 * Lambda) :
    (section15WordComponentRootPadding word ell ellPositive tau eventTime bounded chronological
      particle outputLayer s).data.incidence.particleLineNumber ≤ 3 * Lambda := by
  apply section15RootPadding_paper_particle_count_le _ _ _ s Lambda rootBound
  change (component).incidence.particleLineNumber ≤ 2 * Lambda
  rw [section15WordComponentData_particle_count]
  exact componentBound

end
end Boltzmann.Molecule
