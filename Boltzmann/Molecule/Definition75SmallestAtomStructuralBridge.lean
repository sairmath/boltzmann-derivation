module

public import Boltzmann.Molecule.Definition75AtomKindRetag
public import Boltzmann.Molecule.Definition75SmallestOAtomInheritedSchedule

/-!
# Proposition 7.5: the kind-neutral smallest-atom structural bridge

Locked source: arXiv:2408.07818v3, Proposition 7.5, proof part 3,
printed pages 65--67.

This module packages the smallest-atom structural operation with
the original removed C/O kind retained. Canonical O-surgery is invoked only
on the explicitly retagged source. The exact retained-atom equivalence then
returns original-source statements for the inherited target schedule,
chronological order, parent relation, and layers.

The certificate remains an `ODeletion` from the retagged source. This file
does not assert an O-deletion from a source whose removed atom is C, identify
collision and overlap kernels, compare trajectory indicators, or prove
equations (7.13)/(7.15) or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

/-- Kind-neutral source data for the smallest-atom step in Proposition 7.5.
Unlike `Definition75SmallestOAtomRemovalInput`, this record imposes no kind
condition on the atom at schedule index zero. -/
structure Definition75SmallestAtomRemovalInput (source : MoleculeData) where
  wellFormed : source.WellFormed
  full : source.IsFull
  schedule : source.incidence.Definition73AtomLinearization
  index : Fin source.incidence.atomCount
  index_zero : index.1 = 0

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- The literal atom at the supplied zero schedule index. -/
def currentAtom : source.incidence.Atom :=
  input.schedule.atomAt input.index

@[simp] theorem currentAtom_eq_atomAt :
    input.currentAtom = input.schedule.atomAt input.index :=
  rfl

/-- The original collision/overlap kind of the atom being removed. This is
kept independently of the structural O-retag used to invoke canonical
surgery. -/
def removedKind : AtomKind :=
  source.incidence.atomKind input.currentAtom

@[simp] theorem removedKind_eq_source_atomKind :
    input.removedKind = source.incidence.atomKind input.currentAtom :=
  rfl

/-- The kind-retagged source on which the existing smallest-O boundary can be
invoked. -/
def retaggedSource : MoleculeData :=
  source.definition75RetagAtomToO input.currentAtom

@[simp] theorem retaggedSource_incidence :
    input.retaggedSource.incidence =
      source.incidence.definition75RetagAtomToO input.currentAtom :=
  rfl

/-- The literal source Definition-7.3 atom equivalence, transported to the
retagged source. -/
def retaggedSchedule :
    input.retaggedSource.incidence.Definition73AtomLinearization :=
  input.schedule.definition75RetagAtomToO input.currentAtom

@[simp] theorem retaggedSchedule_atomAt :
    input.retaggedSchedule.atomAt = input.schedule.atomAt :=
  rfl

@[simp] theorem retaggedSchedule_atomAt_apply
    (index : Fin source.incidence.atomCount) :
    input.retaggedSchedule.atomAt index = input.schedule.atomAt index :=
  rfl

@[simp] theorem retaggedSchedule_indexOf
    (atom : source.incidence.Atom) :
    input.retaggedSchedule.indexOf atom = input.schedule.indexOf atom :=
  rfl

@[simp] theorem retaggedSource_currentAtom_isO :
    input.retaggedSource.incidence.atomKind input.currentAtom = .O := by
  simp [retaggedSource]

/-- Exact terminal conversion to the already verified smallest-O structural
boundary. Its source is explicitly the retagged molecule, not the original
molecule. -/
def toRetaggedSmallestOAtomRemovalInput :
    Definition75SmallestOAtomRemovalInput input.retaggedSource where
  wellFormed := input.wellFormed.definition75RetagAtomToO input.currentAtom
  full := input.full.definition75RetagAtomToO input.currentAtom
  schedule := input.retaggedSchedule
  index := input.index
  index_zero := input.index_zero
  atom_isO := by
    rw [input.retaggedSchedule_atomAt_apply input.index]
    exact input.retaggedSource_currentAtom_isO

@[simp] theorem toRetaggedSmallestOAtomRemovalInput_schedule :
    input.toRetaggedSmallestOAtomRemovalInput.schedule =
      input.retaggedSchedule :=
  rfl

@[simp] theorem toRetaggedSmallestOAtomRemovalInput_schedule_atomAt :
    input.toRetaggedSmallestOAtomRemovalInput.schedule.atomAt =
      input.schedule.atomAt :=
  rfl

@[simp] theorem toRetaggedSmallestOAtomRemovalInput_index :
    input.toRetaggedSmallestOAtomRemovalInput.index = input.index :=
  rfl

@[simp] theorem toRetaggedSmallestOAtomRemovalInput_currentAtom :
    input.toRetaggedSmallestOAtomRemovalInput.currentAtom =
      input.currentAtom :=
  rfl

@[simp] theorem toRetaggedSmallestOAtomRemovalInput_current_atom_isO :
    input.retaggedSource.incidence.atomKind
        input.toRetaggedSmallestOAtomRemovalInput.currentAtom = .O :=
  input.toRetaggedSmallestOAtomRemovalInput.atom_isO

/-- The canonical deletion result supplied by the existing smallest-O
boundary. Its source is definitionally `retaggedSource`; this does not state
an `ODeletion` from the original source. -/
noncomputable def deletionResult :
    ODeletionAtSiteResult input.retaggedSource
      input.toRetaggedSmallestOAtomRemovalInput.site :=
  input.toRetaggedSmallestOAtomRemovalInput.deletionResult

/-- The canonical target produced from the explicitly retagged source. -/
noncomputable def deletionTarget : MoleculeData :=
  input.deletionResult.target

/-- The certified deletion, with its retagged source visible in the type. -/
noncomputable def deletion :
    ODeletion input.retaggedSource input.deletionTarget :=
  input.deletionResult.deletion

@[simp] theorem deletionResult_site :
    input.deletionResult.deletion.site =
      input.toRetaggedSmallestOAtomRemovalInput.site :=
  input.toRetaggedSmallestOAtomRemovalInput.deletionResult_site

@[simp] theorem deletion_site_atom :
    input.deletion.site.atom = input.currentAtom := by
  calc
    input.deletion.site.atom =
        input.toRetaggedSmallestOAtomRemovalInput.site.atom :=
      congrArg ODeletionSite.atom input.deletionResult_site
    _ = input.toRetaggedSmallestOAtomRemovalInput.currentAtom :=
      input.toRetaggedSmallestOAtomRemovalInput.site_atom
    _ = input.currentAtom :=
      input.toRetaggedSmallestOAtomRemovalInput_currentAtom

/-- The canonical target is structurally well formed. -/
theorem deletionTarget_wellFormed : input.deletionTarget.WellFormed :=
  input.deletionResult.target_wellFormed

/-- The canonical target remains full. -/
theorem deletionTarget_isFull : input.deletionTarget.IsFull :=
  input.toRetaggedSmallestOAtomRemovalInput.deletionTarget_isFull

/-- The kind-neutral removal decreases the original source atom count by
exactly one. -/
theorem deletionTarget_atomCount :
    input.deletionTarget.incidence.atomCount =
      source.incidence.atomCount - 1 :=
  input.toRetaggedSmallestOAtomRemovalInput.deletionTarget_atomCount

/-- The exact one-atom equation gives strict descent from the original source
atom count. -/
theorem deletionTarget_atomCount_lt :
    input.deletionTarget.incidence.atomCount < source.incidence.atomCount :=
  input.toRetaggedSmallestOAtomRemovalInput.deletionTarget_atomCount_lt

/-- A literal original atom distinct from the current atom, viewed as a
retained atom of the retagged-source deletion. -/
def retainedAtom (atom : source.incidence.Atom)
    (hne : atom ≠ input.currentAtom) :
    RetainedODeletionAtom input.deletion.site :=
  ⟨atom, by
    rw [input.deletion_site_atom]
    exact hne⟩

@[simp] theorem retainedAtom_val (atom : source.incidence.Atom)
    (hne : atom ≠ input.currentAtom) :
    (input.retainedAtom atom hne).1 = atom :=
  rfl

/-- The target identity of a retained original atom. -/
def targetAtomOfRetained (atom : source.incidence.Atom)
    (hne : atom ≠ input.currentAtom) : input.deletionTarget.incidence.Atom :=
  input.deletion.atomEquiv (input.retainedAtom atom hne)

/-- Every retained target atom keeps its original source kind. The first
step uses the deletion's kind map on the retagged source; the second uses the
off-current retag equation. -/
theorem deletionTarget_atomKind_targetAtomOfRetained
    (atom : source.incidence.Atom) (hne : atom ≠ input.currentAtom) :
    input.deletionTarget.incidence.atomKind
        (input.targetAtomOfRetained atom hne) =
      source.incidence.atomKind atom := by
  calc
    input.deletionTarget.incidence.atomKind
          (input.targetAtomOfRetained atom hne) =
        input.retaggedSource.incidence.atomKind atom :=
      input.deletion.atomKind_map (input.retainedAtom atom hne)
    _ = source.incidence.atomKind atom := by
      exact source.definition75RetagAtomToO_atomKind_of_ne
        input.currentAtom atom hne

/-- Original source atoms other than the removed literal atom are exactly
the target atoms. The map is the canonical deletion equivalence composed
with the identity on retained source atom values. -/
def retainedAtomEquiv :
    {atom : source.incidence.Atom // atom ≠ input.currentAtom} ≃
      input.deletionTarget.incidence.Atom where
  toFun atom := input.targetAtomOfRetained atom.1 atom.2
  invFun atom := ⟨(input.deletion.atomEquiv.symm atom).1, by
    intro heq
    apply (input.deletion.atomEquiv.symm atom).2
    exact heq.trans input.deletion_site_atom.symm⟩
  left_inv atom := by
    apply Subtype.ext
    exact congrArg Subtype.val
      (input.deletion.atomEquiv.symm_apply_apply
        (input.retainedAtom atom.1 atom.2))
  right_inv atom :=
    input.deletion.atomEquiv.apply_symm_apply atom

@[simp] theorem retainedAtomEquiv_apply
    (atom : {atom : source.incidence.Atom // atom ≠ input.currentAtom}) :
    input.retainedAtomEquiv atom =
      input.targetAtomOfRetained atom.1 atom.2 :=
  rfl

@[simp] theorem retainedAtomEquiv_symm_apply_val
    (atom : input.deletionTarget.incidence.Atom) :
    (input.retainedAtomEquiv.symm atom).1 =
      (input.deletion.atomEquiv.symm atom).1 :=
  rfl

/-- The target keeps the original kind at each exact retained preimage. -/
theorem deletionTarget_atomKind_eq_source
    (atom : input.deletionTarget.incidence.Atom) :
    input.deletionTarget.incidence.atomKind atom =
      source.incidence.atomKind (input.retainedAtomEquiv.symm atom).1 := by
  have h := input.deletionTarget_atomKind_targetAtomOfRetained
    (input.retainedAtomEquiv.symm atom).1
    (input.retainedAtomEquiv.symm atom).2
  change input.deletionTarget.incidence.atomKind
      (input.retainedAtomEquiv (input.retainedAtomEquiv.symm atom)) = _ at h
  simpa only [Equiv.apply_symm_apply] using h

/-- The original source atom count is a successor of the target count. -/
theorem deletionTarget_atomCount_add_one :
    input.deletionTarget.incidence.atomCount + 1 =
      source.incidence.atomCount :=
  input.toRetaggedSmallestOAtomRemovalInput.deletionTarget_atomCount_add_one

/-- Exact positive source indices, with the original removed index excluded. -/
def positiveSourceIndexOrderIso :
    Fin input.deletionTarget.incidence.atomCount ≃o
      {index : Fin source.incidence.atomCount // index ≠ input.index} :=
  input.toRetaggedSmallestOAtomRemovalInput.positiveSourceIndexOrderIso

@[simp] theorem positiveSourceIndexOrderIso_apply_val
    (index : Fin input.deletionTarget.incidence.atomCount) :
    ((input.positiveSourceIndexOrderIso index).1).1 = index.1 + 1 :=
  rfl

/-- The inherited schedule on the actual deletion target. -/
def inheritedTargetSchedule :
    input.deletionTarget.incidence.Definition73AtomLinearization :=
  input.toRetaggedSmallestOAtomRemovalInput.inheritedTargetSchedule

/-- Each target schedule atom comes from the corresponding literal positive
source schedule atom under the original-source retained equivalence. -/
@[simp] theorem retainedAtomEquiv_symm_inheritedTargetSchedule_atomAt
    (index : Fin input.deletionTarget.incidence.atomCount) :
    (input.retainedAtomEquiv.symm
      (input.inheritedTargetSchedule.atomAt index)).1 =
        input.schedule.atomAt (input.positiveSourceIndexOrderIso index).1 :=
  input.toRetaggedSmallestOAtomRemovalInput.atomEquiv_symm_inheritedTargetSchedule_atomAt index

/-- The target schedule index is the exact source schedule index minus one. -/
@[simp] theorem inheritedTargetSchedule_indexOf_add_one
    (atom : input.deletionTarget.incidence.Atom) :
    (input.inheritedTargetSchedule.indexOf atom).1 + 1 =
      (input.schedule.indexOf (input.retainedAtomEquiv.symm atom).1).1 :=
  input.toRetaggedSmallestOAtomRemovalInput.inheritedTargetSchedule_indexOf_add_one atom

/-- Chronological order on the target is precisely original source order
restricted through the retained-atom equivalence. -/
theorem inheritedTargetSchedule_before_iff
    (first second : input.deletionTarget.incidence.Atom) :
    input.inheritedTargetSchedule.Before first second ↔
      input.schedule.Before
        (input.retainedAtomEquiv.symm first).1
        (input.retainedAtomEquiv.symm second).1 :=
  input.toRetaggedSmallestOAtomRemovalInput.inheritedTargetSchedule_before_iff first second

/-- Every target parent step reflects to one original source parent step. -/
theorem deletionTarget_parent_reflects
    {targetParent targetChild : input.deletionTarget.incidence.Atom}
    (hparent : input.deletionTarget.incidence.Parent targetParent targetChild) :
    source.incidence.Parent
      (input.retainedAtomEquiv.symm targetParent).1
      (input.retainedAtomEquiv.symm targetChild).1 :=
  input.toRetaggedSmallestOAtomRemovalInput.deletionTarget_parent_reflects
    hparent

/-- Nonempty target ancestor paths reflect to original source ancestor paths. -/
theorem deletionTarget_precedes_reflects
    {targetChild targetParent : input.deletionTarget.incidence.Atom}
    (hprecedes : input.deletionTarget.incidence.Precedes targetChild targetParent) :
    source.incidence.Precedes
      (input.retainedAtomEquiv.symm targetChild).1
      (input.retainedAtomEquiv.symm targetParent).1 :=
  input.toRetaggedSmallestOAtomRemovalInput.deletionTarget_precedes_reflects
    hprecedes

/-- Source and target layer bounds agree exactly. -/
theorem deletionTarget_bounds_eq :
    source.layers.bounds = input.deletionTarget.layers.bounds :=
  input.deletion.bounds_eq

/-- Exact layer transport from every retained original source atom. -/
theorem deletionTarget_atomLayer_retainedAtomEquiv
    (atom : {atom : source.incidence.Atom // atom ≠ input.currentAtom}) :
    input.deletionTarget.layers.atomLayer (input.retainedAtomEquiv atom) =
      AtomLayer.cast input.deletionTarget_bounds_eq
        (source.layers.atomLayer atom.1) :=
  input.deletion.atomLayer_map (input.retainedAtom atom.1 atom.2)

/-- The layer number of each target atom equals that of its original
source preimage. -/
theorem deletionTarget_atomLayer_val
    (atom : input.deletionTarget.incidence.Atom) :
    (input.deletionTarget.layers.atomLayer atom).1 =
      (source.layers.atomLayer (input.retainedAtomEquiv.symm atom).1).1 := by
  have h := congrArg Subtype.val
    (input.deletionTarget_atomLayer_retainedAtomEquiv
      (input.retainedAtomEquiv.symm atom))
  simpa only [Equiv.apply_symm_apply, AtomLayer.val_cast] using h

/-- Original-source layer compatibility descends to the inherited target
schedule because kind retagging leaves both layers and atom enumeration
literal. -/
theorem inheritedTargetSchedule_layerCompatible
    (hsource : input.schedule.LayerCompatible source.layers) :
    input.inheritedTargetSchedule.LayerCompatible
      input.deletionTarget.layers :=
  input.toRetaggedSmallestOAtomRemovalInput.inheritedTargetSchedule_layerCompatible hsource

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
