module

public import Boltzmann.Molecule.PhysicalCollisionWordLayers
public import Boltzmann.Molecule.ODeletionCanonicalConsequences
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526GluedCreationCertificate

/-!
# Literal mixed chronological words for the equation-(5.25) construction

A chronological physical event list retains the existing complete gap-edge,
port and line carriers. Its supplied C/O marks change only atom kinds. The
existing line paths and parent order are transported without reconstructing
the incidence. The resulting full one-layer molecule has an actual complete
O-deletion and its genuine reverse labeled creation chain.

This is the carrier construction used before identifying the selected
forest with its original base-edge pairs. It does not assert that an
arbitrary chronological word realizes a specified forest or actual history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ChronologicalMixedWord
open Classical Boltzmann.Molecule
noncomputable section

variable {N : ℕ}
  (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
  (kinds : Fin word.length → AtomKind)

/-- The original physical word incidence, with its actual C/O event marks. -/
def raw : RawIncidence :=
  { physicalCollisionWordRawIncidence word with
    atomKind := fun atom => kinds ((physicalCollisionWordAtomEquivIdentity word).symm atom) }

private def transportTraversal
    {incoming top : (physicalCollisionWordRawIncidence word).Edge}
    {atom : (physicalCollisionWordRawIncidence word).Atom}
    (walk : (physicalCollisionWordRawIncidence word).LineTraversal incoming atom top) :
    (raw word kinds).LineTraversal incoming atom top := by
  induction walk with
  | finish serial => exact .finish serial
  | step serial parentVia rest ih => exact .step serial parentVia ih

private theorem transportTraversal_edges
    {incoming top : (physicalCollisionWordRawIncidence word).Edge}
    {atom : (physicalCollisionWordRawIncidence word).Atom}
    (walk : (physicalCollisionWordRawIncidence word).LineTraversal incoming atom top) :
    (transportTraversal word kinds walk).edges = walk.edges := by
  induction walk with
  | finish => rfl
  | step serial parentVia rest ih =>
      exact congrArg (List.cons _) ih

private theorem transportTraversal_atoms
    {incoming top : (physicalCollisionWordRawIncidence word).Edge}
    {atom : (physicalCollisionWordRawIncidence word).Atom}
    (walk : (physicalCollisionWordRawIncidence word).LineTraversal incoming atom top) :
    (transportTraversal word kinds walk).atoms = walk.atoms := by
  induction walk with
  | finish => rfl
  | step serial parentVia rest ih =>
      exact congrArg (List.cons _) ih

private theorem lineEnds : (raw word kinds).LineEndWellFormed := by
  let old := (physicalCollisionWordRawIncidence_linePathWellFormed word).lineEnds
  exact ⟨old.bottomEnd_card, old.topEnd_card⟩

private theorem linePath : (raw word kinds).LinePathWellFormed := by
  let old := physicalCollisionWordRawIncidence_linePathWellFormed word
  refine ⟨⟨old.bondOrientation.bottomPort_card, old.bondOrientation.topPort_card⟩,
    old.nonemptyEndArity, old.emptyEndArity, lineEnds word kinds, ?_⟩
  intro line
  have previous := old.formsPath line
  rcases previous with empty | ⟨bottom, top, atom, walk, edgeNodup, atomNodup, covers⟩
  · exact Or.inl empty
  · exact Or.inr ⟨bottom, top, atom, transportTraversal word kinds walk,
      (transportTraversal_edges word kinds walk).symm ▸ edgeNodup,
      (transportTraversal_atoms word kinds walk).symm ▸ atomNodup,
      by rw [transportTraversal_edges]; exact covers⟩

/-- Full one-layer molecule on the unchanged original physical carriers. -/
def data (ell : ℕ) : MoleculeData where
  incidence := raw word kinds
  layers := {
    bounds := ⟨ell, ell, le_rfl⟩
    atomLayer := fun _ => ⟨ell, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
    startLayer := fun _ => ⟨ell, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
    finishLayer := fun _ => .rootSentinel }
  links := { linkEnds := fun link => (Identity.equivFin link).elim0 }

/-- All original incidence and layer obligations follow from the existing
word construction, independently of the supplied C/O pattern. -/
theorem wellFormed (ell : ℕ) : (data word kinds ell).WellFormed := by
  refine {
    linePathWellFormed := linePath word kinds
    atomsHaveTwoTopPorts := physicalCollisionWordRawIncidence_atomsHaveTwoTopPorts word
    atomsHaveTwoBottomPorts := physicalCollisionWordRawIncidence_atomsHaveTwoBottomPorts word
    parentAcyclic := physicalCollisionWordRawIncidence_parentAcyclic word
    layerWellFormed := ⟨fun {_ _} _ => le_rfl, fun {_ _} _ => ⟨le_rfl, trivial⟩⟩
    initialLinkWellFormed := ?_ }
  exact {
    linkEnds_injective := fun first _ _ => (Identity.equivFin first).elim0
    ellLo_eq_one := fun link => (Identity.equivFin link).elim0
    endpoints_start_at_one := fun link => (Identity.equivFin link).elim0 }

/-- Changing event kind preserves all free ends and all empty particle lines. -/
theorem full (ell : ℕ) : (data word kinds ell).IsFull :=
  physicalCollisionWordRawIncidence_isFull word

/-- The supplied ORIGINAL physical labels preserve the same particle
identity on every gap, without renumbering an existing base molecule. -/
def molecule (ell : ℕ) (physicalLabels : Fin N ↪ ℕ) : LabeledMolecule where
  data := data word kinds ell
  wellFormed := wellFormed word kinds ell
  labels := { toEmbedding := (physicalCollisionWordLineEquivIdentity word).symm.toEmbedding.trans physicalLabels }

/-- The existing full-source deletion constructor produces an actual
complete O-deletion for every mixed word; no deletion existence is assumed. -/
def deletion (ell : ℕ) : AllODeletedCMolecule (data word kinds ell) :=
  Classical.choice (allODeletedCMolecule_nonempty_full _
    (wellFormed word kinds ell) (full word kinds ell))

/-- Original C terminal with labels transported through the actual deletion. -/
def terminal (ell : ℕ) (physicalLabels : Fin N ↪ ℕ) : LabeledMolecule where
  data := (deletion word kinds ell).target
  wellFormed := (deletion word kinds ell).deletion.target_wellFormed
  labels := { toEmbedding := (deletion word kinds ell).deletion.lineEquiv.symm.toEmbedding.trans (molecule word kinds ell physicalLabels).labels.toEmbedding }

/-- Reverse precisely those actual deletion certificates, retaining the
literal mixed target and its physical labels throughout the creation chain. -/
def creationChain (ell : ℕ) (physicalLabels : Fin N ↪ ℕ) :
    LabeledOCreationChain (terminal word kinds ell physicalLabels) (molecule word kinds ell physicalLabels) :=
  Boltzmann.HardSphere.AllODeletion.reverseLabeledCreationChainOfLabelCompatibility
    (deletion word kinds ell).deletion (fun line => by
      change (molecule word kinds ell physicalLabels).labels line =
        (molecule word kinds ell physicalLabels).labels
          ((deletion word kinds ell).deletion.lineEquiv.symm
            ((deletion word kinds ell).deletion.lineEquiv line))
      rw [Equiv.symm_apply_apply])

end
end Boltzmann.HardSphere.Section5ChronologicalMixedWord
