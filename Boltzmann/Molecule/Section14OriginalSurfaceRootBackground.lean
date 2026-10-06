module

public import Boltzmann.Molecule.Section14OriginalSurfaceBackground

/-! # Proposition 14.4: the actual complete tree depends only on its root background -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical BackwardPrefixSuccessor BackwardPrefixBase
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "Lines" => Definition73LinePhaseConfiguration d M.data.incidence
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)

/-- Every actual original particle line is either the root line or the
original free coordinate of a scheduled atom. -/
theorem section14OriginalTree_line_root_or_free (line : M.data.incidence.Line) :
    line = M.section14RootLine uniqueRoot ∨ ∃ index : Fin M.data.incidence.atomCount,
      M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index = line := by
  by_cases fixed : ((B).wellFormed.lineEndWellFormed.topEndOf line).val ∈ (B).data.incidence.fixedEndEdges
  · left
    have edgeEqual := (M.section14RootBoundary_fixed_iff uniqueRoot connected hasAtom _).mp
      (((B).data.incidence.mem_fixedEndEdges _).mp fixed)
    have ownerEqual := congrArg M.data.incidence.lineOfEdge edgeEqual
    exact ((B).wellFormed.lineEndWellFormed.lineOfEdge_topEndOf line).symm.trans
      (ownerEqual.trans (M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf (M.section14RootLine uniqueRoot)))
  · right
    let freeLine : RetainedFixedTopDisintegration.ComplementTopLine (B).wellFormed.linePathWellFormed := ⟨line, fixed⟩
    let atom := (M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero).symm freeLine
    refine ⟨schedule.indexOf atom, ?_⟩
    unfold section14OriginalTreeFreeOwner
    rw [schedule.atomAt_indexOf]
    exact congrArg Subtype.val
      ((M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero).apply_symm_apply freeLine)

/-- The complete original bottom tuple and flux depend on the initial
background only through its actual root line. All free-coordinate
irrelevance is produced from the tree's own finite reconstruction. -/
theorem section14OriginalTreeSurfaceRealization_root_background (epsilon : ℝ)
    (first second : Lines) (parameters : Fin M.data.incidence.atomCount → Parameters)
    (rootEqual : first (M.section14RootLine uniqueRoot) = second (M.section14RootLine uniqueRoot)) :
    let firstResult := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon M.data.incidence.atomCount le_rfl first parameters
    let secondResult := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon M.data.incidence.atomCount le_rfl second parameters
    (firstResult.1.2.1, firstResult.2) = (secondResult.1.2.1, secondResult.2) := by
  apply M.section14OriginalTreeSurfaceRealization_prefix_background uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon M.data.incidence.atomCount le_rfl first second parameters
  intro line untouched
  rcases M.section14OriginalTree_line_root_or_free uniqueRoot connected hasAtom allDescendants rhoZero schedule line with atRoot | free
  · exact atRoot.symm ▸ rootEqual
  · obtain ⟨index, same⟩ := free
    exact False.elim (untouched index same)

/-- Any actual original background may therefore be replaced by the
constant background equal to its root phase, without changing any
bottom input or the literal full flux. -/
theorem section14OriginalTreeSurfaceRealization_constant_root (epsilon : ℝ)
    (base : Lines) (parameters : Fin M.data.incidence.atomCount → Parameters) :
    let actual := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon M.data.incidence.atomCount le_rfl base parameters
    let constantRoot := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon M.data.incidence.atomCount le_rfl
      (fun _ => base (M.section14RootLine uniqueRoot)) parameters
    (actual.1.2.1, actual.2) = (constantRoot.1.2.1, constantRoot.2) :=
  M.section14OriginalTreeSurfaceRealization_root_background uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon base (fun _ => base (M.section14RootLine uniqueRoot)) parameters rfl

end
end Boltzmann.Molecule.LabeledMolecule
