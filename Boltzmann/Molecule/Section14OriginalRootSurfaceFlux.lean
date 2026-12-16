module

public import Boltzmann.Molecule.Section14OriginalBranchSurfaceFlux

/-! # Proposition 14.4: complete original root/children flux identity -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical BackwardPrefixSuccessor BackwardPrefixBase
open scoped ENNReal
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

local notation "R" => M.section14RootAtom uniqueRoot connected hasAtom
local notation "originalOrder" => Equiv.symm (M.section14RootBoundaryScheduleEquiv uniqueRoot connected hasAtom) schedule
local notation "rootPorts" => Equiv.symm (M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom (R)) (presentations (R))
local notation "childAt" => M.section14OriginalChildAtSlot (R) (rootPorts)
local notation "childAtoms" => M.section14OriginalChildDescendants (R) (rootPorts)

private theorem flux_prefix_eq (epsilon : ℝ)
    (first second : ℕ) (firstBound : first ≤ M.data.incidence.atomCount)
    (secondBound : second ≤ M.data.incidence.atomCount) (same : first = second)
    (base : Lines) (parameters : Fin M.data.incidence.atomCount → Parameters) :
    (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon first firstBound base
      (fun index => parameters ⟨index.val, Nat.lt_of_lt_of_le index.isLt firstBound⟩)).2 =
    (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon second secondBound base
      (fun index => parameters ⟨index.val, Nat.lt_of_lt_of_le index.isLt secondBound⟩)).2 := by
  subst second
  rfl

/-- The complete original tree flux is its actual root draw times the two
independent child fluxes, with the root's actual ordered bottom phases
as the updated background. This is a pointwise source identity at every radius. -/
theorem section14OriginalTreeSurfaceRealization_root_flux (epsilon : ℝ)
    (base : Lines) (parameters : Fin M.data.incidence.atomCount → Parameters) :
    let index := (originalOrder).indexOf (R)
    let owners := actualBottomOwnerPair schedule presentations index
    let draw := section14AngularSurfaceDraw ((B).data.incidence.atomKind (schedule.atomAt index))
      (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
      epsilon (base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations index)) (parameters index)
    let updated := Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
    (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon M.data.incidence.atomCount le_rfl base parameters).2 =
      draw.2.2 *
      (M.section14OriginalBranchPrefixFlux uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        0 epsilon index.val updated parameters *
       M.section14OriginalBranchPrefixFlux uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        1 epsilon index.val updated parameters) := by
  let index := (originalOrder).indexOf (R)
  let owners := actualBottomOwnerPair schedule presentations index
  let draw := section14AngularSurfaceDraw ((B).data.incidence.atomKind (schedule.atomAt index))
    (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
    epsilon (base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations index)) (parameters index)
  let updated := Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
  have full : index.val + 1 = M.data.incidence.atomCount :=
    M.data.incidence.section14_allDescendants_root_last (R) allDescendants (originalOrder)
  have same := flux_prefix_eq M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    epsilon M.data.incidence.atomCount (index.val + 1) le_rfl full.le full.symm base parameters
  change (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon M.data.incidence.atomCount le_rfl base parameters).2 =
    draw.2.2 * _
  rw [same]
  change draw.2.2 *
    (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      epsilon index.val index.isLt.le updated
      (fun earlier => parameters ⟨earlier.val, Nat.lt_of_lt_of_le earlier.isLt index.isLt.le⟩)).2 = _
  rw [M.section14OriginalTreeSurfaceRealization_branch_flux uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon index.val index.isLt.le le_rfl updated parameters]

end
end Boltzmann.Molecule.LabeledMolecule
