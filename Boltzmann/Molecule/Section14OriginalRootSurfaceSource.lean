module

public import Boltzmann.Molecule.Section14OriginalRootSurfaceFlux
public import Boltzmann.Molecule.Section14OriginalBranchSurfaceInput

/-! # Proposition 14.4: literal original root/children surface source product -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical BackwardPrefixSuccessor BackwardPrefixBase
open scoped ENNReal BigOperators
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

/-- The complete original bottom-input product splits after the actual
root draw into the two complete independent child input products. -/
theorem section14OriginalTreeSurfaceRealization_root_input {A : Type*} [CommMonoid A]
    (epsilon : ℝ) (base : Lines) (parameters : Fin M.data.incidence.atomCount → Parameters)
    (input : PhasePoint d → A) :
    let index := (originalOrder).indexOf (R)
    let owners := actualBottomOwnerPair schedule presentations index
    let draw := section14AngularSurfaceDraw ((B).data.incidence.atomKind (schedule.atomAt index))
      (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
      epsilon (base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations index)) (parameters index)
    let updated := Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
    let actual := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon M.data.incidence.atomCount le_rfl base parameters
    (∏ endpoint, input (actual.1.2.1 endpoint)) =
      M.section14OriginalBranchInputProduct uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        0 epsilon updated parameters input *
      M.section14OriginalBranchInputProduct uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        1 epsilon updated parameters input := by
  let index := (originalOrder).indexOf (R)
  let owners := actualBottomOwnerPair schedule presentations index
  let draw := section14AngularSurfaceDraw ((B).data.incidence.atomKind (schedule.atomAt index))
    (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
    epsilon (base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations index)) (parameters index)
  let updated := Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
  have full : index.val + 1 = M.data.incidence.atomCount :=
    M.data.incidence.section14_allDescendants_root_last (R) allDescendants (originalOrder)
  have same := congrArg (fun count : Fin (M.data.incidence.atomCount + 1) =>
    ∏ endpoint : (B).data.incidence.BottomEnd,
      input ((M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon count.val (Nat.le_of_lt_succ count.isLt) base
        (fun earlier => parameters ⟨earlier.val, Nat.lt_of_lt_of_le earlier.isLt (Nat.le_of_lt_succ count.isLt)⟩)).1.2.1 endpoint))
    (show (⟨M.data.incidence.atomCount, Nat.lt_succ_self _⟩ : Fin (M.data.incidence.atomCount + 1)) =
      ⟨index.val + 1, Nat.lt_succ_of_le full.le⟩ from Fin.ext full.symm)
  apply same.trans
  change (∏ endpoint, input ((M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon index.val index.isLt.le updated
    (fun earlier => parameters ⟨earlier.val, Nat.lt_of_lt_of_le earlier.isLt index.isLt.le⟩)).1.2.1 endpoint)) = _
  exact M.section14OriginalTreeSurfaceRealization_branch_input uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon updated parameters input

/-- Pointwise factorization of the actual flux-weighted original input product into
the root's literal flux and the two independent child weighted input
products. It includes zero radius, both C/O laws and absent children. -/
theorem section14OriginalTreeSurfaceRealization_root_source
    (epsilon : ℝ) (base : Lines) (parameters : Fin M.data.incidence.atomCount → Parameters)
    (input : PhasePoint d → ℝ) :
    let index := (originalOrder).indexOf (R)
    let owners := actualBottomOwnerPair schedule presentations index
    let draw := section14AngularSurfaceDraw ((B).data.incidence.atomKind (schedule.atomAt index))
      (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
      epsilon (base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations index)) (parameters index)
    let updated := Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
    let actual := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon M.data.incidence.atomCount le_rfl base parameters
    actual.2.toReal * (∏ endpoint, input (actual.1.2.1 endpoint)) =
      draw.2.2.toReal *
      ((M.section14OriginalBranchPrefixFlux uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          0 epsilon index.val updated parameters).toReal *
        M.section14OriginalBranchInputProduct uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          0 epsilon updated parameters input) *
      ((M.section14OriginalBranchPrefixFlux uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          1 epsilon index.val updated parameters).toReal *
        M.section14OriginalBranchInputProduct uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          1 epsilon updated parameters input) := by
  dsimp only
  rw [M.section14OriginalTreeSurfaceRealization_root_flux uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon base parameters,
    M.section14OriginalTreeSurfaceRealization_root_input uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon base parameters input]
  simp only [ENNReal.toReal_mul]
  ring

end
end Boltzmann.Molecule.LabeledMolecule
