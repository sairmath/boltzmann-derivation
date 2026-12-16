module

public import Boltzmann.Molecule.Section14DescendantSurfaceInput
public import Boltzmann.Molecule.Section14OriginalTreeSurfaceBottom
public import Boltzmann.Molecule.Section14OriginalParticlePartition

/-! # Proposition 14.4: actual independent child input product decomposition -/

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

/-- The actual independent child input product at a root branch; an
absent branch contributes its one actual background particle input. -/
def section14OriginalBranchInputProduct {A : Type*} [CommMonoid A]
    (slot : Fin 2) (epsilon : ℝ) (base : Lines)
    (parameters : Fin M.data.incidence.atomCount → Parameters) (input : PhasePoint d → A) : A :=
  match occupied : (childAt) slot with
  | none => input (base (M.data.incidence.lineOfEdge (M.data.incidence.portEdge
      (if slot = 0 then (rootPorts).bottomFirst else (rootPorts).bottomSecond))))
  | some child =>
      let edge := M.data.incidence.portEdge (if slot = 0 then (rootPorts).bottomFirst else (rootPorts).bottomSecond)
      let via := (M.section14OriginalChildAtSlot_some_iff (R) (rootPorts) slot child).mp occupied
      let C := Section14DescendantRootedMolecule.rooted M.data M.wellFormed (R) child edge via
      let cu := Section14DescendantRootedMolecule.uniqueRoot M.data M.wellFormed (R) child edge via
      let cc := Section14DescendantRootedMolecule.connectedRoot M.data M.wellFormed (R) child edge via
      let ch := Nonempty.intro (Section14DescendantSubmolecule.root M.data M.wellFormed child)
      let ca := Section14DescendantRootedMolecule.intrinsicAllDescendants M.data M.wellFormed (R) child edge via
      let cr := Section14DescendantSubmolecule.recollisionZero M.data M.wellFormed child (R) allDescendants rhoZero
      let childOrder := Section14DescendantNativeCoordinates.childSchedule M uniqueRoot connected hasAtom (R) child edge via schedule
      let childPorts := Section14DescendantNativeCoordinates.childPresentations M uniqueRoot connected hasAtom (R) child edge via presentations
      let embedding := Section14DescendantNativeCoordinates.childIndex M uniqueRoot connected hasAtom child schedule
      let actual := C.section14OriginalTreeSurfaceRealization cu cc ch ca cr childOrder childPorts
        epsilon C.data.incidence.atomCount le_rfl
        (fun line => base ((Section14DescendantSubmolecule.lineEquiv M.data M.wellFormed child).symm line).val)
        (fun index => parameters (embedding index))
      ∏ endpoint, input (actual.1.2.1 endpoint)

/-- Before the root, the original product on one branch is exactly the
complete actual child input product, including the unchanged leaf case. -/
theorem section14OriginalBranchInputProduct_eq {A : Type*} [CommMonoid A]
    (slot : Fin 2) (epsilon : ℝ) (base : Lines)
    (parameters : Fin M.data.incidence.atomCount → Parameters) (input : PhasePoint d → A) :
    let count := ((originalOrder).indexOf (R)).val
    let actual := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon count ((originalOrder).indexOf (R)).isLt.le base
      (fun index => parameters ⟨index.val, Nat.lt_of_lt_of_le index.isLt ((originalOrder).indexOf (R)).isLt.le⟩)
    (∏ line ∈ M.section14OriginalBranchLines (R) (rootPorts) slot,
      input (actual.1.2.1 ((B).wellFormed.lineEndWellFormed.bottomEndOf line))) =
    M.section14OriginalBranchInputProduct uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      slot epsilon base parameters input := by
  unfold section14OriginalBranchInputProduct
  split
  · rename_i absent
    simp only [section14OriginalBranchLines, absent, Finset.prod_singleton]
    apply congrArg input
    exact M.section14OriginalTreeSurfaceRealization_absent_child uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon ((originalOrder).indexOf (R)).val ((originalOrder).indexOf (R)).isLt.le le_rfl base
      (fun index => parameters ⟨index.val, Nat.lt_of_lt_of_le index.isLt ((originalOrder).indexOf (R)).isLt.le⟩)
      (rootPorts) slot absent
  · rename_i child occupied
    simp only [section14OriginalBranchLines, occupied]
    exact Section14DescendantNativeCoordinates.child_surface_input_product M uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations (R) child
      (M.data.incidence.portEdge (if slot = 0 then (rootPorts).bottomFirst else (rootPorts).bottomSecond))
      ((M.section14OriginalChildAtSlot_some_iff (R) (rootPorts) slot child).mp occupied)
      rfl epsilon base parameters input

/-- All original bottom factors before the root split into the complete
independently reconstructed child products. No particle factor is omitted. -/
theorem section14OriginalTreeSurfaceRealization_branch_input {A : Type*} [CommMonoid A]
    (epsilon : ℝ) (base : Lines) (parameters : Fin M.data.incidence.atomCount → Parameters)
    (input : PhasePoint d → A) :
    let count := ((originalOrder).indexOf (R)).val
    let actual := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon count ((originalOrder).indexOf (R)).isLt.le base
      (fun index => parameters ⟨index.val, Nat.lt_of_lt_of_le index.isLt ((originalOrder).indexOf (R)).isLt.le⟩)
    (∏ endpoint, input (actual.1.2.1 endpoint)) =
    M.section14OriginalBranchInputProduct uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      0 epsilon base parameters input *
    M.section14OriginalBranchInputProduct uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      1 epsilon base parameters input := by
  let count := ((originalOrder).indexOf (R)).val
  let actual := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon count ((originalOrder).indexOf (R)).isLt.le base
    (fun index => parameters ⟨index.val, Nat.lt_of_lt_of_le index.isLt ((originalOrder).indexOf (R)).isLt.le⟩)
  have partition := M.section14_original_particle_partition (R) allDescendants rhoZero (rootPorts)
    (fun first second => (connected first).symm.trans (connected second))
  have reindex := Fintype.prod_equiv (B).wellFormed.lineEndWellFormed.lineEquivBottomEnd
    (fun line => input (actual.1.2.1 ((B).wellFormed.lineEndWellFormed.bottomEndOf line)))
    (fun endpoint => input (actual.1.2.1 endpoint)) (fun _ => rfl)
  change (∏ endpoint, input (actual.1.2.1 endpoint)) = _
  rw [← reindex]
  change (∏ line : M.data.incidence.Line, input (actual.1.2.1 ((B).wellFormed.lineEndWellFormed.bottomEndOf line))) = _
  rw [partition.2, Finset.prod_union partition.1]
  rw [M.section14OriginalBranchInputProduct_eq uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    0 epsilon base parameters input,
    M.section14OriginalBranchInputProduct_eq uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    1 epsilon base parameters input]

end
end Boltzmann.Molecule.LabeledMolecule
