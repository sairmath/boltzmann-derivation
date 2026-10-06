module

public import Boltzmann.Molecule.Section14DescendantSurfaceFlux

/-! # Proposition 14.4: literal original flux factors into the two actual branches -/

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

/-- Literal flux of the independently reconstructed child at an original
root slot. An absent child has the empty product, one. -/
def section14OriginalBranchPrefixFlux (slot : Fin 2) (epsilon : ℝ) (count : ℕ)
    (base : Lines) (parameters : Fin M.data.incidence.atomCount → Parameters) : ℝ≥0∞ :=
  match occupied : (childAt) slot with
  | none => 1
  | some child =>
      Section14DescendantNativeCoordinates.childPrefixFlux M uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations (R) child
        (M.data.incidence.portEdge (if slot = 0 then (rootPorts).bottomFirst else (rootPorts).bottomSecond))
        ((M.section14OriginalChildAtSlot_some_iff (R) (rootPorts) slot child).mp occupied)
        epsilon count base parameters

private theorem branchFlux_none (slot : Fin 2) (epsilon : ℝ) (count : ℕ)
    (base : Lines) (parameters : Fin M.data.incidence.atomCount → Parameters)
    (absent : (childAt) slot = none) :
    M.section14OriginalBranchPrefixFlux uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      slot epsilon count base parameters = 1 := by
  unfold section14OriginalBranchPrefixFlux
  split
  · rfl
  · rename_i child occupied
    rw [absent] at occupied
    cases occupied

private theorem branchFlux_some (slot : Fin 2) (epsilon : ℝ) (count : ℕ)
    (base : Lines) (parameters : Fin M.data.incidence.atomCount → Parameters)
    (child : M.data.incidence.Atom) (occupied : (childAt) slot = some child) :
    M.section14OriginalBranchPrefixFlux uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      slot epsilon count base parameters =
    Section14DescendantNativeCoordinates.childPrefixFlux M uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations (R) child
      (M.data.incidence.portEdge (if slot = 0 then (rootPorts).bottomFirst else (rootPorts).bottomSecond))
      ((M.section14OriginalChildAtSlot_some_iff (R) (rootPorts) slot child).mp occupied)
      epsilon count base parameters := by
  unfold section14OriginalBranchPrefixFlux
  split
  · rename_i absent
    rw [occupied] at absent
    cases absent
  · rename_i actual equation
    have same : actual = child := Option.some.inj (equation.symm.trans occupied)
    subst actual
    rfl

/-- Every root branch starts with unit flux, including a one-particle leaf. -/
theorem section14OriginalBranchPrefixFlux_zero (slot : Fin 2) (epsilon : ℝ)
    (base : Lines) (parameters : Fin M.data.incidence.atomCount → Parameters) :
    M.section14OriginalBranchPrefixFlux uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      slot epsilon 0 base parameters = 1 := by
  unfold section14OriginalBranchPrefixFlux
  split
  · rfl
  · exact Section14DescendantNativeCoordinates.childPrefixFlux_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- At an original step before the root, each branch receives that step's
flux precisely when the actual atom belongs to that branch. -/
theorem section14OriginalBranchPrefixFlux_step (slot : Fin 2) (epsilon : ℝ)
    (index : Fin M.data.incidence.atomCount)
    (beforeRoot : index.val < ((originalOrder).indexOf (R)).val)
    (base : Lines) (parameters : Fin M.data.incidence.atomCount → Parameters) :
    let owners := actualBottomOwnerPair schedule presentations index
    let draw := section14AngularSurfaceDraw ((B).data.incidence.atomKind (schedule.atomAt index))
      (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
      epsilon (base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations index)) (parameters index)
    let updated := Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
    M.section14OriginalBranchPrefixFlux uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        slot epsilon (index.val + 1) base parameters =
      (if (originalOrder).atomAt index ∈ (childAtoms) slot then draw.2.2 else 1) *
      M.section14OriginalBranchPrefixFlux uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        slot epsilon index.val updated parameters := by
  dsimp only
  cases occupied : (childAt) slot with
  | none =>
      rw [branchFlux_none M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        slot epsilon (index.val + 1) base parameters occupied,
        branchFlux_none M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        slot epsilon index.val _ parameters occupied]
      simp only [section14OriginalChildDescendants, occupied, Finset.notMem_empty, ite_false, mul_one]
  | some child =>
      rw [branchFlux_some M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        slot epsilon (index.val + 1) base parameters child occupied,
        branchFlux_some M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        slot epsilon index.val _ parameters child occupied]
      simp only [section14OriginalChildDescendants, occupied]
      exact Section14DescendantNativeCoordinates.childPrefixFlux_step M uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations (R) child
        (M.data.incidence.portEdge (if slot = 0 then (rootPorts).bottomFirst else (rootPorts).bottomSecond))
        ((M.section14OriginalChildAtSlot_some_iff (R) (rootPorts) slot child).mp occupied)
        rfl epsilon index beforeRoot base parameters

/-- The literal original accumulated flux before the root is the product
of the two actual independent child fluxes. Original child steps may
interleave, and either child may be absent. -/
theorem section14OriginalTreeSurfaceRealization_branch_flux (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount)
    (beforeRoot : count ≤ ((originalOrder).indexOf (R)).val)
    (base : Lines) (parameters : Fin M.data.incidence.atomCount → Parameters) :
    (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon count bound base
      (fun index => parameters ⟨index.val, Nat.lt_of_lt_of_le index.isLt bound⟩)).2 =
    M.section14OriginalBranchPrefixFlux uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      0 epsilon count base parameters *
    M.section14OriginalBranchPrefixFlux uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      1 epsilon count base parameters := by
  induction count generalizing base with
  | zero =>
      rw [M.section14OriginalBranchPrefixFlux_zero uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations,
        M.section14OriginalBranchPrefixFlux_zero uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations]
      exact (mul_one (1 : ℝ≥0∞)).symm
  | succ count ih =>
      let index : Fin M.data.incidence.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let owners := actualBottomOwnerPair schedule presentations index
      let draw := section14AngularSurfaceDraw ((B).data.incidence.atomKind (schedule.atomAt index))
        (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
        epsilon (base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations index)) (parameters index)
      let updated := Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
      let weight := fun slot : Fin 2 => if (originalOrder).atomAt index ∈ (childAtoms) slot then draw.2.2 else 1
      have before : index.val < ((originalOrder).indexOf (R)).val := Nat.lt_of_succ_le beforeRoot
      have weights : weight 0 * weight 1 = draw.2.2 := by
        have split := M.section14_original_binary_root_split (R) allDescendants rhoZero (rootPorts)
        have notRoot : (originalOrder).atomAt index ≠ (R) := by
          intro same
          have positions := congrArg (fun atom => ((originalOrder).indexOf atom).val) same
          rw [(originalOrder).indexOf_atomAt] at positions
          omega
        have belongs : (originalOrder).atomAt index ∈ (childAtoms) 0 ∪ (childAtoms) 1 :=
          (Finset.mem_insert.mp (show (originalOrder).atomAt index ∈ insert (R) ((childAtoms) 0 ∪ (childAtoms) 1) by
            rw [← split.2.1]; exact Finset.mem_univ _)).resolve_left notRoot
        by_cases first : (originalOrder).atomAt index ∈ (childAtoms) 0
        · have second : (originalOrder).atomAt index ∉ (childAtoms) 1 :=
            fun member => Finset.disjoint_left.mp split.1 first member
          simp only [weight, ite_eq_left first, ite_eq_right second, mul_one]
        · have second := (Finset.mem_union.mp belongs).resolve_left first
          simp only [weight, ite_eq_right first, ite_eq_left second, one_mul]
      have firstStep := M.section14OriginalBranchPrefixFlux_step uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations 0 epsilon index before base parameters
      have secondStep := M.section14OriginalBranchPrefixFlux_step uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations 1 epsilon index before base parameters
      dsimp only at firstStep secondStep
      rw [firstStep, secondStep]
      have previous := ih ((Nat.le_succ count).trans bound) ((Nat.le_succ count).trans beforeRoot) updated
      change draw.2.2 *
        (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          epsilon count ((Nat.le_succ count).trans bound) updated
          (fun earlier => parameters ⟨earlier.val, Nat.lt_of_lt_of_le earlier.isLt ((Nat.le_succ count).trans bound)⟩)).2 =
        (weight 0 * _) * (weight 1 * _)
      rw [previous, ← weights]
      ac_rfl

end
end Boltzmann.Molecule.LabeledMolecule
