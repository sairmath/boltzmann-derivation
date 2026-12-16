module

public import Boltzmann.Molecule.Section14DescendantSurfaceBottom

/-! # Proposition 14.4: each original factor in its actual child flux -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantNativeCoordinates
open Classical BackwardPrefixSuccessor
open Section14DescendantSubmolecule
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

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)

variable (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
  (parent child : M.data.incidence.Atom) (edge : M.data.incidence.Edge)
  (via : M.data.incidence.ParentVia edge parent child)

local notation "C" => Section14DescendantRootedMolecule.rooted M.data M.wellFormed parent child edge via
local notation "cu" => Section14DescendantRootedMolecule.uniqueRoot M.data M.wellFormed parent child edge via
local notation "cc" => Section14DescendantRootedMolecule.connectedRoot M.data M.wellFormed parent child edge via
local notation "ch" => Nonempty.intro (root M.data M.wellFormed child)
local notation "ca" => Section14DescendantRootedMolecule.intrinsicAllDescendants M.data M.wellFormed parent child edge via
local notation "CB" => LabeledMolecule.section14RootBoundary (C) (cu) (cc) (ch)

include allDescendants rhoZero in
private theorem childRho : (C).data.incidence.recollisionNumber (C).wellFormed.bondOrientation Finset.univ = 0 :=
  recollisionZero M.data M.wellFormed child (M.section14RootAtom uniqueRoot connected hasAtom) allDescendants rhoZero

local notation "originalOrder" => Equiv.symm (M.section14RootBoundaryScheduleEquiv uniqueRoot connected hasAtom) schedule
local notation "embedding" => childIndex M uniqueRoot connected hasAtom child schedule
local notation "selectedCount" => inheritedPrefixCount M.data M.wellFormed child (originalOrder)
local notation "childOrder" => childSchedule M uniqueRoot connected hasAtom parent child edge via schedule
local notation "childPorts" => childPresentations M uniqueRoot connected hasAtom parent child edge via presentations
local notation "decode" => (fun line : (C).data.incidence.Line => Subtype.val (Equiv.symm (lineEquiv M.data M.wellFormed child) line))
local notation "originalSurface" => M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
local notation "childSurface" => LabeledMolecule.section14OriginalTreeSurfaceRealization (C) (cu) (cc) (ch) (ca) (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via) (childOrder) (childPorts)

/-- The existing independent child's literal accumulated flux at its
actual inherited original prefix, reading the original full parameter family. -/
def childPrefixFlux {d : ℕ} (epsilon : ℝ) (count : ℕ)
    (base : M.data.incidence.Line → PhasePoint d)
    (parameters : Fin M.data.incidence.atomCount → ℝ × (HardSphere.CollisionNormal d × Velocity d)) : ℝ≥0∞ :=
  ((childSurface) epsilon ((selectedCount) count)
    (inheritedPrefixCount_le M.data M.wellFormed child (originalOrder) count)
    (fun line => base ((decode) line))
    (fun index => parameters ((embedding) ⟨index.val, Nat.lt_of_lt_of_le index.isLt
      (inheritedPrefixCount_le M.data M.wellFormed child (originalOrder) count)⟩))).2

private theorem prefixFlux_at_count {d : ℕ} (epsilon : ℝ) (count : ℕ)
    (base : M.data.incidence.Line → PhasePoint d)
    (parameters : Fin M.data.incidence.atomCount → ℝ × (HardSphere.CollisionNormal d × Velocity d))
    (localCount : ℕ) (localBound : localCount ≤ (molecule M.data M.wellFormed child).incidence.atomCount)
    (selected : (selectedCount) count = localCount) :
    childPrefixFlux M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations parent child edge via
      epsilon count base parameters =
    ((childSurface) epsilon localCount localBound (fun line => base ((decode) line))
      (fun index => parameters ((embedding) ⟨index.val, Nat.lt_of_lt_of_le index.isLt localBound⟩))).2 := by
  subst localCount
  rfl

/-- An empty original prefix has unit flux in each actual independent child. -/
theorem childPrefixFlux_zero {d : ℕ} (epsilon : ℝ)
    (base : M.data.incidence.Line → PhasePoint d)
    (parameters : Fin M.data.incidence.atomCount → ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    childPrefixFlux M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations parent child edge via
      epsilon 0 base parameters = 1 := by
  rw [prefixFlux_at_count M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations parent child edge via
    epsilon 0 base parameters 0 (Nat.zero_le _) (by simp [inheritedPrefixCount])]
  rfl

/-- A child receives precisely the original flux factor at its own steps;
at steps in the other branch its existing flux is unchanged. Both cases
retain the actual original two-owner update of the background. -/
theorem childPrefixFlux_step {d : ℕ}
    (parentIsRoot : parent = M.section14RootAtom uniqueRoot connected hasAtom)
    (epsilon : ℝ) (index : Fin M.data.incidence.atomCount)
    (beforeRoot : index.val < ((originalOrder).indexOf parent).val)
    (base : M.data.incidence.Line → PhasePoint d)
    (parameters : Fin M.data.incidence.atomCount → ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    let owners := actualBottomOwnerPair schedule presentations index
    let draw := section14AngularSurfaceDraw ((B).data.incidence.atomKind (schedule.atomAt index))
      (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
      epsilon (base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations index)) (parameters index)
    let updated := Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
    childPrefixFlux M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations parent child edge via
        epsilon (index.val + 1) base parameters =
      (if (originalOrder).atomAt index ∈ M.data.incidence.descendantsOf child then draw.2.2 else 1) *
      childPrefixFlux M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations parent child edge via
        epsilon index.val updated parameters := by
  dsimp only
  by_cases inside : (originalOrder).atomAt index ∈ M.data.incidence.descendantsOf child
  · rw [ite_eq_left inside]
    obtain ⟨localIndex, atIndex⟩ :=
      (inheritedSchedule_range M.data M.wellFormed child (originalOrder) index).mpr inside
    change (embedding) localIndex = index at atIndex
    have beforeCount : (selectedCount) index.val = localIndex.val := by
      have exactCount := inheritedPrefixCount_at_index M.data M.wellFormed child (originalOrder) localIndex
      change (selectedCount) ((embedding) localIndex).val = localIndex.val at exactCount
      simpa only [atIndex] using exactCount
    have afterCount : (selectedCount) (index.val + 1) = localIndex.val + 1 := by
      have exactCount := inheritedPrefixCount_after_index M.data M.wellFormed child (originalOrder) localIndex
      change (selectedCount) (((embedding) localIndex).val + 1) = localIndex.val + 1 at exactCount
      simpa only [atIndex] using exactCount
    rw [prefixFlux_at_count M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations parent child edge via
      epsilon (index.val + 1) base parameters (localIndex.val + 1) localIndex.isLt afterCount,
      prefixFlux_at_count M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations parent child edge via
      epsilon index.val _ parameters localIndex.val localIndex.isLt.le beforeCount]
    have writes := child_surface_update M uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations parent child edge via localIndex epsilon base (parameters index)
    have draw := child_surface_draw M uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations parent child edge via localIndex epsilon base (parameters index)
    dsimp only at writes draw
    rw [atIndex] at writes draw
    rw [writes]
    change _ * _ = _ * _
    apply congrArg₂ (· * ·)
    · change (section14AngularSurfaceDraw _ _ epsilon _ (parameters ((embedding) localIndex))).2.2 = _
      rw [atIndex]
      exact congrArg (fun value => value.2.2) draw
    · congr 2
      let localDraw := fun point : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
        section14AngularSurfaceDraw ((CB).data.incidence.atomKind ((childOrder).atomAt localIndex))
          ((C).section14OriginalTreeAnchorSlot (cu) (cc) (ch) (ca)
            (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via)
            (childOrder) (childPorts) localIndex)
          epsilon (base ((decode) ((C).section14OriginalTreeAnchorLine (cu) (cc) (ch) (ca)
            (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via)
            (childOrder) (childPorts) localIndex))) point
      exact congrArg (fun point =>
        Function.update (Function.update (fun line : (C).data.incidence.Line => base ((decode) line))
          (actualBottomOwnerPair (childOrder) (childPorts) localIndex).1 (localDraw point).2.1.2.1)
          (actualBottomOwnerPair (childOrder) (childPorts) localIndex).2 (localDraw point).2.1.2.2)
        (congrArg parameters atIndex)
  · rw [ite_eq_right inside, one_mul]
    have missing : ∀ localIndex, ((embedding) localIndex).val ≠ index.val := by
      intro localIndex same
      apply inside
      exact (inheritedSchedule_range M.data M.wellFormed child (originalOrder) index).mp
        ⟨localIndex, Fin.ext same⟩
    have unchanged := inheritedPrefixCount_of_missing M.data M.wellFormed child (originalOrder) index.val missing
    rw [prefixFlux_at_count M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations parent child edge via
      epsilon (index.val + 1) base parameters ((selectedCount) index.val)
      (inheritedPrefixCount_le M.data M.wellFormed child (originalOrder) index.val) unchanged]
    unfold childPrefixFlux
    congr 2
    funext line
    let sourcePorts : M.data.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
      (M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom).symm (presentations atom)
    have separated := M.section14_original_prefix_outside_child parent
      (parentIsRoot.symm ▸ allDescendants) rhoZero (sourcePorts parent) (originalOrder) sourcePorts child
      ⟨edge, via⟩ index beforeRoot inside ((decode) line)
      ((lineEquiv M.data M.wellFormed child).symm line).2
    exact ((Function.update_of_ne separated.2 _ _).trans (Function.update_of_ne separated.1 _ _)).symm

end
end Boltzmann.Molecule.Section14DescendantNativeCoordinates
