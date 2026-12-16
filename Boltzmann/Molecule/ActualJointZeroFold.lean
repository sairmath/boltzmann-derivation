module

public import Boltzmann.Molecule.ActualOrderedNativeElimination

/-!
# The actual simultaneous residual zero is the finite sequential elimination

This is the source-coordinate bridge for the common joint residual slice,
not an exchange of independent contact limits. The selected indices are
actual terminals of ONE tree. Their incoming roots are global spectators,
as proved by C2043 from actual ownership. A one-row zero is the existing
C2040 inverse chart, not an arbitrary function update on phase states.

Every complete finite list gives the same simultaneous zero source; repeats
do not create extra coordinates. This does not assert that an arbitrary
list is a legal native operation sequence or identify its singular measure.
Original fixed parameters and clocks are not modified by these root maps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualJointZeroFold

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalClassStarSource ActualTerminalPartnerSourceChart
open ActualComplementResidualChart ActualOrderedNativeElimination

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))

local notation "I" => {terminal : TerminalComponent tree // terminal ∈ parts}

variable (d : ℕ)

/-- Zero one actual residual using its original scalar-one inverse chart,
while retaining the literal values of every other original root. -/
def zeroComplement (incoming outgoing : I → RootCoordinate tree)
    (different : ∀ i : I, incoming i ≠ outgoing i) (d : ℕ)
    (roots : RootBlocks tree d) (i : I) : RootBlocks tree d :=
  (complementResidualChart tree d (incoming i) (outgoing i) (different i)).symm
    (0, fun other => Sum.elim roots.1 roots.2 other.val)

private theorem rootBlocks_ext {left right : RootBlocks tree d}
    (same : ∀ coordinate : RootCoordinate tree,
      Sum.elim left.1 left.2 coordinate = Sum.elim right.1 right.2 coordinate) :
    left = right := by
  apply Prod.ext
  · funext coordinate
    exact same (Sum.inl coordinate)
  · funext coordinate
    exact same (Sum.inr coordinate)

/-- One genuine C2040 zero step is exactly one coordinate zero in the
C2043 JOINT residual chart. Every other selected residual is retained. -/
theorem zeroComplement_joint_inverse
    (incoming outgoing : I → RootCoordinate tree)
    (different : ∀ i : I, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i : I, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i : I, rootCoordinateOwner tree (outgoing i) = i.val) (d : ℕ)
    (residual : I → PhasePoint d)
    (spectators : {other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d)
    (i : I) :
    let chart := simultaneousResidualChart tree parts incoming outgoing different
      ownIncoming ownOutgoing d
    zeroComplement tree parts incoming outgoing different d (chart.symm (residual, spectators)) i =
      chart.symm (Function.update residual i 0, spectators) := by
  intro chart
  let roots := chart.symm (residual, spectators)
  have oldRead := simultaneousResidualChart_inverse_readback tree parts incoming outgoing
    different ownIncoming ownOutgoing d residual spectators
  have newRead := simultaneousResidualChart_inverse_readback tree parts incoming outgoing
    different ownIncoming ownOutgoing d (Function.update residual i 0) spectators
  have oneRead := complementResidualChart_inverse_readback tree d
    (incoming i) (outgoing i) (different i) 0
    (fun other => Sum.elim roots.1 roots.2 other.val)
  dsimp only [zeroComplement, roots, chart] at oneRead oldRead newRead ⊢
  apply rootBlocks_ext tree d
  intro coordinate
  by_cases equal : coordinate = outgoing i
  · subst coordinate
    rw [oneRead.1, newRead.1 i, Function.update_self, zero_add, zero_add]
    exact oldRead.2 ⟨incoming i,
      incoming_not_selected tree parts incoming outgoing different ownIncoming ownOutgoing i⟩
  · rw [oneRead.2 ⟨coordinate, equal⟩]
    by_cases selected : coordinate ∈ Set.range outgoing
    · obtain ⟨j, rfl⟩ := selected
      have differentIndex : j ≠ i := fun same => equal (congrArg outgoing same)
      rw [oldRead.1 j, newRead.1 j, Function.update_of_ne differentIndex]
    · exact (oldRead.2 ⟨coordinate, selected⟩).trans
        (newRead.2 ⟨coordinate, selected⟩).symm

/-- The actual finite sequential source fold intertwines with the joint
residual chart without changing the global spectators. -/
theorem zeroComplement_fold_joint_inverse
    (incoming outgoing : I → RootCoordinate tree)
    (different : ∀ i : I, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i : I, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i : I, rootCoordinateOwner tree (outgoing i) = i.val) (d : ℕ)
    (order : List I) (residual : I → PhasePoint d)
    (spectators : {other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d) :
    let chart := simultaneousResidualChart tree parts incoming outgoing different
      ownIncoming ownOutgoing d
    order.foldl (zeroComplement tree parts incoming outgoing different d)
        (chart.symm (residual, spectators)) =
      chart.symm (order.foldl (fun values i => Function.update values i 0) residual, spectators) := by
  intro chart
  induction order generalizing residual with
  | nil => rfl
  | cons i order ih =>
      simp only [List.foldl_cons]
      rw [zeroComplement_joint_inverse tree parts incoming outgoing different
        ownIncoming ownOutgoing d residual spectators i]
      exact ih (Function.update residual i 0)

private theorem fold_zero_apply {J : Type*} [DecidableEq J]
    (order : List J) (values : J → PhasePoint d) (j : J) :
    (order.foldl (fun r i => Function.update r i 0) values) j =
      if j ∈ order then 0 else values j := by
  induction order generalizing values with
  | nil => simp
  | cons i order ih =>
      rw [List.foldl_cons, ih]
      by_cases member : j ∈ order
      · simp [member]
      · by_cases equal : j = i
        · subst j
          simp [member]
        · simp [member, equal]

/-- Any enumeration covering the actual selected terminal set reaches
the SAME simultaneous zero source. No independent per-row limit occurs. -/
theorem zeroComplement_complete_fold
    (incoming outgoing : I → RootCoordinate tree)
    (different : ∀ i : I, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i : I, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i : I, rootCoordinateOwner tree (outgoing i) = i.val) (d : ℕ)
    (order : List I) (complete : ∀ i : I, i ∈ order)
    (residual : I → PhasePoint d)
    (spectators : {other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d) :
    let chart := simultaneousResidualChart tree parts incoming outgoing different
      ownIncoming ownOutgoing d
    order.foldl (zeroComplement tree parts incoming outgoing different d)
        (chart.symm (residual, spectators)) = chart.symm (0, spectators) := by
  intro chart
  rw [zeroComplement_fold_joint_inverse tree parts incoming outgoing different
    ownIncoming ownOutgoing d order residual spectators]
  have zero : order.foldl (fun values i => Function.update values i 0) residual = 0 := by
    funext i
    simpa only [ite_eq_left (complete i), Pi.zero_apply] using fold_zero_apply d order residual i
  rw [zero]

end

end Boltzmann.Molecule.ActualJointZeroFold
