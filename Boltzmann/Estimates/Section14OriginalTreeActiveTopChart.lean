module

public import Boltzmann.Estimates.Section14OriginalTreeTopEnergy
public import Boltzmann.Molecule.Section14OriginalTreeActiveInputs

/-!
# Section 14: the full active tuple is the original fixed-root chart

Every original free owner is inserted once in the actual schedule. All
fixed top coordinates keep the supplied root phase. The resulting full
tuple is exactly (14.7), with native atom reindexing and no alignment
hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory RetainedFixedTopDisintegration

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

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "Lines" => Definition73LinePhaseConfiguration d M.data.incidence

private theorem active_outside (count : ℕ) (bound : count ≤ M.data.incidence.atomCount)
    (base : Lines) (values : Fin count → PhasePoint d) (line : M.data.incidence.Line)
    (outside : ∀ index : Fin M.data.incidence.atomCount,
      M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index ≠ line) :
    M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule count bound base values line = base line := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change Function.update
        (M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule count
          (Nat.le_trans (Nat.le_succ count) bound) base (fun index => values index.castSucc))
        (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule
          ⟨count, Nat.lt_of_succ_le bound⟩) (values (Fin.last count)) line = _
      exact (Function.update_of_ne (Ne.symm (outside ⟨count, Nat.lt_of_succ_le bound⟩)) _ _).trans (ih _ _)

/-- Fixed top lines retain their original background at every prefix. -/
theorem section14OriginalTreeActiveTop_fixed (count : ℕ) (bound : count ≤ M.data.incidence.atomCount)
    (base : Lines) (values : Fin count → PhasePoint d)
    (line : FixedTopLine (B).wellFormed.linePathWellFormed) :
    M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule count bound base values line.1 = base line.1 := by
  apply active_outside
  intro index equal
  let free := (M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero) (schedule.atomAt index)
  have absent := free.2
  have equal' : free.1 = line.1 := equal
  rw [equal'] at absent
  exact absent line.2

/-- The full schedule's active inputs are exactly the original root/free
chart, with the actual atom permutation and coefficient one. -/
theorem section14OriginalTreeActiveTop_full (z : PhasePoint d)
    (values : Fin M.data.incidence.atomCount → PhasePoint d) :
    M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule
      M.data.incidence.atomCount le_rfl (fun _ => z) values =
      M.section14OriginalTreeTopInput uniqueRoot connected hasAtom allDescendants rhoZero z
        (MeasurableEquiv.piCongrLeft (fun _ : M.data.incidence.Atom => PhasePoint d) schedule.atomAt values) := by
  let path := (B).wellFormed.linePathWellFormed
  let freeIndex := M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero
  let active := M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule
    M.data.incidence.atomCount le_rfl (fun _ => z) values
  change active = (topSplit path).symm ((fun _ => z),
    MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine path => PhasePoint d) freeIndex
      (MeasurableEquiv.piCongrLeft (fun _ : M.data.incidence.Atom => PhasePoint d) schedule.atomAt values))
  apply (topSplit path).injective
  rw [(topSplit path).apply_symm_apply, topSplit_apply]
  apply Prod.ext
  · funext edge
    exact M.section14OriginalTreeActiveTop_fixed uniqueRoot connected hasAtom allDescendants rhoZero schedule
      M.data.incidence.atomCount le_rfl (fun _ => z) values ((fixedTopLineEquiv path).symm edge)
  · funext line
    obtain ⟨index, rfl⟩ := (schedule.atomAt.trans freeIndex).surjective line
    change active (freeIndex (schedule.atomAt index)).1 = _
    have read := M.section14OriginalTreeActiveTop_read uniqueRoot connected hasAtom allDescendants rhoZero schedule
      M.data.incidence.atomCount le_rfl (fun _ => z) values index
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply
      freeIndex (β := fun _ : ComplementTopLine path => PhasePoint d)
      (MeasurableEquiv.piCongrLeft (fun _ : M.data.incidence.Atom => PhasePoint d) schedule.atomAt values)
      (schedule.atomAt index)
    have atomCoordinate := MeasurableEquiv.piCongrLeft_apply_apply
      schedule.atomAt (β := fun _ : M.data.incidence.Atom => PhasePoint d) values index
    exact read.trans (coordinate.trans atomCoordinate).symm

end

end Boltzmann.Molecule.LabeledMolecule
