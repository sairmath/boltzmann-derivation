module

public import Boltzmann.Molecule.ActualMixedParameterReader
public import Boltzmann.Molecule.ActualTerminalNamedAngularSource

/-!
# Actual original-atom coordinates for mixed selected parameters

The existing head-first selectedAtomEquiv fixes the coordinate order.
No occurrence carrier or cardinality-chosen bijection is introduced.
Selected heads read their literal site, tails follow the actual FREE atom
decoder, and terminal naming uses the existing selectedAtomTerminalEquiv.
The parameter projection records the SAME named clock and partner, and
the SAME C normal vector (zero for O). No source or support law is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedParameterCoordinates

open Classical MeasureTheory
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedSelectedTerminalMap ActualSelectedAngularSiteOrder
open ActualMixedParameterReader ActualNormalThreeAngularChart MixedSelectedAngularCoordinates
open ActualTerminalNamedAngularSource ActualNativeKeptFreeReadback
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

private def indexedValue {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ)
    (parameters : Parameters selection d) :
    Fin (selectedCount selection) → ℝ × (Velocity d × Velocity d) :=
  match selection with
  | .leaf _ _ => Fin.elim0
  | .normalKeep _ _ _ next => indexedValue next d parameters
  | .normalSelect _ _ _ next => Fin.cons parameters.1 (indexedValue next d parameters.2)
  | .sameSideTwo _ _ _ _ next => indexedValue next d parameters
  | .mixedTwo _ _ _ _ _ _ _ _ _ next => indexedValue next d parameters
  | .collisionKeep _ _ _ _ _ next => indexedValue next d parameters
  | .collisionSelect _ _ _ _ _ next => Fin.cons parameters.1 (indexedValue next d parameters.2)

private def ofIndexed {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ)
    (values : Fin (selectedCount selection) → ℝ × (Velocity d × Velocity d)) :
    Parameters selection d :=
  match selection with
  | .leaf _ _ => PUnit.unit
  | .normalKeep _ _ _ next => ofIndexed next d values
  | .normalSelect _ _ _ next =>
      (values (0 : Fin (selectedCount next + 1)), ofIndexed next d (fun i => values i.succ))
  | .sameSideTwo _ _ _ _ next => ofIndexed next d values
  | .mixedTwo _ _ _ _ _ _ _ _ _ next => ofIndexed next d values
  | .collisionKeep _ _ _ _ _ next => ofIndexed next d values
  | .collisionSelect _ _ _ _ _ next =>
      (values (0 : Fin (selectedCount next + 1)), ofIndexed next d (fun i => values i.succ))

private theorem ofIndexed_indexedValue (selection : Selection tree) (d : ℕ) :
    ∀ parameters, ofIndexed selection d (indexedValue selection d parameters) = parameters := by
  induction selection with
  | leaf _ _ => intro parameters; exact Subsingleton.elim _ _
  | normalKeep _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih => intro parameters; exact Prod.ext rfl (ih parameters.2)
  | sameSideTwo _ _ _ _ next ih => exact ih
  | mixedTwo _ _ _ _ _ _ _ _ _ next ih => exact ih
  | collisionKeep _ _ _ _ _ next ih => exact ih
  | collisionSelect _ _ _ _ _ next ih => intro parameters; exact Prod.ext rfl (ih parameters.2)

private theorem indexedValue_ofIndexed (selection : Selection tree) (d : ℕ) :
    ∀ values, indexedValue selection d (ofIndexed selection d values) = values := by
  induction selection with
  | leaf _ _ => intro values; funext index; exact Fin.elim0 index
  | normalKeep _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih =>
      intro values
      funext index
      cases index using Fin.cases with
      | zero => rfl
      | succ index => exact congrFun (ih (fun i => values i.succ)) index
  | sameSideTwo _ _ _ _ next ih => exact ih
  | mixedTwo _ _ _ _ _ _ _ _ _ next ih => exact ih
  | collisionKeep _ _ _ _ _ next ih => exact ih
  | collisionSelect _ _ _ _ _ next ih =>
      intro values
      funext index
      cases index using Fin.cases with
      | zero => rfl
      | succ index => exact congrFun (ih (fun i => values i.succ)) index

private theorem measurable_indexedValue (selection : Selection tree) (d : ℕ) :
    ∀ index, Measurable (fun parameters => indexedValue selection d parameters index) := by
  induction selection with
  | leaf _ _ => intro index; exact Fin.elim0 index
  | normalKeep _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih =>
      intro index
      cases index using Fin.cases with
      | zero => exact measurable_fst
      | succ index => exact (ih index).comp measurable_snd
  | sameSideTwo _ _ _ _ next ih => exact ih
  | mixedTwo _ _ _ _ _ _ _ _ _ next ih => exact ih
  | collisionKeep _ _ _ _ _ next ih => exact ih
  | collisionSelect _ _ _ _ _ next ih =>
      intro index
      cases index using Fin.cases with
      | zero => exact measurable_fst
      | succ index => exact (ih index).comp measurable_snd

private theorem measurable_ofIndexed (selection : Selection tree) (d : ℕ) :
    Measurable (ofIndexed selection d) := by
  induction selection with
  | leaf _ _ => exact measurable_const
  | normalKeep _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih =>
      exact (measurable_pi_apply (0 : Fin (selectedCount next + 1))).prodMk
        (ih.comp (measurable_pi_iff.mpr (fun index => measurable_pi_apply index.succ)))
  | sameSideTwo _ _ _ _ next ih => exact ih
  | mixedTwo _ _ _ _ _ _ _ _ _ next ih => exact ih
  | collisionKeep _ _ _ _ _ next ih => exact ih
  | collisionSelect _ _ _ _ _ next ih =>
      exact (measurable_pi_apply (0 : Fin (selectedCount next + 1))).prodMk
        (ih.comp (measurable_pi_iff.mpr (fun index => measurable_pi_apply index.succ)))

private def indexedCoordinates (selection : Selection tree) (d : ℕ) :
    Parameters selection d ≃ᵐ (Fin (selectedCount selection) → ℝ × (Velocity d × Velocity d)) where
  toFun := indexedValue selection d
  invFun := ofIndexed selection d
  left_inv := ofIndexed_indexedValue selection d
  right_inv := indexedValue_ofIndexed selection d
  measurable_toFun := measurable_pi_iff.mpr (measurable_indexedValue selection d)
  measurable_invFun := measurable_ofIndexed selection d

/-- Measurable coordinates indexed by the actual selected ORIGINAL atoms.
The existing literal head-first site equivalence fixes both directions. -/
def parameterCoordinates (selection : Selection tree) (d : ℕ) :
    Parameters selection d ≃ᵐ (↥(selectedOriginalAtoms selection) → ℝ × (Velocity d × Velocity d)) :=
  (indexedCoordinates selection d).trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : ↥(selectedOriginalAtoms selection) => ℝ × (Velocity d × Velocity d))
      (selectedAtomEquiv selection))

private theorem coordinates_at_index (selection : Selection tree) (d : ℕ)
    (parameters : Parameters selection d) (index : Fin (selectedCount selection)) :
    parameterCoordinates selection d parameters (selectedAtomEquiv selection index) =
      indexedValue selection d parameters index := by
  change (MeasurableEquiv.piCongrLeft
    (fun _ : ↥(selectedOriginalAtoms selection) => ℝ × (Velocity d × Velocity d))
    (selectedAtomEquiv selection)) (indexedValue selection d parameters)
      (selectedAtomEquiv selection index) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ => ℝ × (Velocity d × Velocity d)) (selectedAtomEquiv selection)
    (indexedValue selection d parameters) index

private theorem indexed_projection (selection : Selection tree) (d : ℕ) :
    ∀ theta index,
      indexedValue selection d (parameterProjection selection d theta) index =
        ((angularCoordinates selection d theta index).1,
          ((angularCoordinates selection d theta index).2.2,
            if data.incidence.atomKind (selectedAtomAt selection index) = .C then
              ((angularCoordinates selection d theta index).2.1 : Velocity d) else 0)) := by
  induction selection with
  | leaf _ _ => intro theta index; exact Fin.elim0 index
  | @normalKeep source target deletion shape free next ih =>
      intro theta index
      have kindRead := generalCutOutput_atomKind source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true (selectedAtomAt next index)
      change _ = ((angularCoordinates next d theta index).1,
        ((angularCoordinates next d theta index).2.2,
          if source.incidence.atomKind (generalCutOutputAtomEquiv source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true (selectedAtomAt next index)).val = .C then
            ((angularCoordinates next d theta index).2.1 : Velocity d) else 0))
      have result := ih theta index
      rw [kindRead] at result
      exact result
  | @normalSelect source target deletion shape free next ih =>
      intro theta index
      cases index using Fin.cases with
      | zero =>
          simp only [(angularCoordinates_normalSelect deletion shape free next d theta).1]
          change (theta.1.1, (theta.1.2.2, 0)) =
            (theta.1.1, (theta.1.2.2,
              if source.incidence.atomKind deletion.site.atom = .C then
                (theta.1.2.1 : Velocity d) else 0))
          rw [deletion.site.isO]; rfl
      | succ index =>
          simp only [(angularCoordinates_normalSelect deletion shape free next d theta).2 index]
          have kindRead := generalCutOutput_atomKind source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true (selectedAtomAt next index)
          change _ = ((angularCoordinates next d theta.2 index).1,
            ((angularCoordinates next d theta.2 index).2.2,
              if source.incidence.atomKind (generalCutOutputAtomEquiv source deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) true (selectedAtomAt next index)).val = .C then
                ((angularCoordinates next d theta.2 index).2.1 : Velocity d) else 0))
          have result := ih theta.2 index
          rw [kindRead] at result
          exact result
  | @sameSideTwo source target deletion shape sameSide free next ih =>
      intro theta index
      have kindRead := generalCutOutput_atomKind source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true (selectedAtomAt next index)
      change _ = ((angularCoordinates next d theta index).1,
        ((angularCoordinates next d theta index).2.2,
          if source.incidence.atomKind (generalCutOutputAtomEquiv source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true (selectedAtomAt next index)).val = .C then
            ((angularCoordinates next d theta index).2.1 : Velocity d) else 0))
      have result := ih theta index
      rw [kindRead] at result
      exact result
  | @mixedTwo source target deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free next ih =>
      intro theta index
      have kindRead := generalCutOutput_atomKind source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true (selectedAtomAt next index)
      change _ = ((angularCoordinates next d theta index).1,
        ((angularCoordinates next d theta index).2.2,
          if source.incidence.atomKind (generalCutOutputAtomEquiv source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true (selectedAtomAt next index)).val = .C then
            ((angularCoordinates next d theta index).2.1 : Velocity d) else 0))
      have result := ih theta index
      rw [kindRead] at result
      exact result
  | @collisionKeep source path site kind shape free next ih =>
      intro theta index
      have kindRead := generalCutOutput_atomKind source path (Finset.univ.erase site) true
        (selectedAtomAt next index)
      change _ = ((angularCoordinates next d theta index).1,
        ((angularCoordinates next d theta index).2.2,
          if source.incidence.atomKind (generalCutOutputAtomEquiv source path
            (Finset.univ.erase site) true (selectedAtomAt next index)).val = .C then
            ((angularCoordinates next d theta index).2.1 : Velocity d) else 0))
      have result := ih theta index
      rw [kindRead] at result
      exact result
  | @collisionSelect source path site kind shape free next ih =>
      intro theta index
      cases index using Fin.cases with
      | zero =>
          simp only [(angularCoordinates_collisionSelect path site kind shape free next d theta).1]
          change (theta.1.1, (theta.1.2.2, (theta.1.2.1 : Velocity d))) =
            (theta.1.1, (theta.1.2.2,
              if source.incidence.atomKind site = .C then (theta.1.2.1 : Velocity d) else 0))
          rw [kind]; rfl
      | succ index =>
          simp only [(angularCoordinates_collisionSelect path site kind shape free next d theta).2 index]
          have kindRead := generalCutOutput_atomKind source path (Finset.univ.erase site) true
            (selectedAtomAt next index)
          change _ = ((angularCoordinates next d theta.2 index).1,
            ((angularCoordinates next d theta.2 index).2.2,
              if source.incidence.atomKind (generalCutOutputAtomEquiv source path
                (Finset.univ.erase site) true (selectedAtomAt next index)).val = .C then
                ((angularCoordinates next d theta.2 index).2.1 : Velocity d) else 0))
          have result := ih theta.2 index
          rw [kindRead] at result
          exact result

/-- At every actual selected original atom, the parameter projection is the
clock and partner of its SAME terminal-named angle, with that SAME normal
for C and zero for O. No source, fullness or positive-dimension premise. -/
theorem parameterCoordinates_parameterProjection (selection : Selection tree) (d : ℕ)
    (theta : Angles selection d) (atom : ↥(selectedOriginalAtoms selection)) :
    let named := terminalCoordinates selection d theta (selectedAtomTerminalEquiv selection atom)
    parameterCoordinates selection d (parameterProjection selection d theta) atom =
      (named.1, (named.2.2,
        if data.incidence.atomKind atom.val = .C then (named.2.1 : Velocity d) else 0)) := by
  obtain ⟨index, rfl⟩ := (selectedAtomEquiv selection).surjective atom
  dsimp only
  have named := terminalCoordinates_apply selection d theta index
  change terminalCoordinates selection d theta
    (selectedAtomTerminalEquiv selection (selectedAtomEquiv selection index)) = _ at named
  rw [coordinates_at_index, named]
  exact indexed_projection selection d theta index

private theorem indexed_reader_time (selection : Selection tree) (d : ℕ) :
    ∀ choices orientations full epsilon state index,
      (indexedValue selection d
        (parameterReader selection choices orientations full d epsilon state) index).1 =
        state.2 (selectedAtomAt selection index) := by
  induction selection with
  | leaf _ _ => intro choices orientations full epsilon state index; exact Fin.elim0 index
  | normalKeep deletion shape free next ih =>
      intro choices orientations full epsilon state index
      exact ih choices orientations (ActualGeneralFreeFullness.generalCutOutput_free_isFull
        _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full) epsilon
        (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state) index
  | normalSelect deletion shape free next ih =>
      intro choices orientations full epsilon state index
      cases index using Fin.cases with
      | zero => rfl
      | succ index =>
          exact ih choices.2 orientations.2 (ActualGeneralFreeFullness.generalCutOutput_free_isFull
            _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full) epsilon
            (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state) index
  | sameSideTwo deletion shape sameSide free next ih =>
      intro choices orientations full epsilon state index
      exact ih choices orientations (ActualGeneralFreeFullness.generalCutOutput_free_isFull
        _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full) epsilon
        (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state) index
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro choices orientations full epsilon state index
      exact ih choices orientations (ActualGeneralFreeFullness.generalCutOutput_free_isFull
        _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full) epsilon
        (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state) index
  | collisionKeep path site kind shape free next ih =>
      intro choices orientations full epsilon state index
      exact ih choices.2 orientations (ActualGeneralFreeFullness.generalCutOutput_free_isFull
        _ path (Finset.univ.erase site) full) epsilon
        (freeReader _ path (Finset.univ.erase site) d state) index
  | collisionSelect path site kind shape free next ih =>
      intro choices orientations full epsilon state index
      cases index using Fin.cases with
      | zero =>
          change (cHeadParameterReader _ path site full kind shape choices.1 d epsilon state).1 =
            state.2 site
          cases choices.1 <;> rfl
      | succ index =>
          exact ih choices.2 orientations (ActualGeneralFreeFullness.generalCutOutput_free_isFull
            _ path (Finset.univ.erase site) full) epsilon
            (freeReader _ path (Finset.univ.erase site) d state) index

/-- Each selected parameter clock is exactly the corresponding original
signed clock, on every raw state. No regular-contact or sign hypothesis. -/
theorem parameterCoordinates_parameterReader_time (selection : Selection tree)
    (choices : Choices selection) (orientations : Orientations selection)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (atom : ↥(selectedOriginalAtoms selection)) :
    (parameterCoordinates selection d
      (parameterReader selection choices orientations full d epsilon state) atom).1 =
      state.2 atom.val := by
  obtain ⟨index, rfl⟩ := (selectedAtomEquiv selection).surjective atom
  rw [coordinates_at_index]
  exact indexed_reader_time selection d choices orientations full epsilon state index

section SelectedO

variable {source target : MoleculeData} (deletion : ODeletion source target)
  (shape : (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ Finset.univ)
  (free : CutTree (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) true)
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)) (next : Selection free)

/-- The actual O head is its original site (index zero); each successor
uses the existing literal FREE decoder, not a cardinality permutation. -/
@[simp] theorem parameterCoordinates_normalSelect (d : ℕ)
    (parameters : Parameters (.normalSelect deletion shape free next) d) :
    parameterCoordinates (.normalSelect deletion shape free next) d parameters
        (selectedAtomEquiv (.normalSelect deletion shape free next)
          (0 : Fin (selectedCount next + 1))) = parameters.1 ∧
      ∀ index : Fin (selectedCount next),
        parameterCoordinates (.normalSelect deletion shape free next) d parameters
          (selectedAtomEquiv (.normalSelect deletion shape free next) index.succ) =
          parameterCoordinates next d parameters.2 (selectedAtomEquiv next index) := by
  constructor
  · rw [coordinates_at_index]; rfl
  · intro index
    rw [coordinates_at_index, coordinates_at_index]; rfl

end SelectedO

section SelectedC

variable {source : MoleculeData} (path : source.WellFormed) (site : source.incidence.Atom)
  (kind : source.incidence.atomKind site = .C)
  (shape : (generalCutOutputData source path (Finset.univ.erase site) false).incidence.PieceIsThree
    Finset.univ Finset.univ)
  (free : CutTree (generalCutOutputData source path (Finset.univ.erase site) true)
    (generalCutOutputData_wellFormed source path (Finset.univ.erase site) true)) (next : Selection free)

/-- Selected C has the SAME literal head-prepend convention; kept nodes
do not contribute coordinates or reorder the inherited tail. -/
@[simp] theorem parameterCoordinates_collisionSelect (d : ℕ)
    (parameters : Parameters (.collisionSelect path site kind shape free next) d) :
    parameterCoordinates (.collisionSelect path site kind shape free next) d parameters
        (selectedAtomEquiv (.collisionSelect path site kind shape free next)
          (0 : Fin (selectedCount next + 1))) = parameters.1 ∧
      ∀ index : Fin (selectedCount next),
        parameterCoordinates (.collisionSelect path site kind shape free next) d parameters
          (selectedAtomEquiv (.collisionSelect path site kind shape free next) index.succ) =
          parameterCoordinates next d parameters.2 (selectedAtomEquiv next index) := by
  constructor
  · rw [coordinates_at_index]; rfl
  · intro index
    rw [coordinates_at_index, coordinates_at_index]; rfl

end SelectedC

end

end Boltzmann.Molecule.ActualMixedParameterCoordinates
