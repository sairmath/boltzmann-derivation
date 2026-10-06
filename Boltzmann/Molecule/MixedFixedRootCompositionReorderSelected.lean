module

public import Boltzmann.Molecule.MixedFixedRootCompositionReorderStatement
public import Boltzmann.Molecule.ActualThreeOriginalAtomReadback

/-!
# The (9.66) reordering, file 3: the selected sites and their charts

Locked arXiv:2408.07818v3, (9.65)–(9.66) (printed pp. 87–88): the selected
normal `{3}` leaves carry `dΩ = dt_n dω_n dv_{e2(n)}`.

The interface (`MixedFixedRootCompositionReorderStatement`) fixes the
selected atoms, their actual terminals, the head-first angular chart and the
terminal-named chart. This file reads them back:
* the head-first chart and the terminal names at each selected node
  (index zero is the current selected site; kept nodes only apply the free
  decoder), and the terminal chart read back at a head-first index;
* `parameterCoordinates`: the selected parameters indexed by the literal
  selected original atoms, in the same head-first order;
* the parameter projection of an angle tuple, read at a selected atom, is the
  clock and partner of the SAME terminal-named angle, with the same normal for
  a C atom and zero for an O atom; the parameter reader of a state, read at a
  selected atom, has that atom's original clock;
* hence `TimeReadbackStatement` (`timeReadback`), and the decoding of every
  atom of a selected terminal to its selected original atom, with its kind.

Nonclaims: no source law, flux or support statement is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Reorder

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularChart ActualNativeKeptFreeReadback
open ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition ActualTerminalCutClass
open ActualComponentCarrierPartition ActualThreeOriginalAtomReadback

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-! ## The terminal chart read back at a head-first index -/

/-- Recovering the recursive angles reads the supplied variable at the SAME
actual terminal owner of the head-first index. -/
theorem terminalCoordinates_symm_apply (spine : CoSpine tree) (d : ℕ)
    (named : ↥(selectedTerminalComponents spine) → AngularVariables d)
    (index : Fin (selectedCount spine)) :
    angularCoordinates spine d ((terminalCoordinates spine d).symm named) index =
      named (selectedTerminalEquiv spine index) := by
  calc
    angularCoordinates spine d ((terminalCoordinates spine d).symm named) index =
        terminalCoordinates spine d ((terminalCoordinates spine d).symm named)
          (selectedTerminalEquiv spine index) :=
      (terminalCoordinates_apply spine d ((terminalCoordinates spine d).symm named) index).symm
    _ = named (selectedTerminalEquiv spine index) :=
      congrFun ((terminalCoordinates spine d).apply_symm_apply named)
        (selectedTerminalEquiv spine index)

private theorem angular_prepend_readback (n d : ℕ)
    (head : AngularVariables d) (tail : Fin n → AngularVariables d) :
    let chart := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => AngularVariables d) 0
    chart.symm (head, tail) 0 = head ∧
      ∀ index : Fin n, chart.symm (head, tail) index.succ = tail index := by
  dsimp only
  have readback := (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n + 1) => AngularVariables d) 0).apply_symm_apply (head, tail)
  constructor
  · exact congrArg Prod.fst readback
  · intro index
    exact congrFun (congrArg Prod.snd readback) index

/-! ## The charts at each node -/

section Kept

variable (selection : Finset data.incidence.Atom) (step : KeptStep data wf selection)
  (free : CutTree (Out data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true)) (next : CoSpine free)

/-- A kept node adds no coordinate. -/
theorem angularCoordinates_kept (d : ℕ) (theta : Angles (.kept selection step free next) d) :
    angularCoordinates (.kept selection step free next) d theta =
      angularCoordinates next d theta :=
  rfl

/-- A kept node names its inherited selected terminals inside its free child. -/
theorem selectedTerminalEquiv_kept (index : Fin (selectedCount next)) :
    (selectedTerminalEquiv (.kept selection step free next) index).val =
      Sum.inl ((selectedTerminalEquiv next index).val) :=
  terminalOfOriginalAtom_inl selection free _ (selectedAtomAt next index)

end Kept

section SelectedO

variable {source target : MoleculeData} (deletion : ODeletion source target)
  (shape : (Out source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom)
    false).incidence.PieceIsThree Finset.univ Finset.univ)
  (free : CutTree (Out source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)) (next : CoSpine free)

theorem selectedAtomAt_normalSelect :
    selectedAtomAt (.normalSelect deletion shape free next)
        (0 : Fin (selectedCount next + 1)) = deletion.site.atom ∧
      ∀ index : Fin (selectedCount next),
        selectedAtomAt (.normalSelect deletion shape free next) index.succ =
          (generalCutOutputAtomEquiv source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true (selectedAtomAt next index)).val :=
  ⟨rfl, fun _ => rfl⟩

theorem selectedTerminalEquiv_normalSelect :
    (selectedTerminalEquiv (.normalSelect deletion shape free next)
        (0 : Fin (selectedCount next + 1))).val =
        terminalOfOriginalAtom (CutTree.cut (data := source)
          (wellFormed := deletion.sourceWellFormed) (Finset.univ.erase deletion.site.atom) free
          (.leaf _ (generalCutOutputData_wellFormed source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false))) deletion.site.atom ∧
      ∀ index : Fin (selectedCount next),
        (selectedTerminalEquiv (.normalSelect deletion shape free next) index.succ).val =
          Sum.inl ((selectedTerminalEquiv next index).val) := by
  refine ⟨rfl, ?_⟩
  intro index
  exact terminalOfOriginalAtom_inl (Finset.univ.erase deletion.site.atom) free _
    (selectedAtomAt next index)

/-- The selected O site reads the head angle; the successors read the tail. -/
theorem angularCoordinates_normalSelect (d : ℕ)
    (theta : Angles (.normalSelect deletion shape free next) d) :
    angularCoordinates (.normalSelect deletion shape free next) d theta
        (0 : Fin (selectedCount next + 1)) = theta.1 ∧
      ∀ index : Fin (selectedCount next),
        angularCoordinates (.normalSelect deletion shape free next) d theta index.succ =
          angularCoordinates next d theta.2 index :=
  angular_prepend_readback (selectedCount next) d theta.1 (angularCoordinates next d theta.2)

end SelectedO

section SelectedC

variable {source : MoleculeData} (path : source.WellFormed) (site : source.incidence.Atom)
  (kind : source.incidence.atomKind site = .C)
  (shape : (Out source path (Finset.univ.erase site) false).incidence.PieceIsThree
    Finset.univ Finset.univ)
  (free : CutTree (Out source path (Finset.univ.erase site) true)
    (generalCutOutputData_wellFormed source path (Finset.univ.erase site) true))
  (next : CoSpine free)

theorem selectedAtomAt_collisionSelect :
    selectedAtomAt (.collisionSelect path site kind shape free next)
        (0 : Fin (selectedCount next + 1)) = site ∧
      ∀ index : Fin (selectedCount next),
        selectedAtomAt (.collisionSelect path site kind shape free next) index.succ =
          (generalCutOutputAtomEquiv source path (Finset.univ.erase site) true
            (selectedAtomAt next index)).val :=
  ⟨rfl, fun _ => rfl⟩

theorem selectedTerminalEquiv_collisionSelect :
    (selectedTerminalEquiv (.collisionSelect path site kind shape free next)
        (0 : Fin (selectedCount next + 1))).val =
        terminalOfOriginalAtom (CutTree.cut (data := source) (wellFormed := path)
          (Finset.univ.erase site) free
          (.leaf _ (generalCutOutputData_wellFormed source path (Finset.univ.erase site) false)))
          site ∧
      ∀ index : Fin (selectedCount next),
        (selectedTerminalEquiv (.collisionSelect path site kind shape free next) index.succ).val =
          Sum.inl ((selectedTerminalEquiv next index).val) := by
  refine ⟨rfl, ?_⟩
  intro index
  exact terminalOfOriginalAtom_inl (Finset.univ.erase site) free _ (selectedAtomAt next index)

/-- The selected C site reads the head angle; the successors read the tail. -/
theorem angularCoordinates_collisionSelect (d : ℕ)
    (theta : Angles (.collisionSelect path site kind shape free next) d) :
    angularCoordinates (.collisionSelect path site kind shape free next) d theta
        (0 : Fin (selectedCount next + 1)) = theta.1 ∧
      ∀ index : Fin (selectedCount next),
        angularCoordinates (.collisionSelect path site kind shape free next) d theta index.succ =
          angularCoordinates next d theta.2 index :=
  angular_prepend_readback (selectedCount next) d theta.1 (angularCoordinates next d theta.2)

end SelectedC

/-! ## Parameters indexed by the selected original atoms -/

/-- The nested parameter tuple read at a head-first index. -/
def indexedParameter {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) (d : ℕ) (parameters : Parameters spine d) :
    Fin (selectedCount spine) → ℝ × (Velocity d × Velocity d) :=
  match spine with
  | .leaf _ _ => Fin.elim0
  | .kept _ _ _ next => indexedParameter next d parameters
  | .normalSelect _ _ _ next => Fin.cons parameters.1 (indexedParameter next d parameters.2)
  | .collisionSelect _ _ _ _ _ next => Fin.cons parameters.1 (indexedParameter next d parameters.2)

private def ofIndexed {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) (d : ℕ)
    (values : Fin (selectedCount spine) → ℝ × (Velocity d × Velocity d)) : Parameters spine d :=
  match spine with
  | .leaf _ _ => PUnit.unit
  | .kept _ _ _ next => ofIndexed next d values
  | .normalSelect _ _ _ next =>
      (values (0 : Fin (selectedCount next + 1)), ofIndexed next d (fun i => values i.succ))
  | .collisionSelect _ _ _ _ _ next =>
      (values (0 : Fin (selectedCount next + 1)), ofIndexed next d (fun i => values i.succ))

private theorem ofIndexed_indexedParameter (spine : CoSpine tree) (d : ℕ) :
    ∀ parameters, ofIndexed spine d (indexedParameter spine d parameters) = parameters := by
  induction spine with
  | leaf _ _ => intro parameters; exact Subsingleton.elim _ _
  | kept _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih => intro parameters; exact Prod.ext rfl (ih parameters.2)
  | collisionSelect _ _ _ _ _ next ih => intro parameters; exact Prod.ext rfl (ih parameters.2)

private theorem indexedParameter_ofIndexed (spine : CoSpine tree) (d : ℕ) :
    ∀ values, indexedParameter spine d (ofIndexed spine d values) = values := by
  induction spine with
  | leaf _ _ => intro values; funext index; exact Fin.elim0 index
  | kept _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih =>
      intro values
      funext index
      cases index using Fin.cases with
      | zero => rfl
      | succ index => exact congrFun (ih (fun i => values i.succ)) index
  | collisionSelect _ _ _ _ _ next ih =>
      intro values
      funext index
      cases index using Fin.cases with
      | zero => rfl
      | succ index => exact congrFun (ih (fun i => values i.succ)) index

private theorem measurable_indexedParameter (spine : CoSpine tree) (d : ℕ) :
    ∀ index, Measurable (fun parameters => indexedParameter spine d parameters index) := by
  induction spine with
  | leaf _ _ => intro index; exact Fin.elim0 index
  | kept _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih =>
      intro index
      cases index using Fin.cases with
      | zero => exact measurable_fst
      | succ index => exact (ih index).comp measurable_snd
  | collisionSelect _ _ _ _ _ next ih =>
      intro index
      cases index using Fin.cases with
      | zero => exact measurable_fst
      | succ index => exact (ih index).comp measurable_snd

private theorem measurable_ofIndexed (spine : CoSpine tree) (d : ℕ) :
    Measurable (ofIndexed spine d) := by
  induction spine with
  | leaf _ _ => exact measurable_const
  | kept _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih =>
      exact (measurable_pi_apply (0 : Fin (selectedCount next + 1))).prodMk
        (ih.comp (measurable_pi_iff.mpr (fun index => measurable_pi_apply index.succ)))
  | collisionSelect _ _ _ _ _ next ih =>
      exact (measurable_pi_apply (0 : Fin (selectedCount next + 1))).prodMk
        (ih.comp (measurable_pi_iff.mpr (fun index => measurable_pi_apply index.succ)))

private def indexedCoordinates (spine : CoSpine tree) (d : ℕ) :
    Parameters spine d ≃ᵐ (Fin (selectedCount spine) → ℝ × (Velocity d × Velocity d)) where
  toFun := indexedParameter spine d
  invFun := ofIndexed spine d
  left_inv := ofIndexed_indexedParameter spine d
  right_inv := indexedParameter_ofIndexed spine d
  measurable_toFun := measurable_pi_iff.mpr (measurable_indexedParameter spine d)
  measurable_invFun := measurable_ofIndexed spine d

/-- **Measurable coordinates of the selected parameters indexed by the
selected original atoms**, through the head-first site equivalence. -/
def parameterCoordinates (spine : CoSpine tree) (d : ℕ) :
    Parameters spine d ≃ᵐ (↥(selectedAtoms spine) → ℝ × (Velocity d × Velocity d)) :=
  (indexedCoordinates spine d).trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : ↥(selectedAtoms spine) => ℝ × (Velocity d × Velocity d))
      (selectedAtomEquiv spine))

/-- The coordinates at the site of a head-first index are the nested value at
that index. -/
theorem parameterCoordinates_selectedAtomEquiv (spine : CoSpine tree) (d : ℕ)
    (parameters : Parameters spine d) (index : Fin (selectedCount spine)) :
    parameterCoordinates spine d parameters (selectedAtomEquiv spine index) =
      indexedParameter spine d parameters index := by
  change (MeasurableEquiv.piCongrLeft
    (fun _ : ↥(selectedAtoms spine) => ℝ × (Velocity d × Velocity d))
    (selectedAtomEquiv spine)) (indexedParameter spine d parameters)
      (selectedAtomEquiv spine index) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ => ℝ × (Velocity d × Velocity d)) (selectedAtomEquiv spine)
    (indexedParameter spine d parameters) index

private theorem indexed_projection (spine : CoSpine tree) (d : ℕ) :
    ∀ theta index,
      indexedParameter spine d (parameterProjection spine d theta) index =
        ((angularCoordinates spine d theta index).1,
          ((angularCoordinates spine d theta index).2.2,
            if data.incidence.atomKind (selectedAtomAt spine index) = .C then
              ((angularCoordinates spine d theta index).2.1 : Velocity d) else 0)) := by
  induction spine with
  | leaf _ _ => intro theta index; exact Fin.elim0 index
  | @kept data wf selection step free next ih =>
      intro theta index
      have kindRead := generalCutOutput_atomKind data wf selection true (selectedAtomAt next index)
      change _ = ((angularCoordinates next d theta index).1,
        ((angularCoordinates next d theta index).2.2,
          if data.incidence.atomKind (generalCutOutputAtomEquiv data wf selection true
            (selectedAtomAt next index)).val = .C then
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
              if source.incidence.atomKind (generalCutOutputAtomEquiv source
                deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true
                (selectedAtomAt next index)).val = .C then
                ((angularCoordinates next d theta.2 index).2.1 : Velocity d) else 0))
          have result := ih theta.2 index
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
          simp only
            [(angularCoordinates_collisionSelect path site kind shape free next d theta).2 index]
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

/-- **The projected parameters at a selected atom** are the clock and partner
of its SAME terminal-named angle, with that normal for C and zero for O. -/
theorem parameterCoordinates_parameterProjection (spine : CoSpine tree) (d : ℕ)
    (theta : Angles spine d) (atom : ↥(selectedAtoms spine)) :
    let named := terminalCoordinates spine d theta (selectedAtomTerminalEquiv spine atom)
    parameterCoordinates spine d (parameterProjection spine d theta) atom =
      (named.1, (named.2.2,
        if data.incidence.atomKind atom.val = .C then (named.2.1 : Velocity d) else 0)) := by
  obtain ⟨index, rfl⟩ := (selectedAtomEquiv spine).surjective atom
  dsimp only
  have named := terminalCoordinates_apply spine d theta index
  change terminalCoordinates spine d theta
    (selectedAtomTerminalEquiv spine (selectedAtomEquiv spine index)) = _ at named
  rw [parameterCoordinates_selectedAtomEquiv, named]
  exact indexed_projection spine d theta index

private theorem indexed_reader_time (spine : CoSpine tree) (d : ℕ) :
    ∀ choices orientations full epsilon state index,
      (indexedParameter spine d
        (parameterReader spine choices orientations full d epsilon state) index).1 =
        state.2 (selectedAtomAt spine index) := by
  induction spine with
  | leaf _ _ => intro choices orientations full epsilon state index; exact Fin.elim0 index
  | @kept data wf selection step free next ih =>
      intro choices orientations full epsilon state index
      exact ih choices orientations (generalCutOutput_free_isFull _ wf selection full) epsilon
        (freeReader _ wf selection d state) index
  | normalSelect deletion shape free next ih =>
      intro choices orientations full epsilon state index
      cases index using Fin.cases with
      | zero => rfl
      | succ index =>
          exact ih choices.2 orientations.2 (generalCutOutput_free_isFull
            _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full) epsilon
            (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state)
            index
  | collisionSelect path site kind shape free next ih =>
      intro choices orientations full epsilon state index
      cases index using Fin.cases with
      | zero =>
          change (ActualMixedParameterReader.cHeadParameterReader _ path site full kind shape
            choices.1 d epsilon state).1 = state.2 site
          cases choices.1 <;> rfl
      | succ index =>
          exact ih choices.2 orientations (generalCutOutput_free_isFull
            _ path (Finset.univ.erase site) full) epsilon
            (freeReader _ path (Finset.univ.erase site) d state) index

/-- **Each selected parameter clock is the original clock** of its selected
atom, on every complete state. -/
theorem parameterCoordinates_parameterReader_time (spine : CoSpine tree)
    (choices : Choices spine) (orientations : Orientations spine)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (atom : ↥(selectedAtoms spine)) :
    (parameterCoordinates spine d
      (parameterReader spine choices orientations full d epsilon state) atom).1 =
      state.2 atom.val := by
  obtain ⟨index, rfl⟩ := (selectedAtomEquiv spine).surjective atom
  rw [parameterCoordinates_selectedAtomEquiv]
  exact indexed_reader_time spine d choices orientations full epsilon state index

/-- **The selected clocks read back** (`TimeReadbackStatement`). -/
theorem timeReadback : TimeReadbackStatement := by
  intro data wf tree spine choices orientations full d epsilon theta state same atom
  have projected := congrArg (fun value : ℝ × (Velocity d × Velocity d) => value.1)
    (parameterCoordinates_parameterProjection spine d theta atom)
  rw [same] at projected
  exact projected.symm.trans
    (parameterCoordinates_parameterReader_time spine choices orientations full d epsilon state atom)

/-! ## The atoms of the selected terminals -/

private theorem decoded_eq_of_same_owner
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (first second : data.incidence.Atom)
    (firstOwner : terminalOfOriginalAtom tree first = terminal)
    (secondOwner : terminalOfOriginalAtom tree second = terminal) : first = second := by
  obtain ⟨atom, allAtoms, _degree⟩ := shape
  have onlyAtom (other : (terminalData tree terminal).incidence.Atom) : other = atom := by
    have member := Finset.mem_univ other
    rw [allAtoms] at member
    exact Finset.mem_singleton.mp member
  obtain ⟨⟨firstTerminal, firstAtom⟩, rfl⟩ := (terminalAtomSigmaEquiv tree).surjective first
  obtain ⟨⟨secondTerminal, secondAtom⟩, rfl⟩ := (terminalAtomSigmaEquiv tree).surjective second
  rw [terminalOfOriginalAtom_sigma] at firstOwner secondOwner
  subst firstTerminal
  subst secondTerminal
  rw [onlyAtom firstAtom, onlyAtom secondAtom]

/-- Every atom of a selected terminal decodes to its selected original atom. -/
theorem selectedTerminalAtom_decode (spine : CoSpine tree)
    (terminal : ↥(selectedTerminalComponents spine))
    (atom : (terminalData tree terminal.val).incidence.Atom) :
    terminalAtomSigmaEquiv tree ⟨terminal.val, atom⟩ =
      ((selectedAtomTerminalEquiv spine).symm terminal).val := by
  have owner : terminalOfOriginalAtom tree
      ((selectedAtomTerminalEquiv spine).symm terminal).val = terminal.val :=
    congrArg Subtype.val ((selectedAtomTerminalEquiv spine).apply_symm_apply terminal)
  exact decoded_eq_of_same_owner terminal.val
    (selectedTerminalComponents_pieceIsThree spine terminal.val terminal.property)
    _ _ (terminalOfOriginalAtom_sigma tree terminal.val atom) owner

/-- The literal C/O kind of a selected terminal atom is that of its selected
original atom. -/
theorem selectedTerminalAtom_kind (spine : CoSpine tree)
    (terminal : ↥(selectedTerminalComponents spine))
    (atom : (terminalData tree terminal.val).incidence.Atom) :
    (terminalData tree terminal.val).incidence.atomKind atom =
      data.incidence.atomKind ((selectedAtomTerminalEquiv spine).symm terminal).val := by
  rw [← terminalAtomSigmaEquiv_kind tree terminal.val atom,
    selectedTerminalAtom_decode spine terminal atom]

/-- At a head-first index, every atom of its terminal decodes to that site. -/
theorem selectedTerminalEquiv_atom_decode (spine : CoSpine tree)
    (index : Fin (selectedCount spine))
    (atom : (terminalData tree (selectedTerminalEquiv spine index).val).incidence.Atom) :
    terminalAtomSigmaEquiv tree ⟨(selectedTerminalEquiv spine index).val, atom⟩ =
      selectedAtomAt spine index :=
  (selectedTerminalAtom_decode spine (selectedTerminalEquiv spine index) atom).trans
    (congrArg Subtype.val ((selectedAtomTerminalEquiv spine).symm_apply_apply
      (selectedAtomEquiv spine index)))

end

end Boltzmann.Molecule.MixedFixedRootComposition.Reorder
