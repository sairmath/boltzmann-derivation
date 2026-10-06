module

public import Boltzmann.Estimates.Section92ActualSelectedAtomsB
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordShapes
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# The (9.66) word readers on the extended co-spine

Locked arXiv:2408.07818v3, (9.64)–(9.66) and (9.75) with the input of
Proposition 9.9 (printed pp. 87–90), Definitions 8.11 and 9.4, Proposition
9.3(2) and Proposition 10.4(2).

The `{33B}`-carrying analog, for the extended refined co-spine
`outputCoSpineBCore output leaf select noTwo` of a word leaf, of the word-level
readers of `MixedFixedRootCompositionReorderWord{Select,Shapes,Algebra,
Transport}` consumed by the (9.75) outer integral, together with the
co-spine readers they rest on, from
`MixedFixedRootCompositionReorder{Statement,Selected,Terminal,Trace}`.
Every statement is the original one with `wordSpine output leaf no33B`
replaced by `outputCoSpineBCore output leaf select noTwo` and every co-spine
object by its extended analog. A `thirtyThreeB` node is read exactly as a
kept node: it adds no selected coordinate, and every reader descends through
the actual free-output readers of its cut.

* co-spine charts and readers: `angularCoordinatesB`,
  `terminalCoordinatesB`, `readbackGraphB`, `parameterCoordinatesB`,
  `timeReadbackB`, `terminalReadbackB`, `overlapVelocityImage_inputsB`;
* the remaining operator: `measurable_unweightedB`, `unweighted_monoB`,
  `unweighted_const_mulB`;
* the refined plan: `mem_refinePlanFromB`;
* shapes: every complete terminal of the extended refined tree is elementary
  or atom-free (`wordTerminalShapesB`, `wordShapesB`);
* the leaf pairing: `measurable_wordPairingB`, `wordPairing_monoB`,
  `wordPairing_const_mulB`;
* the source readers on the word graph: `readbackGraph_of_wordReadbackGraphB`,
  `wordSelectedClocks_eq_of_graphB`,
  `wordSelectedClocks_mem_projectedDomain_of_graphB`,
  `wordOverlapVelocityImage_inputsB`.

The selected source clocks are `wordSelectedClocksB` of
`Section92ActualSelectedAtomsB`, reused here unchanged.

The only predicate that changes meaning is the leaf shape: a literal leaf of
the extended tree may be the actual whole `{33B}` leaf of a `thirtyThreeB`
node (`LeafShapeB`, `AllLeafShapesB`). A complete component of a whole `{33}`
molecule is atom-free or `{33}` (`component_thirtyThreeB`, the argument of
`component_fortyFour`), hence elementary, so the shape conclusion is the
original one.

## Nonclaims

No `NoThirtyThreeB` is assumed and no premise is added: `select` and `noTwo`
are the parameters of `outputCoSpineBCore`, and the extra arguments of
`build_allLeafShapesB` are those of `buildB`. No integral identity, estimate,
almost-everywhere statement or rate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.MixedFixedRootCompositionReorderWordB

open Classical MeasureTheory Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB
open Section92ActualSelectedAtomsB Section92ActualWordReadbackB Section92ActualWordPairingB
open MoleculeData.GeneralCutComponents
open scoped ENNReal BigOperators

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-! ## The selected angular charts and the readback graph

Mirrors `MixedFixedRootCompositionReorderStatement`. -/

section Statement

open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularChart ActualNativeKeptFreeReadback
open ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition ActualTerminalCutClass
open ActualComponentCarrierPartition ActualProjectedClockDomain

/-- A head-first finite chart of the independent selected angles of the
extended co-spine; a `{33B}` node adds no coordinate. -/
def angularCoordinatesB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) (d : ℕ) :
    AnglesB spine d ≃ᵐ (Fin (selectedCountB spine) → AngularVariables d) :=
  match spine with
  | .leaf _ _ =>
      MeasurableEquiv.ofUniqueOfUnique PUnit (Fin 0 → AngularVariables d)
  | .kept _ _ _ next => angularCoordinatesB next d
  | .thirtyThreeB _ _ _ next => angularCoordinatesB next d
  | .normalSelect _ _ _ next =>
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (AngularVariables d))
        (angularCoordinatesB next d)).trans
        (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (selectedCountB next + 1) => AngularVariables d) 0).symm
  | .collisionSelect _ _ _ _ _ next =>
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (AngularVariables d))
        (angularCoordinatesB next d)).trans
        (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (selectedCountB next + 1) => AngularVariables d) 0).symm

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- **The selected variables of the extended co-spine named by their actual
terminals.** -/
def terminalCoordinatesB (spine : CoSpineB tree) (d : ℕ) :
    AnglesB spine d ≃ᵐ (↥(selectedTerminalComponentsB spine) → AngularVariables d) :=
  (angularCoordinatesB spine d).trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : ↥(selectedTerminalComponentsB spine) => AngularVariables d)
      (selectedTerminalEquivB spine))

theorem terminalCoordinates_applyB (spine : CoSpineB tree) (d : ℕ) (theta : AnglesB spine d)
    (index : Fin (selectedCountB spine)) :
    terminalCoordinatesB spine d theta (selectedTerminalEquivB spine index) =
      angularCoordinatesB spine d theta index := by
  change (MeasurableEquiv.piCongrLeft
    (fun _ : ↥(selectedTerminalComponentsB spine) => AngularVariables d)
    (selectedTerminalEquivB spine)) (angularCoordinatesB spine d theta)
      (selectedTerminalEquivB spine index) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => AngularVariables d)
    (selectedTerminalEquivB spine) (angularCoordinatesB spine d theta) index

/-- Original regular contact of every atom and the literal parameter readback,
on the extended co-spine. -/
def readbackGraphB (spine : CoSpineB tree) (choices : ChoicesB spine)
    (orientations : OrientationsB spine) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    Set (ParametersB spine d × Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  {point | (∀ atom : data.incidence.Atom, point.2 ∈
      (presentations atom).definition73RegularContactStateSet epsilon) ∧
    point.1 = parameterReaderB spine choices orientations full d epsilon point.2}

end Statement

/-! ## The selected sites and their charts

Mirrors `MixedFixedRootCompositionReorderSelected`. -/

section Selected

open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularChart ActualNativeKeptFreeReadback
open ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition ActualTerminalCutClass
open ActualComponentCarrierPartition ActualThreeOriginalAtomReadback

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

-- copy of the private angular_prepend_readback in MixedFixedRootCompositionReorderSelected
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

section SelectedO

variable {source target : MoleculeData} (deletion : ODeletion source target)
  (shape : (Out source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom)
    false).incidence.PieceIsThree Finset.univ Finset.univ)
  (free : CutTree (Out source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)) (next : CoSpineB free)

/-- The selected O site reads the head angle; the successors read the tail. -/
theorem angularCoordinates_normalSelectB (d : ℕ)
    (theta : AnglesB (.normalSelect deletion shape free next) d) :
    angularCoordinatesB (.normalSelect deletion shape free next) d theta
        (0 : Fin (selectedCountB next + 1)) = theta.1 ∧
      ∀ index : Fin (selectedCountB next),
        angularCoordinatesB (.normalSelect deletion shape free next) d theta index.succ =
          angularCoordinatesB next d theta.2 index :=
  angular_prepend_readback (selectedCountB next) d theta.1 (angularCoordinatesB next d theta.2)

end SelectedO

section SelectedC

variable {source : MoleculeData} (path : source.WellFormed) (site : source.incidence.Atom)
  (kind : source.incidence.atomKind site = .C)
  (shape : (Out source path (Finset.univ.erase site) false).incidence.PieceIsThree
    Finset.univ Finset.univ)
  (free : CutTree (Out source path (Finset.univ.erase site) true)
    (generalCutOutputData_wellFormed source path (Finset.univ.erase site) true))
  (next : CoSpineB free)

/-- The selected C site reads the head angle; the successors read the tail. -/
theorem angularCoordinates_collisionSelectB (d : ℕ)
    (theta : AnglesB (.collisionSelect path site kind shape free next) d) :
    angularCoordinatesB (.collisionSelect path site kind shape free next) d theta
        (0 : Fin (selectedCountB next + 1)) = theta.1 ∧
      ∀ index : Fin (selectedCountB next),
        angularCoordinatesB (.collisionSelect path site kind shape free next) d theta
            index.succ =
          angularCoordinatesB next d theta.2 index :=
  angular_prepend_readback (selectedCountB next) d theta.1 (angularCoordinatesB next d theta.2)

end SelectedC

/-- The nested extended parameter tuple read at a head-first index. -/
def indexedParameterB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) (d : ℕ) (parameters : ParametersB spine d) :
    Fin (selectedCountB spine) → ℝ × (Velocity d × Velocity d) :=
  match spine with
  | .leaf _ _ => Fin.elim0
  | .kept _ _ _ next => indexedParameterB next d parameters
  | .thirtyThreeB _ _ _ next => indexedParameterB next d parameters
  | .normalSelect _ _ _ next => Fin.cons parameters.1 (indexedParameterB next d parameters.2)
  | .collisionSelect _ _ _ _ _ next =>
      Fin.cons parameters.1 (indexedParameterB next d parameters.2)

private def ofIndexedB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) (d : ℕ)
    (values : Fin (selectedCountB spine) → ℝ × (Velocity d × Velocity d)) :
    ParametersB spine d :=
  match spine with
  | .leaf _ _ => PUnit.unit
  | .kept _ _ _ next => ofIndexedB next d values
  | .thirtyThreeB _ _ _ next => ofIndexedB next d values
  | .normalSelect _ _ _ next =>
      (values (0 : Fin (selectedCountB next + 1)), ofIndexedB next d (fun i => values i.succ))
  | .collisionSelect _ _ _ _ _ next =>
      (values (0 : Fin (selectedCountB next + 1)), ofIndexedB next d (fun i => values i.succ))

private theorem ofIndexed_indexedParameterB (spine : CoSpineB tree) (d : ℕ) :
    ∀ parameters, ofIndexedB spine d (indexedParameterB spine d parameters) = parameters := by
  induction spine with
  | leaf _ _ => intro parameters; exact Subsingleton.elim _ _
  | kept _ _ _ next ih => exact ih
  | thirtyThreeB _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih => intro parameters; exact Prod.ext rfl (ih parameters.2)
  | collisionSelect _ _ _ _ _ next ih => intro parameters; exact Prod.ext rfl (ih parameters.2)

private theorem indexedParameter_ofIndexedB (spine : CoSpineB tree) (d : ℕ) :
    ∀ values, indexedParameterB spine d (ofIndexedB spine d values) = values := by
  induction spine with
  | leaf _ _ => intro values; funext index; exact Fin.elim0 index
  | kept _ _ _ next ih => exact ih
  | thirtyThreeB _ _ _ next ih => exact ih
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

private theorem measurable_indexedParameterB (spine : CoSpineB tree) (d : ℕ) :
    ∀ index, Measurable (fun parameters => indexedParameterB spine d parameters index) := by
  induction spine with
  | leaf _ _ => intro index; exact Fin.elim0 index
  | kept _ _ _ next ih => exact ih
  | thirtyThreeB _ _ _ next ih => exact ih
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

private theorem measurable_ofIndexedB (spine : CoSpineB tree) (d : ℕ) :
    Measurable (ofIndexedB spine d) := by
  induction spine with
  | leaf _ _ => exact measurable_const
  | kept _ _ _ next ih => exact ih
  | thirtyThreeB _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih =>
      exact (measurable_pi_apply (0 : Fin (selectedCountB next + 1))).prodMk
        (ih.comp (measurable_pi_iff.mpr (fun index => measurable_pi_apply index.succ)))
  | collisionSelect _ _ _ _ _ next ih =>
      exact (measurable_pi_apply (0 : Fin (selectedCountB next + 1))).prodMk
        (ih.comp (measurable_pi_iff.mpr (fun index => measurable_pi_apply index.succ)))

private def indexedCoordinatesB (spine : CoSpineB tree) (d : ℕ) :
    ParametersB spine d ≃ᵐ (Fin (selectedCountB spine) → ℝ × (Velocity d × Velocity d)) where
  toFun := indexedParameterB spine d
  invFun := ofIndexedB spine d
  left_inv := ofIndexed_indexedParameterB spine d
  right_inv := indexedParameter_ofIndexedB spine d
  measurable_toFun := measurable_pi_iff.mpr (measurable_indexedParameterB spine d)
  measurable_invFun := measurable_ofIndexedB spine d

/-- **Measurable coordinates of the extended selected parameters indexed by
the selected original atoms**, through the head-first site equivalence. -/
def parameterCoordinatesB (spine : CoSpineB tree) (d : ℕ) :
    ParametersB spine d ≃ᵐ (↥(selectedAtomsB spine) → ℝ × (Velocity d × Velocity d)) :=
  (indexedCoordinatesB spine d).trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : ↥(selectedAtomsB spine) => ℝ × (Velocity d × Velocity d))
      (selectedAtomEquivB spine))

/-- The coordinates at the site of a head-first index are the nested value at
that index. -/
theorem parameterCoordinates_selectedAtomEquivB (spine : CoSpineB tree) (d : ℕ)
    (parameters : ParametersB spine d) (index : Fin (selectedCountB spine)) :
    parameterCoordinatesB spine d parameters (selectedAtomEquivB spine index) =
      indexedParameterB spine d parameters index := by
  change (MeasurableEquiv.piCongrLeft
    (fun _ : ↥(selectedAtomsB spine) => ℝ × (Velocity d × Velocity d))
    (selectedAtomEquivB spine)) (indexedParameterB spine d parameters)
      (selectedAtomEquivB spine index) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ => ℝ × (Velocity d × Velocity d)) (selectedAtomEquivB spine)
    (indexedParameterB spine d parameters) index

private theorem indexed_projectionB (spine : CoSpineB tree) (d : ℕ) :
    ∀ theta index,
      indexedParameterB spine d (parameterProjectionB spine d theta) index =
        ((angularCoordinatesB spine d theta index).1,
          ((angularCoordinatesB spine d theta index).2.2,
            if data.incidence.atomKind (selectedAtomAtB spine index) = .C then
              ((angularCoordinatesB spine d theta index).2.1 : Velocity d) else 0)) := by
  induction spine with
  | leaf _ _ => intro theta index; exact Fin.elim0 index
  | @kept data wf selection step free next ih =>
      intro theta index
      have kindRead := generalCutOutput_atomKind data wf selection true
        (selectedAtomAtB next index)
      change _ = ((angularCoordinatesB next d theta index).1,
        ((angularCoordinatesB next d theta index).2.2,
          if data.incidence.atomKind (generalCutOutputAtomEquiv data wf selection true
            (selectedAtomAtB next index)).val = .C then
            ((angularCoordinatesB next d theta index).2.1 : Velocity d) else 0))
      have result := ih theta index
      rw [kindRead] at result
      exact result
  | @thirtyThreeB data wf selection leaf free next ih =>
      intro theta index
      have kindRead := generalCutOutput_atomKind data wf selection true
        (selectedAtomAtB next index)
      change _ = ((angularCoordinatesB next d theta index).1,
        ((angularCoordinatesB next d theta index).2.2,
          if data.incidence.atomKind (generalCutOutputAtomEquiv data wf selection true
            (selectedAtomAtB next index)).val = .C then
            ((angularCoordinatesB next d theta index).2.1 : Velocity d) else 0))
      have result := ih theta index
      rw [kindRead] at result
      exact result
  | @normalSelect source target deletion shape free next ih =>
      intro theta index
      cases index using Fin.cases with
      | zero =>
          simp only [(angularCoordinates_normalSelectB deletion shape free next d theta).1]
          change (theta.1.1, (theta.1.2.2, 0)) =
            (theta.1.1, (theta.1.2.2,
              if source.incidence.atomKind deletion.site.atom = .C then
                (theta.1.2.1 : Velocity d) else 0))
          rw [deletion.site.isO]; rfl
      | succ index =>
          simp only [(angularCoordinates_normalSelectB deletion shape free next d theta).2 index]
          have kindRead := generalCutOutput_atomKind source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true (selectedAtomAtB next index)
          change _ = ((angularCoordinatesB next d theta.2 index).1,
            ((angularCoordinatesB next d theta.2 index).2.2,
              if source.incidence.atomKind (generalCutOutputAtomEquiv source
                deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true
                (selectedAtomAtB next index)).val = .C then
                ((angularCoordinatesB next d theta.2 index).2.1 : Velocity d) else 0))
          have result := ih theta.2 index
          rw [kindRead] at result
          exact result
  | @collisionSelect source path site kind shape free next ih =>
      intro theta index
      cases index using Fin.cases with
      | zero =>
          simp only
            [(angularCoordinates_collisionSelectB path site kind shape free next d theta).1]
          change (theta.1.1, (theta.1.2.2, (theta.1.2.1 : Velocity d))) =
            (theta.1.1, (theta.1.2.2,
              if source.incidence.atomKind site = .C then (theta.1.2.1 : Velocity d) else 0))
          rw [kind]; rfl
      | succ index =>
          simp only
            [(angularCoordinates_collisionSelectB path site kind shape free next d theta).2
              index]
          have kindRead := generalCutOutput_atomKind source path (Finset.univ.erase site) true
            (selectedAtomAtB next index)
          change _ = ((angularCoordinatesB next d theta.2 index).1,
            ((angularCoordinatesB next d theta.2 index).2.2,
              if source.incidence.atomKind (generalCutOutputAtomEquiv source path
                (Finset.univ.erase site) true (selectedAtomAtB next index)).val = .C then
                ((angularCoordinatesB next d theta.2 index).2.1 : Velocity d) else 0))
          have result := ih theta.2 index
          rw [kindRead] at result
          exact result

/-- **The projected extended parameters at a selected atom** are the clock
and partner of its SAME terminal-named angle, with that normal for C and zero
for O. -/
theorem parameterCoordinates_parameterProjectionB (spine : CoSpineB tree) (d : ℕ)
    (theta : AnglesB spine d) (atom : ↥(selectedAtomsB spine)) :
    let named := terminalCoordinatesB spine d theta (selectedAtomTerminalEquivB spine atom)
    parameterCoordinatesB spine d (parameterProjectionB spine d theta) atom =
      (named.1, (named.2.2,
        if data.incidence.atomKind atom.val = .C then (named.2.1 : Velocity d) else 0)) := by
  obtain ⟨index, rfl⟩ := (selectedAtomEquivB spine).surjective atom
  dsimp only
  have named := terminalCoordinates_applyB spine d theta index
  change terminalCoordinatesB spine d theta
    (selectedAtomTerminalEquivB spine (selectedAtomEquivB spine index)) = _ at named
  rw [parameterCoordinates_selectedAtomEquivB, named]
  exact indexed_projectionB spine d theta index

private theorem indexed_reader_timeB (spine : CoSpineB tree) (d : ℕ) :
    ∀ choices orientations full epsilon state index,
      (indexedParameterB spine d
        (parameterReaderB spine choices orientations full d epsilon state) index).1 =
        state.2 (selectedAtomAtB spine index) := by
  induction spine with
  | leaf _ _ => intro choices orientations full epsilon state index; exact Fin.elim0 index
  | @kept data wf selection step free next ih =>
      intro choices orientations full epsilon state index
      exact ih choices orientations (generalCutOutput_free_isFull _ wf selection full) epsilon
        (freeReader _ wf selection d state) index
  | @thirtyThreeB data wf selection leaf free next ih =>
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

/-- **Each selected extended parameter clock is the original clock** of its
selected atom, on every complete state. -/
theorem parameterCoordinates_parameterReader_timeB (spine : CoSpineB tree)
    (choices : ChoicesB spine) (orientations : OrientationsB spine)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (atom : ↥(selectedAtomsB spine)) :
    (parameterCoordinatesB spine d
      (parameterReaderB spine choices orientations full d epsilon state) atom).1 =
      state.2 atom.val := by
  obtain ⟨index, rfl⟩ := (selectedAtomEquivB spine).surjective atom
  rw [parameterCoordinates_selectedAtomEquivB]
  exact indexed_reader_timeB spine d choices orientations full epsilon state index

/-- **The selected clocks read back** on the extended co-spine
(`TimeReadbackStatement` with the extended readers): if the parameters of an
angle tuple equal the parameters read on a state, every selected
terminal-named time is the original clock of its selected atom. -/
theorem timeReadbackB (spine : CoSpineB tree) (choices : ChoicesB spine)
    (orientations : OrientationsB spine) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (theta : AnglesB spine d)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    parameterProjectionB spine d theta =
        parameterReaderB spine choices orientations full d epsilon state →
      ∀ atom : ↥(selectedAtomsB spine),
        (terminalCoordinatesB spine d theta (selectedAtomTerminalEquivB spine atom)).1 =
          state.2 atom.val := by
  intro same atom
  have projected := congrArg (fun value : ℝ × (Velocity d × Velocity d) => value.1)
    (parameterCoordinates_parameterProjectionB spine d theta atom)
  rw [same] at projected
  exact projected.symm.trans
    (parameterCoordinates_parameterReader_timeB spine choices orientations full d epsilon state
      atom)

-- copy of the private decoded_eq_of_same_owner in MixedFixedRootCompositionReorderSelected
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

/-- Every atom of a selected terminal of the extended co-spine decodes to its
selected original atom. -/
theorem selectedTerminalAtom_decodeB (spine : CoSpineB tree)
    (terminal : ↥(selectedTerminalComponentsB spine))
    (atom : (terminalData tree terminal.val).incidence.Atom) :
    terminalAtomSigmaEquiv tree ⟨terminal.val, atom⟩ =
      ((selectedAtomTerminalEquivB spine).symm terminal).val := by
  have owner : terminalOfOriginalAtom tree
      ((selectedAtomTerminalEquivB spine).symm terminal).val = terminal.val :=
    congrArg Subtype.val ((selectedAtomTerminalEquivB spine).apply_symm_apply terminal)
  exact decoded_eq_of_same_owner terminal.val
    (selectedTerminalComponents_pieceIsThreeB spine terminal.val terminal.property)
    _ _ (terminalOfOriginalAtom_sigma tree terminal.val atom) owner

/-- The literal C/O kind of a selected terminal atom of the extended co-spine
is that of its selected original atom. -/
theorem selectedTerminalAtom_kindB (spine : CoSpineB tree)
    (terminal : ↥(selectedTerminalComponentsB spine))
    (atom : (terminalData tree terminal.val).incidence.Atom) :
    (terminalData tree terminal.val).incidence.atomKind atom =
      data.incidence.atomKind ((selectedAtomTerminalEquivB spine).symm terminal).val := by
  rw [← terminalAtomSigmaEquiv_kind tree terminal.val atom,
    selectedTerminalAtom_decodeB spine terminal atom]

end Selected

/-! ## The selected terminals read back

Mirrors `MixedFixedRootCompositionReorderTerminal`. -/

section Terminal

open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalLocalLaws ActualTerminalAtomPartition ActualComponentCarrierPartition
open ActualTerminalCutClass ActualThreeOriginalAtomReadback
open ActualMixedParameterReader
open ActualNativeFreeSpine ActualNativeKeptFreeReadback ActualRawTerminalFreeDescent
open ActualGeneralFreeFullness
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.Definition73AtomBranchPresentation

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

-- copy of the private FactoryReadback in MixedFixedRootCompositionReorderTerminal
private def FactoryReadback (tree : CutTree data wf) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (original : data.incidence.Atom) (value : ℝ × (Velocity d × Velocity d)) : Prop :=
  ∀ (atom : (terminalData tree (terminalOfOriginalAtom tree original)).incidence.Atom)
    (p : (terminalData tree (terminalOfOriginalAtom tree original)).incidence.Definition73AtomBranchPresentation atom)
    (side : Side)
    (H : Definition73FixedEdge (terminalData tree (terminalOfOriginalAtom tree original)).incidence)
    (F : Definition73StarEdge (terminalData tree (terminalOfOriginalAtom tree original)).incidence),
    H.val = (if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0) →
    F.val = (if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1) →
    let localState := terminalState tree d
      (definition73RestrictFixedPhase d data.incidence state.1)
      (definition73RestrictStarPhase d data.incidence state.1, state.2)
      (terminalOfOriginalAtom tree original)
    (localState.1 F.val).2 = value.2.1 ∧
      (data.incidence.atomKind original = .C →
        (p.outgoingPhasePair localState.1).1.2 =
          HardSphere.postVelocity (p.incomingPhasePair localState.1).1.2
            (p.incomingPhasePair localState.1).2.2 value.2.2 ∧
        (p.outgoingPhasePair localState.1).2.2 =
          HardSphere.postPartnerVelocity (p.incomingPhasePair localState.1).1.2
            (p.incomingPhasePair localState.1).2.2 value.2.2)

-- copy of the private factoryReadback_free in MixedFixedRootCompositionReorderTerminal
private theorem factoryReadback_free
    (data : MoleculeData) (wf : data.WellFormed) (cut : Finset data.incidence.Atom)
    (free : CutTree (generalCutOutputData data wf cut true)
      (generalCutOutputData_wellFormed data wf cut true))
    (fixed : CutTree (generalCutOutputData data wf cut false)
      (generalCutOutputData_wellFormed data wf cut false))
    (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (original : (generalCutOutputData data wf cut true).incidence.Atom)
    (value : ℝ × (Velocity d × Velocity d))
    (read : FactoryReadback free d (freeReader data wf cut d state) original value) :
    FactoryReadback (.cut cut free fixed) d state
      (generalCutOutputAtomEquiv data wf cut true original).val value := by
  unfold FactoryReadback at read ⊢
  rw [terminalOfOriginalAtom_inl]
  intro atom p side H F slotH slotF
  dsimp only
  rw [terminalState_inl_raw]
  have child := read atom p side H F slotH slotF
  refine ⟨child.1, fun kind => child.2 ?_⟩
  exact (generalCutOutput_atomKind data wf cut true original).trans kind

-- copy of the private headComponent in MixedFixedRootCompositionReorderTerminal
private def headComponent (source : MoleculeData) (path : source.WellFormed)
    (site : source.incidence.Atom) :
    (generalCutOutputData source path (Finset.univ.erase site) false).incidence.MoleculeComponent :=
  let B := generalCutOutputData source path (Finset.univ.erase site) false
  let bwf := generalCutOutputData_wellFormed source path (Finset.univ.erase site) false
  let atom := (generalCutOutputAtomEquiv source path (Finset.univ.erase site) false).symm
    ⟨site, by simp⟩
  ((atomSigmaEquiv B bwf).symm atom).1

-- copy of the private head_owner in MixedFixedRootCompositionReorderTerminal
private theorem head_owner (source : MoleculeData) (path : source.WellFormed)
    (site : source.incidence.Atom)
    (free : CutTree (generalCutOutputData source path (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed source path (Finset.univ.erase site) true)) :
    terminalOfOriginalAtom
      (.cut (Finset.univ.erase site) free
        (.leaf (generalCutOutputData source path (Finset.univ.erase site) false)
          (generalCutOutputData_wellFormed source path (Finset.univ.erase site) false))) site =
      Sum.inr (headComponent source path site) := by
  let S := Finset.univ.erase site
  let B := generalCutOutputData source path S false
  let bwf := generalCutOutputData_wellFormed source path S false
  let fixed : CutTree B bwf := .leaf B bwf
  let atom := (generalCutOutputAtomEquiv source path S false).symm ⟨site, by simp [S]⟩
  have decoded : (generalCutOutputAtomEquiv source path S false atom).val = site :=
    congrArg Subtype.val ((generalCutOutputAtomEquiv source path S false).apply_symm_apply _)
  have same := congrArg (terminalOfOriginalAtom (.cut S free fixed)) decoded.symm
  exact same.trans (terminalOfOriginalAtom_inr S free fixed atom)

/-- The selected O head of the extended co-spine: the existing partner-head
theorem on a dummy free leaf, then the independence of the fixed terminal
state from the free tree. -/
private theorem selectedO_headB
    {source target : MoleculeData} (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)
      (generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true))
    (next : CoSpineB free)
    (choices : ChoicesB (.normalSelect deletion shape free next))
    (orientations : OrientationsB (.normalSelect deletion shape free next))
    (witness : IncomingWitnessB (.normalSelect deletion shape free next) choices orientations)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon) :
    FactoryReadback
      (.cut (Finset.univ.erase deletion.site.atom) free
        (.leaf (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false)
          (generalCutOutputData_wellFormed source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false))) d state deletion.site.atom
      (oHeadParameterReader source deletion.sourceWellFormed deletion.site.atom
        orientations.1 d state) := by
  let S := Finset.univ.erase deletion.site.atom
  let A := generalCutOutputData source deletion.sourceWellFormed S true
  let awf := generalCutOutputData_wellFormed source deletion.sourceWellFormed S true
  let B := generalCutOutputData source deletion.sourceWellFormed S false
  let bwf := generalCutOutputData_wellFormed source deletion.sourceWellFormed S false
  let dummy : CutTree A awf := .leaf A awf
  let rest : FreeSpine dummy := .leaf A awf
  let mask : ActualSelectedFreeSpineAngular.Mask rest := .leaf A awf
  let old := ActualSelectedFreeSpineAngular.Mask.normalSelect deletion shape dummy rest mask
  let oldChoices : ActualSelectedFreeSpineAngular.Choices old := (choices.1, PUnit.unit)
  let oldOrientations : ActualSelectedFreeSpineAngular.Orientations old :=
    (orientations.1, PUnit.unit)
  have oldWitness : ActualSelectedFreeSpineAngular.IncomingWitness old oldChoices oldOrientations :=
    ⟨witness.1, trivial⟩
  unfold FactoryReadback
  rw [head_owner]
  intro atom p side H F slotH slotF
  dsimp only
  have partner := ActualSelectedTerminalPartnerHead.fixedTerminal_F_velocity_of_regular
    deletion shape dummy rest mask oldChoices oldOrientations oldWitness
    (headComponent source deletion.sourceWellFormed deletion.site.atom)
    atom p side H F slotH slotF epsilon state presentations regular
  change ((terminalState (.cut S dummy (.leaf B bwf)) d
    (definition73RestrictFixedPhase d source.incidence state.1)
    (definition73RestrictStarPhase d source.incidence state.1, state.2)
    (Sum.inr (headComponent source deletion.sourceWellFormed deletion.site.atom))).1 F.val).2 =
      (oHeadParameterReader source deletion.sourceWellFormed deletion.site.atom
        orientations.1 d state).2.1 at partner
  refine ⟨?_, ?_⟩
  · have sameState := (terminalState_inr source deletion.sourceWellFormed S free
        (.leaf B bwf) d (definition73RestrictFixedPhase d source.incidence state.1)
        (definition73RestrictStarPhase d source.incidence state.1, state.2)
        (headComponent source deletion.sourceWellFormed deletion.site.atom)).trans
        (terminalState_inr source deletion.sourceWellFormed S dummy
          (.leaf B bwf) d (definition73RestrictFixedPhase d source.incidence state.1)
          (definition73RestrictStarPhase d source.incidence state.1, state.2)
          (headComponent source deletion.sourceWellFormed deletion.site.atom)).symm
    exact (congrArg (fun raw : Definition73AllEdgeRealAssociatedVariables d
      (terminalData (.leaf B bwf)
        (headComponent source deletion.sourceWellFormed deletion.site.atom)).incidence =>
      (raw.1 F.val).2) sameState).trans partner
  · intro kind
    rw [deletion.site.isO] at kind
    cases kind

-- copy of the private selectedC_head in MixedFixedRootCompositionReorderTerminal
private theorem selectedC_head
    (source : MoleculeData) (path : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source path (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry source site)
    (free : CutTree (generalCutOutputData source path (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed source path (Finset.univ.erase site) true))
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon) :
    FactoryReadback
      (.cut (Finset.univ.erase site) free
        (.leaf (generalCutOutputData source path (Finset.univ.erase site) false)
          (generalCutOutputData_wellFormed source path (Finset.univ.erase site) false)))
      d state site (cHeadParameterReader source path site full kind shape geometry d epsilon state) := by
  unfold FactoryReadback
  rw [head_owner]
  intro atom p side H F slotH slotF
  have read := ActualSelectedCTerminalReadback.fixedTerminal_F_and_reflection_of_regular
    source path site full kind shape geometry free (headComponent source path site)
    atom p side H F slotH slotF d epsilon state presentations regular
  exact ⟨read.1, fun _ => read.2⟩

/-- Every head-first selected coordinate of the extended co-spine reads back at
its own terminal; a `{33B}` node descends as a kept node. -/
private theorem selected_readbackB (spine : CoSpineB tree) (d : ℕ) :
    ∀ (choices : ChoicesB spine) (orientations : OrientationsB spine)
      (full : data.IsFull), IncomingWitnessB spine choices orientations →
      ∀ (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily),
        (∀ original, state ∈
          (presentations original).definition73RegularContactStateSet epsilon) →
        ∀ index : Fin (selectedCountB spine),
          FactoryReadback tree d state (selectedAtomAtB spine index)
            (indexedParameterB spine d
              (parameterReaderB spine choices orientations full d epsilon state) index) := by
  induction spine with
  | leaf _ _ =>
      intro choices orientations full witness epsilon state presentations regular index
      exact Fin.elim0 index
  | @kept data wf selection step free next ih =>
      intro choices orientations full witness epsilon state presentations regular index
      exact factoryReadback_free data wf selection free _ d state _ _
        (ih choices orientations (generalCutOutput_free_isFull data wf selection full) witness
          epsilon (freeReader data wf selection d state)
          (canonicalFamily (generalCutOutputData_wellFormed data wf selection true))
          (freeReader_regularContact data wf selection d epsilon state presentations _ regular)
          index)
  | @thirtyThreeB data wf selection leaf free next ih =>
      intro choices orientations full witness epsilon state presentations regular index
      exact factoryReadback_free data wf selection free _ d state _ _
        (ih choices orientations (generalCutOutput_free_isFull data wf selection full) witness
          epsilon (freeReader data wf selection d state)
          (canonicalFamily (generalCutOutputData_wellFormed data wf selection true))
          (freeReader_regularContact data wf selection d epsilon state presentations _ regular)
          index)
  | normalSelect deletion shape free next ih =>
      intro choices orientations full witness epsilon state presentations regular index
      cases index using Fin.cases with
      | zero =>
          exact selectedO_headB deletion shape free next choices orientations witness
            d epsilon state presentations regular
      | succ index =>
          exact factoryReadback_free _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) free _ d state _ _
            (ih choices.2 orientations.2
              (generalCutOutput_free_isFull _ deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) full) witness.2 epsilon
              (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d
                state)
              (canonicalFamily (generalCutOutputData_wellFormed _ deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) true))
              (freeReader_regularContact _ deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) d epsilon state presentations _ regular)
              index)
  | collisionSelect path site kind shape free next ih =>
      intro choices orientations full witness epsilon state presentations regular index
      cases index using Fin.cases with
      | zero =>
          exact selectedC_head _ path site full kind shape choices.1 free
            d epsilon state presentations regular
      | succ index =>
          exact factoryReadback_free _ path (Finset.univ.erase site) free _ d state _ _
            (ih choices.2 orientations (generalCutOutput_free_isFull _ path
              (Finset.univ.erase site) full) witness epsilon
              (freeReader _ path (Finset.univ.erase site) d state)
              (canonicalFamily (generalCutOutputData_wellFormed _ path (Finset.univ.erase site)
                true))
              (freeReader_regularContact _ path (Finset.univ.erase site) d epsilon state
                presentations _ regular) index)

/-- On the extended graph, the head-first parameter read on the state is the
terminal-named time, partner and (for C) normal of the angle tuple. -/
private theorem indexed_reader_of_graphB (spine : CoSpineB tree) (choices : ChoicesB spine)
    (orientations : OrientationsB spine) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (omega : ↥(selectedTerminalComponentsB spine) → HardSphere.CollisionNormal d)
    (time : ↥(selectedTerminalComponentsB spine) → ℝ)
    (velocity : ↥(selectedTerminalComponentsB spine) → Velocity d)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (same : parameterProjectionB spine d ((terminalCoordinatesB spine d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal)))) =
      parameterReaderB spine choices orientations full d epsilon state)
    (index : Fin (selectedCountB spine)) :
    indexedParameterB spine d (parameterReaderB spine choices orientations full d epsilon state)
        index =
      (time (selectedTerminalEquivB spine index), (velocity (selectedTerminalEquivB spine index),
        if data.incidence.atomKind (selectedAtomAtB spine index) = .C then
          (omega (selectedTerminalEquivB spine index) : Velocity d) else 0)) := by
  rw [← same, ← parameterCoordinates_selectedAtomEquivB,
    parameterCoordinates_parameterProjectionB spine d _ (selectedAtomEquivB spine index)]
  simp only [MeasurableEquiv.apply_symm_apply]
  rfl

/-- **Selected terminals read back on the extended co-spine**
(`TerminalReadbackStatement` with the extended readers): on the extended
readback graph, at every selected terminal, for every presentation of its atom
and the genuine slot equations of its fixed edge and same-side free edge, the
free-edge velocity is the selected velocity, a C atom scatters with the
selected normal, and an O atom copies its incoming pair. -/
theorem terminalReadbackB (spine : CoSpineB tree) (choices : ChoicesB spine)
    (orientations : OrientationsB spine) :
    IncomingWitnessB spine choices orientations →
    ∀ (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
      (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (omega : ↥(selectedTerminalComponentsB spine) → HardSphere.CollisionNormal d)
      (time : ↥(selectedTerminalComponentsB spine) → ℝ)
      (velocity : ↥(selectedTerminalComponentsB spine) → Velocity d)
      (state : Definition73AllEdgeRealAssociatedVariables d data.incidence),
      (parameterProjectionB spine d ((terminalCoordinatesB spine d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))), state) ∈
        readbackGraphB spine choices orientations full d epsilon presentations →
      ∀ (terminal : ↥(selectedTerminalComponentsB spine))
        (atom : (terminalData tree terminal.val).incidence.Atom)
        (p : (terminalData tree terminal.val).incidence.Definition73AtomBranchPresentation atom)
        (side : Side) (H : Definition73FixedEdge (terminalData tree terminal.val).incidence)
        (F : Definition73StarEdge (terminalData tree terminal.val).incidence),
        H.val = (if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0) →
        F.val = (if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1) →
        let localState := ActualCutTreeRegularContact.terminalState tree d
          (definition73RestrictFixedPhase d data.incidence state.1)
          (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal.val
        (localState.1 F.val).2 = velocity terminal ∧
          ((terminalData tree terminal.val).incidence.atomKind atom = .C →
            (p.outgoingPhasePair localState.1).1.2 =
                HardSphere.postVelocity (p.incomingPhasePair localState.1).1.2
                  (p.incomingPhasePair localState.1).2.2 (omega terminal : Velocity d) ∧
              (p.outgoingPhasePair localState.1).2.2 =
                HardSphere.postPartnerVelocity (p.incomingPhasePair localState.1).1.2
                  (p.incomingPhasePair localState.1).2.2 (omega terminal : Velocity d)) ∧
          ((terminalData tree terminal.val).incidence.atomKind atom = .O →
            p.outgoingPhasePair localState.1 = p.incomingPhasePair localState.1) := by
  intro witness full d epsilon presentations omega time velocity state graph terminal atom p side
    H F slotH slotF
  obtain ⟨regular, same⟩ := graph
  obtain ⟨index, rfl⟩ := (selectedTerminalEquivB spine).surjective terminal
  have factory := selected_readbackB spine d choices orientations full witness epsilon state
    presentations regular index atom p side H F slotH slotF
  rw [indexed_reader_of_graphB spine choices orientations full d epsilon omega time velocity
    state same index] at factory
  dsimp only at factory ⊢
  have coordinate : (selectedAtomTerminalEquivB spine).symm (selectedTerminalEquivB spine index) =
      selectedAtomEquivB spine index :=
    (selectedAtomTerminalEquivB spine).symm_apply_apply _
  have kindRead := selectedTerminalAtom_kindB spine (selectedTerminalEquivB spine index) atom
  rw [coordinate, selectedAtomEquiv_applyB] at kindRead
  refine ⟨factory.1, ?_, ?_⟩
  · intro kind
    have originalKind : data.incidence.atomKind (selectedAtomAtB spine index) = .C :=
      kindRead.symm.trans kind
    have collision := factory.2 originalKind
    rw [ite_eq_left originalKind] at collision
    exact collision
  · intro kind
    have contact := terminal_regularContact_of_allEdge tree d presentations epsilon state regular
      (selectedTerminalEquivB spine index).val atom
    have sameContact : terminalState tree d
        (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1, state.2)
        (selectedTerminalEquivB spine index).val ∈
        p.definition73RegularContactStateSet epsilon := by
      rw [definition73RegularContactStateSet_eq_of_presentation
        (terminalWellFormed tree (selectedTerminalEquivB spine index).val).linePathWellFormed
        p (terminalPresentations tree presentations (selectedTerminalEquivB spine index).val atom)
        epsilon]
      exact contact
    simpa only [kind, definition73SerialOutput] using sameContact.2.2

-- copy of the private glue_restrict in MixedFixedRootCompositionReorderTerminal
private theorem glue_restrict (d : ℕ) (M : RawIncidence)
    (phase : Definition73AllEdgePhaseConfiguration d M) :
    definition73GlueFixedPhase d M (definition73RestrictFixedPhase d M phase)
      (definition73RestrictStarPhase d M phase) = phase := by
  funext edge
  by_cases star : edge ∈ M.starEdges
  · exact definition73GlueFixedPhase_apply_star d M _ _ ⟨edge, star⟩
  · exact definition73GlueFixedPhase_apply_fixed d M _ _
      ⟨edge, (M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩

/-- **The C-scattering / O-copy inputs of the actual velocity image on the
extended co-spine** (`ActualOverlapVelocityImage.exists_overlap_selected_velocity_image`),
on the extended readback graph, for any slot geometry of the selected
terminals: the original O copies of every original O atom at the glued
restricted state, the literal slot velocities of a selected C terminal
scattered by its selected normal, the copied slot velocities of a selected O
terminal, and the selected velocity at every `F` slot. -/
theorem overlapVelocityImage_inputsB (spine : CoSpineB tree) (choices : ChoicesB spine)
    (orientations : OrientationsB spine) (witness : IncomingWitnessB spine choices orientations)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (omega : ↥(selectedTerminalComponentsB spine) → HardSphere.CollisionNormal d)
    (time : ↥(selectedTerminalComponentsB spine) → ℝ)
    (velocity : ↥(selectedTerminalComponentsB spine) → Velocity d)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (graph : (parameterProjectionB spine d ((terminalCoordinatesB spine d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal)))), state) ∈
      readbackGraphB spine choices orientations full d epsilon presentations)
    (atom : (t : ↥(selectedTerminalComponentsB spine)) → (terminalData tree t.1).incidence.Atom)
    (p : (t : ↥(selectedTerminalComponentsB spine)) →
      (terminalData tree t.1).incidence.Definition73AtomBranchPresentation (atom t))
    (side : ↥(selectedTerminalComponentsB spine) → Side)
    (H : (t : ↥(selectedTerminalComponentsB spine)) →
      Definition73FixedEdge (terminalData tree t.1).incidence)
    (F : (t : ↥(selectedTerminalComponentsB spine)) →
      Definition73StarEdge (terminalData tree t.1).incidence)
    (slots : ∀ t : ↥(selectedTerminalComponentsB spine),
      (H t).1 = (if side t = .bottom then (p t).bottomEdgeAtSlot 0 else (p t).topEdgeAtSlot 0) ∧
      (F t).1 = (if side t = .bottom then (p t).bottomEdgeAtSlot 1 else (p t).topEdgeAtSlot 1)) :
    let originalFixed := definition73RestrictFixedPhase d data.incidence state.1
    let input : Definition73RealAssociatedVariables d data.incidence :=
      (definition73RestrictStarPhase d data.incidence state.1, state.2)
    let read := fun (t : ↥(selectedTerminalComponentsB spine))
        (edge : (terminalData tree t.val).incidence.Edge) =>
      ((terminalState tree d originalFixed input t.val).1 edge).2
    (∀ original : data.incidence.Atom, data.incidence.atomKind original = .O →
      (presentations original).outgoingPhasePair
          (definition73GlueFixedPhase d data.incidence originalFixed input.1) =
        (presentations original).incomingPhasePair
          (definition73GlueFixedPhase d data.incidence originalFixed input.1)) ∧
    (∀ t : ↥(selectedTerminalComponentsB spine),
      (terminalData tree t.val).incidence.atomKind (atom t) = .C →
        read t ((p t).topEdgeAtSlot 0) =
          HardSphere.postVelocity (read t ((p t).bottomEdgeAtSlot 0))
            (read t ((p t).bottomEdgeAtSlot 1)) (omega t : Velocity d) ∧
        read t ((p t).topEdgeAtSlot 1) =
          HardSphere.postPartnerVelocity (read t ((p t).bottomEdgeAtSlot 0))
            (read t ((p t).bottomEdgeAtSlot 1)) (omega t : Velocity d)) ∧
    (∀ t : ↥(selectedTerminalComponentsB spine),
      (terminalData tree t.val).incidence.atomKind (atom t) = .O →
        read t ((p t).topEdgeAtSlot 0) = read t ((p t).bottomEdgeAtSlot 0) ∧
        read t ((p t).topEdgeAtSlot 1) = read t ((p t).bottomEdgeAtSlot 1)) ∧
    (∀ t : ↥(selectedTerminalComponentsB spine), read t (F t).val = velocity t) := by
  intro originalFixed input read
  have terminal (t : ↥(selectedTerminalComponentsB spine)) :=
    terminalReadbackB spine choices orientations witness full d epsilon presentations omega time
      velocity state graph t (atom t) (p t) (side t) (H t) (F t) (slots t).1 (slots t).2
  refine ⟨?_, ?_, ?_, fun t => (terminal t).1⟩
  · intro original kind
    have glued : definition73GlueFixedPhase d data.incidence originalFixed input.1 = state.1 :=
      glue_restrict d data.incidence state.1
    rw [glued]
    simpa only [kind, definition73SerialOutput] using (graph.1 original).2.2
  · intro t kind
    exact (terminal t).2.1 kind
  · intro t kind
    have copied := (terminal t).2.2 kind
    exact ⟨congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) copied,
      congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) copied⟩

end Terminal

/-! ## The remaining operator

Mirrors `MixedFixedRootCompositionReorderTrace`. -/

section Trace

open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularChart

-- copy of the private sFinite_actualSource in MixedFixedRootCompositionReorderTrace
private instance sFinite_actualSource (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) : SFinite (actualSource data wf d epsilon) :=
  (canonicalSchedule wf).sFinite_definition73ScheduledRegularJointMeasure
    (canonicalFamily wf) epsilon

-- copy of the private measurable_step_observation_parameter in
-- MixedFixedRootCompositionReorderTrace
private theorem measurable_step_observation_parameter
    {X Y Theta : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Theta]
    (c : ℝ≥0∞) (K : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsSFiniteKernel K]
    {H : Theta × (ℝ≥0∞ × Y) → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun input : Theta × (ℝ≥0∞ × X) =>
      c * ∫⁻ output, H (input.1, (input.2.1, output)) ∂K input.2.2) := by
  let lifted : ProbabilityTheory.Kernel (Theta × (ℝ≥0∞ × X)) Y :=
    K.comap (fun input => input.2.2) measurable_snd.snd
  letI : ProbabilityTheory.IsSFiniteKernel lifted := by dsimp only [lifted]; infer_instance
  have hBody : Measurable (fun point : (Theta × (ℝ≥0∞ × X)) × Y =>
      H (point.1.1, (point.1.2.1, point.2))) :=
    hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
  have integral : Measurable (fun input : Theta × (ℝ≥0∞ × X) =>
      ∫⁻ output, H (input.1, (input.2.1, output)) ∂K input.2.2) := by
    simpa only [lifted, ProbabilityTheory.Kernel.comap_apply] using
      (hBody.lintegral_kernel_prod_right' (κ := lifted))
  exact measurable_const.mul integral

-- copy of the private measurable_selected_observation_parameter in
-- MixedFixedRootCompositionReorderTrace
private theorem measurable_selected_observation_parameter
    {X Y A Theta : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace Theta]
    {f : X × A → ℝ≥0∞} {r : X × A → Y}
    (hf : Measurable f) (hr : Measurable r)
    {H : Theta × (ℝ≥0∞ × Y) → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun point : (Theta × A) × (ℝ≥0∞ × X) =>
      H (point.1.1, (f (point.2.2, point.1.2) * point.2.1,
          r (point.2.2, point.1.2)))) := by
  have inputMeas : Measurable (fun point : (Theta × A) × (ℝ≥0∞ × X) =>
      (point.2.2, point.1.2)) := measurable_snd.snd.prodMk measurable_fst.snd
  have hFlux := hf.comp inputMeas
  have hRead := hr.comp inputMeas
  exact hH.comp (measurable_fst.fst.prodMk
    ((hFlux.mul measurable_snd.fst).prodMk hRead))

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- Joint measurability of the extended remaining operator in an external
parameter and the selected angles, through the SAME dependent kept and `{33B}`
step kernels. -/
theorem measurable_unweighted_parameterB (spine : CoSpineB tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : ChoicesB spine)
      {Theta : Type*} [MeasurableSpace Theta]
      {H : Theta × (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence) →
        ℝ≥0∞},
      Measurable H →
      Measurable (fun input : Theta × AnglesB spine d =>
        unweightedB spine choices full d epsilon input.2 (fun obs => H (input.1, obs))) := by
  induction spine with
  | @leaf data wf =>
      intro full choices Theta _ H hH
      have body : Measurable (fun point : Theta ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence =>
          H (point.1, (1, point.2))) :=
        hH.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      exact measurable_const.mul
        ((body.lintegral_prod_right' (ν := actualSource data wf d epsilon)).comp measurable_fst)
  | @kept data wf selection step free next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ wf selection full) choices
        (measurable_step_observation_parameter _ (step.kernel full d epsilon) hH)
  | @thirtyThreeB data wf selection leaf free next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ wf selection full) choices
        (measurable_step_observation_parameter _ (leaf.stepKernel full d epsilon) hH)
  | normalSelect deletion shape free next ih =>
      intro full choices Theta _ H hH
      have hBody := measurable_selected_observation_parameter
        (measurable_flux deletion choices.1) (measurable_restore deletion choices.1 epsilon) hH
      have tailMeas := ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 hBody
      exact tailMeas.comp
        (f := fun input : Theta × (AngularVariables d × AnglesB next d) =>
          ((input.1, input.2.1), input.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  | collisionSelect path site kind shape free next ih =>
      intro full choices Theta _ H hH
      have hBody := measurable_selected_observation_parameter
        (ActualNormalCStepAngular.measurable_flux _ path site full kind shape choices.1)
        (ActualNormalCStepAngular.measurable_restore _ path site full kind shape choices.1 epsilon)
        hH
      have tailMeas := ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        choices.2 hBody
      exact tailMeas.comp
        (f := fun input : Theta × (AngularVariables d × AnglesB next d) =>
          ((input.1, input.2.1), input.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

/-- Measurability of the extended remaining operator in the selected angles of
a test that may itself depend on the angles. -/
theorem measurable_unweightedB (spine : CoSpineB tree) (choices : ChoicesB spine)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    {H : AnglesB spine d × (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence) →
      ℝ≥0∞}
    (hH : Measurable H) :
    Measurable (fun theta : AnglesB spine d =>
      unweightedB spine choices full d epsilon theta (fun obs => H (theta, obs))) :=
  (measurable_unweighted_parameterB spine d epsilon full choices hH).comp
    (measurable_id.prodMk measurable_id)

/-- Monotonicity of the extended remaining operator in its test. -/
theorem unweighted_monoB (spine : CoSpineB tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : ChoicesB spine) (theta : AnglesB spine d)
      (W V : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      (∀ obs, W obs ≤ V obs) →
      unweightedB spine choices full d epsilon theta W ≤
        unweightedB spine choices full d epsilon theta V := by
  induction spine with
  | leaf _ _ =>
      intro full choices theta W V hle
      dsimp only [unweightedB]
      gcongr with state
      exact hle (1, state)
  | @kept data wf selection step free next ih =>
      intro full choices theta W V hle
      dsimp only [unweightedB]
      refine ih (generalCutOutput_free_isFull _ wf selection full) choices theta _ _ fun obs => ?_
      gcongr with output
      exact hle (obs.1, output)
  | @thirtyThreeB data wf selection leaf free next ih =>
      intro full choices theta W V hle
      dsimp only [unweightedB]
      refine ih (generalCutOutput_free_isFull _ wf selection full) choices theta _ _ fun obs => ?_
      gcongr with output
      exact hle (obs.1, output)
  | normalSelect deletion shape free next ih =>
      intro full choices theta W V hle
      dsimp only [unweightedB]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2 _ _ fun obs => hle _
  | collisionSelect path site kind shape free next ih =>
      intro full choices theta W V hle
      dsimp only [unweightedB]
      exact ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) choices.2
        theta.2 _ _ fun obs => hle _

/-- A finite constant factor of the test leaves the extended remaining
operator. -/
theorem unweighted_const_mulB (spine : CoSpineB tree) (d : ℕ) (epsilon : ℝ)
    (c : ℝ≥0∞) (finite : c ≠ ⊤) :
    ∀ (full : data.IsFull) (choices : ChoicesB spine) (theta : AnglesB spine d)
      (W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      unweightedB spine choices full d epsilon theta (fun obs => c * W obs) =
        c * unweightedB spine choices full d epsilon theta W := by
  induction spine with
  | leaf _ _ =>
      intro full choices theta W
      dsimp only [unweightedB]
      rw [lintegral_const_mul' c _ finite, mul_left_comm]
  | @kept data wf selection step free next ih =>
      intro full choices theta W
      dsimp only [unweightedB]
      have inside : (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            (generalCutOutputData data wf selection true).incidence =>
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ output, c * W (obs.1, output) ∂step.kernel full d epsilon obs.2) =
          (fun obs => c * (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ output, W (obs.1, output) ∂step.kernel full d epsilon obs.2)) := by
        funext obs
        rw [lintegral_const_mul' c _ finite, mul_left_comm]
      rw [inside]
      exact ih (generalCutOutput_free_isFull _ wf selection full) choices theta _
  | @thirtyThreeB data wf selection leaf free next ih =>
      intro full choices theta W
      dsimp only [unweightedB]
      have inside : (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            (generalCutOutputData data wf selection true).incidence =>
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ output, c * W (obs.1, output) ∂leaf.stepKernel full d epsilon obs.2) =
          (fun obs => c * (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ output, W (obs.1, output) ∂leaf.stepKernel full d epsilon obs.2)) := by
        funext obs
        rw [lintegral_const_mul' c _ finite, mul_left_comm]
      rw [inside]
      exact ih (generalCutOutput_free_isFull _ wf selection full) choices theta _
  | normalSelect deletion shape free next ih =>
      intro full choices theta W
      dsimp only [unweightedB]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2 _
  | collisionSelect path site kind shape free next ih =>
      intro full choices theta W
      dsimp only [unweightedB]
      exact ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) choices.2
        theta.2 _

end Trace

/-! ## The refined blocks of one component

Mirrors `MixedFixedRootCompositionReorderWordSelect`. -/

section Select

open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree

theorem mem_refinePlanFromB {M : RawIncidence} (select : ℕ → Bool) :
    ∀ (j : ℕ) (mol : M.CutMolecule) (B : BlockB M),
      B ∈ refinePlanFromB select j mol ↔
        ∃ (k : ℕ) (X : M.CutComponent), mol[k]? = some X ∧
          B ∈ refineComponentB (select (j + k)) (j + k) X
  | _, [], B => by simp [refinePlanFromB]
  | j, X :: rest, B => by
      simp only [refinePlanFromB, List.mem_append]
      rw [mem_refinePlanFromB select (j + 1) rest B]
      constructor
      · rintro (h | ⟨k, Y, hY, hB⟩)
        · exact ⟨0, X, rfl, by simpa using h⟩
        · refine ⟨k + 1, Y, by simpa using hY, ?_⟩
          have : j + (k + 1) = j + 1 + k := by omega
          rw [this]
          exact hB
      · rintro ⟨k, Y, hY, hB⟩
        cases k with
        | zero =>
            left
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hY
            subst hY
            simpa using hB
        | succ k =>
            right
            refine ⟨k, Y, by simpa using hY, ?_⟩
            have : j + 1 + k = j + (k + 1) := by omega
            rw [this]
            exact hB

end Select

/-! ## Every terminal of the extended refined co-spine is elementary or empty

Mirrors `MixedFixedRootCompositionReorderWordShapes`. -/

section Shapes

open HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular ComponentRestrictionConstruction
open RawIncidence RawIncidence.CutComponent

/-! ### Leaf shapes and terminal shapes -/

/-- The whole shape of a literal leaf of the extended refined tree: a whole
shape of `LeafShape` (atom-free, `{2}`, `{3}`, `{4}`, `{33A}` or `{44}`), or
the whole `{33B}` of the actual leaf of a `thirtyThreeB` node. -/
def LeafShapeB (data : MoleculeData) : Prop :=
  LeafShape data ∨ data.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ

/-- Every literal leaf of a tree has a whole shape of `LeafShapeB`. -/
def AllLeafShapesB {data : MoleculeData} {wf : data.WellFormed} : CutTree data wf → Prop
  | .leaf data _ => LeafShapeB data
  | .cut _ free fixed => AllLeafShapesB free ∧ AllLeafShapesB fixed

/-- **A complete component of a whole `{33}` leaf** (in particular of the
`{33B}` leaf of a `thirtyThreeB` node) is atom-free or `{33}`: the original
bond places both atoms in the same component. The argument of
`component_fortyFour`, with degree three. -/
theorem component_thirtyThreeB {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (regular : source.incidence.IsRegular)
    (shape : source.incidence.PieceIsThirtyThree Finset.univ Finset.univ) :
    (Finset.univ : Finset target.incidence.Atom) = ∅ ∨
      target.incidence.PieceIsThirtyThree Finset.univ Finset.univ := by
  by_cases empty : (Finset.univ : Finset target.incidence.Atom) = ∅
  · exact Or.inl empty
  right
  obtain ⟨a, _⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨x, y, different, pair, bond, xDegree, yDegree⟩ := shape
  let decode := fun b : target.incidence.Atom => (R.atomEquiv.symm b).val
  have injective : Function.Injective decode :=
    fun _ _ h => R.atomEquiv.symm.injective (Subtype.ext h)
  have oldRetained : decode a ∈ source.atomsInMoleculeComponents components :=
    (R.atomEquiv.symm a).property
  obtain ⟨p, q, pOwner, qOwner, _, _, pSees, qSees⟩ := id bond
  have both : x ∈ source.atomsInMoleculeComponents components ∧
      y ∈ source.atomsInMoleculeComponents components := by
    have membership : decode a = x ∨ decode a = y := by
      have member : decode a ∈ ({x, y} : Finset source.incidence.Atom) :=
        pair ▸ Finset.mem_univ _
      simpa only [Finset.mem_insert, Finset.mem_singleton] using member
    rcases membership with isX | isY
    · have xRetained : x ∈ source.atomsInMoleculeComponents components := isX ▸ oldRetained
      exact ⟨xRetained, q1217_actual_component_sees_retained source components p y
        (pOwner.symm ▸ xRetained) pSees⟩
    · have yRetained : y ∈ source.atomsInMoleculeComponents components := isY ▸ oldRetained
      exact ⟨q1217_actual_component_sees_retained source components q x
        (qOwner.symm ▸ yRetained) qSees, yRetained⟩
  let m := R.atomEquiv ⟨x, both.1⟩
  let n := R.atomEquiv ⟨y, both.2⟩
  have mDecoded : decode m = x := congrArg Subtype.val (R.atomEquiv.symm_apply_apply _)
  have nDecoded : decode n = y := congrArg Subtype.val (R.atomEquiv.symm_apply_apply _)
  have nativeDifferent : m ≠ n := fun same =>
    different (mDecoded.symm.trans ((congrArg decode same).trans nDecoded))
  have image : (Finset.univ.image decode : Finset source.incidence.Atom) = {x, y} := by
    ext b
    constructor
    · intro _
      rw [← pair]
      exact Finset.mem_univ b
    · intro member
      rcases Finset.mem_insert.mp member with isX | isY
      · exact Finset.mem_image.mpr ⟨m, Finset.mem_univ _, mDecoded.trans isX.symm⟩
      · exact Finset.mem_image.mpr ⟨n, Finset.mem_univ _,
          nDecoded.trans (Finset.mem_singleton.mp isY).symm⟩
  have nativePair : (Finset.univ : Finset target.incidence.Atom) = {m, n} := by
    apply Finset.image_injective injective
    rw [image, Finset.image_insert, Finset.image_singleton, mDecoded, nDecoded]
  have nativeRegular := isRegular_of_componentRestriction R regular
  have degree (b : target.incidence.Atom) :
      target.incidence.pieceDegree Finset.univ Finset.univ b =
        source.incidence.pieceDegree Finset.univ Finset.univ (decode b) := by
    rw [target.incidence.pieceDegree_eq_degreeIn R.targetWellFormed.linePathWellFormed
        nativeRegular (Finset.mem_univ _),
      source.incidence.pieceDegree_eq_degreeIn R.sourceWellFormed.linePathWellFormed regular
        (Finset.mem_univ _)]
    exact q1217_actual_component_whole_degree R b
  refine ⟨m, n, nativeDifferent, nativePair, ?_, ?_, ?_⟩
  · apply q1217_actual_component_whole_bond R m n nativeDifferent
    change source.incidence.PieceBondBetween Finset.univ Finset.univ (decode m) (decode n)
    rw [mDecoded, nDecoded]
    exact bond
  · rw [degree, mDecoded]
    exact xDegree
  · rw [degree, nDecoded]
    exact yDegree

-- copy of the private elementary_of_allowed in MixedFixedRootCompositionReorderWordShapes
private theorem elementary_of_allowed {target : MoleculeData}
    (shape : (Finset.univ : Finset target.incidence.Atom) = ∅ ∨
      target.incidence.PieceIsTwo Finset.univ Finset.univ ∨
      target.incidence.PieceIsThree Finset.univ Finset.univ ∨
      target.incidence.PieceIsFour Finset.univ Finset.univ ∨
      target.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ) :
    target.incidence.PieceIsElementary Finset.univ Finset.univ ∨
      target.incidence.atomCount = 0 := by
  rcases shape with empty | two | three | four | pair
  · right
    have card := congrArg Finset.card empty
    simpa only [Finset.card_univ, Finset.card_empty, RawIncidence.Atom, Identity.card] using card
  · exact Or.inl (Or.inl two)
  · exact Or.inl (Or.inr (Or.inl three))
  · exact Or.inl (Or.inr (Or.inr (Or.inl four)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl pair.1))))

/-- **Terminal shapes from extended leaf shapes.** Every complete terminal
component of a tree whose leaves all have whole shapes of `LeafShapeB` is
elementary or atom-free. -/
theorem terminal_shapes_of_allLeafShapesB {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) :
    data.incidence.IsRegular → AllLeafShapesB tree →
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
        (terminalData tree terminal).incidence.atomCount = 0 := by
  induction tree with
  | leaf data wellFormed =>
      intro regular shape component
      let R := canonicalComponentRestrictionRealization wellFormed {component}
      rcases shape with (empty | two | three | four | pair | fortyFour) | thirtyThreeB
      · exact elementary_of_allowed (Or.inl (q1217_actual_component_atoms_empty R empty))
      · exact elementary_of_allowed (q1217_actual_component_allowed_shape R regular (Or.inl two))
      · exact elementary_of_allowed
          (q1217_actual_component_allowed_shape R regular (Or.inr (Or.inl three)))
      · exact elementary_of_allowed
          (q1217_actual_component_allowed_shape R regular (Or.inr (Or.inr (Or.inl four))))
      · exact elementary_of_allowed
          (q1217_actual_component_allowed_shape R regular (Or.inr (Or.inr (Or.inr pair))))
      · rcases component_fortyFour R regular fortyFour with empty | pairShape
        · exact elementary_of_allowed (Or.inl empty)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr pairShape))))
      · rcases component_thirtyThreeB R regular thirtyThreeB.1 with empty | pairShape
        · exact elementary_of_allowed (Or.inl empty)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl pairShape))))
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro regular shapes terminal
      cases terminal with
      | inl value =>
          exact ihFree (generalCutOutputData_isRegular data wellFormed selection regular true)
            shapes.1 value
      | inr value =>
          exact ihFixed (generalCutOutputData_isRegular data wellFormed selection regular false)
            shapes.2 value

/-! ### Literal visibility along the actual free remainders -/

section Remainder

variable {T : MoleculeData}

-- copy of the private remainder_sees in MixedFixedRootCompositionReorderWordShapes
private theorem remainder_sees (R : FreeRemainder T) (faithful : SeesFaithful R)
    (complete : PortsComplete R) {pT : T.incidence.Port} {mR nR : R.data.incidence.Atom}
    (owner : T.incidence.portAtom pT = R.atom mR) (sees : T.incidence.SeesAtom pT (R.atom nR)) :
    ∃ pR : R.data.incidence.Port, R.data.incidence.portAtom pR = mR ∧
      R.data.incidence.SeesAtom pR nR := by
  obtain ⟨pR, hp⟩ := complete pT mR owner
  refine ⟨pR, ?_, ?_⟩
  · apply R.atom.injective
    rw [R.portAtom, hp]
    exact owner
  · rw [faithful, hp]
    exact sees

/-! ### The literal leaves of a built extended co-spine -/

/-- The literal shape of a degree-4 block of the extended plan on the target:
one atom, or two atoms joined by an original bond with its literal ports. -/
def IsolatedWitnessB {M : RawIncidence} (B : BlockB M) : Prop :=
  (∃ x, B.atoms = {x}) ∨
    ∃ (m n : M.Atom) (p q : M.Port), m ≠ n ∧ B.atoms = {m, n} ∧
      M.portAtom p = m ∧ M.portAtom q = n ∧ M.SeesAtom p n ∧ M.SeesAtom q m

/-- **The fixed leaf of a degree-4 block of the extended plan** is a whole
`{4}` or `{44}`. -/
private theorem isolatedLeaf_leafShapeB (R : FreeRemainder T)
    (faithful : SeesFaithful R) (complete : PortsComplete R)
    (B : BlockB T.incidence) (rest : Finset T.incidence.Atom)
    (four : ∀ x ∈ B.atoms, T.incidence.degreeIn (Finset.univ \ rest) x = 4)
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom)
    (witness : IsolatedWitnessB B) :
    LeafShape (generalCutOutputData R.data R.wf
      (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false) := by
  let sel := Finset.univ.filter (fun a : R.data.incidence.Atom => R.atom a ∉ B.atoms)
  let S : Finset R.data.incidence.Atom := Finset.univ \ sel
  have memS (a : R.data.incidence.Atom) : a ∈ S ↔ R.atom a ∈ B.atoms := by
    simp only [S, sel, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_not]
  have hsel : sel = Sᶜ := by
    ext a
    simp only [S, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  have regularR := R.data.incidence.isRegular_of_isFull R.full
  have degreeS (a : R.data.incidence.Atom) (member : R.atom a ∈ B.atoms) :
      R.data.incidence.degreeIn S a = 4 := by
    have key := R.degree sel a
    rw [FreeRemainder.map_filter_not_mem R B.atoms rest disjoint image] at key
    exact key.trans (four _ member)
  show LeafShape (generalCutOutputData R.data R.wf sel false)
  rw [hsel]
  let F := generalCutOutputData R.data R.wf Sᶜ false
  let wfF := generalCutOutputData_wellFormed R.data R.wf Sᶜ false
  have regF : F.incidence.IsRegular := generalCutOutputData_isRegular R.data R.wf Sᶜ regularR false
  let atomsF := generalCutOutputAtomEquiv R.data R.wf Sᶜ false
  let portsF := generalCutOutputPortEquiv R.data R.wf Sᶜ false
  let decode := fun a : F.incidence.Atom => (atomsF a).val
  have injective : Function.Injective decode :=
    fun _ _ h => atomsF.injective (Subtype.ext h)
  have decodeS (a : F.incidence.Atom) : decode a ∈ S := by
    have retained := (atomsF a).property
    simpa only [Finset.mem_compl, decide_eq_false_iff_not, not_not] using retained
  have lift (x : R.data.incidence.Atom) (member : x ∈ S) : ∃ a : F.incidence.Atom, decode a = x :=
    ⟨atomsF.symm ⟨x, by simpa only [Finset.mem_compl, decide_eq_false_iff_not, not_not] using member⟩,
      congrArg Subtype.val (atomsF.apply_symm_apply _)⟩
  have stateV : (Finset.univ.filter (fun b : F.incidence.Atom =>
      (atomsF b).val ∉ (∅ : Finset R.data.incidence.Atom))) = Finset.univ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, not_false_eq_true,
      and_self]
  have degreeF (a : F.incidence.Atom) : F.incidence.pieceDegree Finset.univ Finset.univ a = 4 := by
    rw [F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF (Finset.mem_univ a)]
    have key := p1218_actual_fixed_degree_sdiff R.data R.wf regularR S ∅ a
      (Finset.notMem_empty _)
    rw [Finset.sdiff_empty] at key
    change F.incidence.degreeIn (Finset.univ.filter (fun b : F.incidence.Atom =>
      (atomsF b).val ∉ (∅ : Finset R.data.incidence.Atom))) a = _ at key
    rw [stateV] at key
    rw [key]
    exact degreeS _ ((memS _).mp (decodeS a))
  have inRange (y : T.incidence.Atom) (member : y ∈ B.atoms) :
      ∃ a : R.data.incidence.Atom, R.atom a = y :=
    (image y).mp (Finset.mem_union_left _ member)
  rcases witness with ⟨x, hx⟩ | ⟨m, n, pT, qT, different, hatoms, pOwner, qOwner, pSees, qSees⟩
  · -- one atom: a whole `{4}`
    obtain ⟨s, hs⟩ := inRange x (by rw [hx]; exact Finset.mem_singleton_self x)
    obtain ⟨sF, sDecoded⟩ := lift s ((memS s).mpr (by rw [hs, hx]; exact Finset.mem_singleton_self x))
    have only (b : F.incidence.Atom) : b = sF := by
      apply injective
      apply R.atom.injective
      have member := (memS _).mp (decodeS b)
      rw [hx] at member
      rw [Finset.mem_singleton.mp member, sDecoded, hs]
    have univF : (Finset.univ : Finset F.incidence.Atom) = {sF} := by
      ext b
      simp only [Finset.mem_univ, Finset.mem_singleton, only b]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨sF, univF, degreeF sF⟩)))
  · -- two atoms joined by the original bond: a whole `{44}`
    obtain ⟨mR, hmR⟩ := inRange m (by rw [hatoms]; exact Finset.mem_insert_self m {n})
    obtain ⟨nR, hnR⟩ := inRange n (by rw [hatoms]; simp)
    have mInS : mR ∈ S := (memS mR).mpr (by rw [hmR, hatoms]; exact Finset.mem_insert_self m {n})
    have nInS : nR ∈ S := (memS nR).mpr (by rw [hnR, hatoms]; simp)
    obtain ⟨mF, mDecoded⟩ := lift mR mInS
    obtain ⟨nF, nDecoded⟩ := lift nR nInS
    have nativeDifferent : mF ≠ nF := by
      intro same
      apply different
      rw [← hmR, ← hnR, ← mDecoded, ← nDecoded, same]
    obtain ⟨pR, pROwner, pRSees⟩ := remainder_sees R faithful complete
      (pOwner.trans hmR.symm) (by rw [hnR]; exact pSees)
    obtain ⟨qR, qROwner, qRSees⟩ := remainder_sees R faithful complete
      (qOwner.trans hnR.symm) (by rw [hmR]; exact qSees)
    obtain ⟨_, owners, _, _, _⟩ := p1218_actual_output_literal_decoders R.data R.wf Sᶜ false
    have liftPort (r : R.data.incidence.Port) (rOwner : R.data.incidence.portAtom r ∈ S) :
        ∃ rF : F.incidence.Port, (portsF rF).val = r :=
      ⟨portsF.symm ⟨r, by
          simpa only [Finset.mem_compl, decide_eq_false_iff_not, not_not] using rOwner⟩,
        congrArg Subtype.val (portsF.apply_symm_apply _)⟩
    obtain ⟨pF, pFDecoded⟩ := liftPort pR (by rw [pROwner]; exact mInS)
    obtain ⟨qF, qFDecoded⟩ := liftPort qR (by rw [qROwner]; exact nInS)
    have pFOwner : F.incidence.portAtom pF = mF := by
      apply injective
      change (atomsF (F.incidence.portAtom pF)).val = decode mF
      rw [← owners pF, pFDecoded, pROwner, mDecoded]
    have qFOwner : F.incidence.portAtom qF = nF := by
      apply injective
      change (atomsF (F.incidence.portAtom qF)).val = decode nF
      rw [← owners qF, qFDecoded, qROwner, nDecoded]
    have intact (r : R.data.incidence.Port) (rOwner : R.data.incidence.portAtom r ∈ S) :
        R.data.incidence.SegmentIntact S (R.data.incidence.portEdge r) :=
      segmentIntact_of_degreeIn_eq_four R.data.incidence R.wf.linePathWellFormed
        R.wf.atomsHaveTwoTopPorts R.wf.atomsHaveTwoBottomPorts
        (degreeS _ ((memS _).mp rOwner)) r rfl
    have pFSees : F.incidence.SeesAtom pF nF := by
      apply (p1218_stageFour_fixed_state_intact_sees_iff R.data R.wf S pF nF
        (by rw [pFDecoded]; exact intact pR (by rw [pROwner]; exact mInS))).mpr
      change R.data.incidence.SeesAtom (portsF pF).val (decode nF)
      rw [pFDecoded, nDecoded]
      exact pRSees
    have qFSees : F.incidence.SeesAtom qF mF := by
      apply (p1218_stageFour_fixed_state_intact_sees_iff R.data R.wf S qF mF
        (by rw [qFDecoded]; exact intact qR (by rw [qROwner]; exact nInS))).mpr
      change R.data.incidence.SeesAtom (portsF qF).val (decode mF)
      rw [qFDecoded, mDecoded]
      exact qRSees
    have bond : F.incidence.PieceBondBetween Finset.univ Finset.univ mF nF :=
      ⟨pF, qF, pFOwner, qFOwner,
        F.incidence.piecePortForm_eq_bond_of_seesAtom wfF.linePathWellFormed
          (F.incidence.segmentIntact_univ _) (Finset.mem_univ nF)
          (by rw [pFOwner]; exact nativeDifferent.symm) pFSees,
        F.incidence.piecePortForm_eq_bond_of_seesAtom wfF.linePathWellFormed
          (F.incidence.segmentIntact_univ _) (Finset.mem_univ mF)
          (by rw [qFOwner]; exact nativeDifferent) qFSees,
        pFSees, qFSees⟩
    have univF : (Finset.univ : Finset F.incidence.Atom) = {mF, nF} := by
      ext b
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have member := (memS _).mp (decodeS b)
      rw [hatoms, Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with isM | isN
      · left
        apply injective
        apply R.atom.injective
        rw [isM, mDecoded, hmR]
      · right
        apply injective
        apply R.atom.injective
        rw [isN, nDecoded, hnR]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨mF, nF, nativeDifferent, univF, bond, degreeF mF, degreeF nF⟩))))

/-- **The fixed leaf of a peeled block of the extended plan** has a whole
shape; the fixed leaf of a `{33B}` block is the actual whole `{33B}`. -/
private theorem fixedLeaf_leafShapeB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T)
    (faithful : SeesFaithful R) (complete : PortsComplete R)
    (B : BlockB T.incidence) (rest : Finset T.incidence.Atom)
    (valid : B.Valid (Finset.univ \ rest)) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom)
    (witness : B.tag = .isolated → IsolatedWitnessB B) :
    LeafShapeB (generalCutOutputData R.data R.wf
      (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false) := by
  have regularR := R.data.incidence.isRegular_of_isFull R.full
  cases htag : B.tag with
  | two =>
      have v : TwoValidB B rest := by
        unfold BlockB.Valid at valid
        rw [htag] at valid
        exact valid
      obtain ⟨x, hx, deg, sides⟩ := v
      let s := blockAtomB R hx image
      have hs : R.atom s = x := blockAtomB_spec R hx image
      obtain ⟨notRest, image'⟩ := singleton_context R hx disjoint image hs
      have shape := (fixedLeaf_shapes R.data R.wf regularR s).1
        (remainder_pieceIsTwo twf R rest s notRest image' (by rw [hs]; exact deg)
          (by rw [hs]; exact sides))
      rw [← erase_eq_filter R hx hs]
      exact Or.inl (Or.inr (Or.inl shape))
  | three =>
      have v : ThreeValidB B rest := by
        unfold BlockB.Valid at valid
        rw [htag] at valid
        exact valid
      obtain ⟨x, hx, deg⟩ := v
      let s := blockAtomB R hx image
      have hs : R.atom s = x := blockAtomB_spec R hx image
      obtain ⟨notRest, image'⟩ := singleton_context R hx disjoint image hs
      have shape := (fixedLeaf_shapes R.data R.wf regularR s).2
        (remainder_pieceIsThree R rest s notRest image' (by rw [hs]; exact deg))
      rw [← erase_eq_filter R hx hs]
      exact Or.inl (Or.inr (Or.inr (Or.inl shape)))
  | isolated =>
      have four : ∀ x ∈ B.atoms, T.incidence.degreeIn (Finset.univ \ rest) x = 4 := by
        unfold BlockB.Valid at valid
        rw [htag] at valid
        exact valid.2
      exact Or.inl
        (isolatedLeaf_leafShapeB R faithful complete B rest four disjoint image (witness htag))
  | thirtyThreeB =>
      exact Or.inr (fixedLeaf_thirtyThreeB twf treg noTwo R
        (thirtyThreeBValid_of_valid htag valid) disjoint image).1

/-- **The base leaf of a built extended co-spine** has a whole shape; it is
never a `{2}`, `{3}` or `{33B}` block, since every atom of the full target
has degree four in the initial state. -/
private theorem baseLeaf_leafShapeB (twf : T.WellFormed) (full : T.IsFull)
    (R : FreeRemainder T) (faithful : SeesFaithful R) (complete : PortsComplete R)
    (B : BlockB T.incidence)
    (valid : B.Valid (Finset.univ \ (∅ ∪ atomsOfB ([] : List (BlockB T.incidence)))))
    (image : ∀ x, x ∈ atomsOfB [B] ↔ x ∈ Set.range R.atom)
    (witness : B.tag = .isolated → IsolatedWitnessB B) : LeafShapeB R.data := by
  have state : (Finset.univ \ (∅ ∪ atomsOfB ([] : List (BlockB T.incidence)))) =
      Finset.univ := by
    simp [atomsOfB]
  have fourT (x : T.incidence.Atom) : T.incidence.degreeIn Finset.univ x = 4 :=
    degreeIn_univ_of_isFull twf.atomsHaveTwoTopPorts twf.atomsHaveTwoBottomPorts full x
  have regularR := R.data.incidence.isRegular_of_isFull R.full
  have degreeR (a : R.data.incidence.Atom) :
      R.data.incidence.pieceDegree Finset.univ Finset.univ a = 4 := by
    rw [R.data.incidence.pieceDegree_eq_degreeIn R.wf.linePathWellFormed regularR
      (Finset.mem_univ a)]
    exact degreeIn_univ_of_isFull R.wf.atomsHaveTwoTopPorts R.wf.atomsHaveTwoBottomPorts R.full a
  have imageB (y : T.incidence.Atom) : y ∈ B.atoms ↔ y ∈ Set.range R.atom := by
    rw [← atomsOfB_singleton B]
    exact image y
  cases htag : B.tag with
  | two =>
      exfalso
      unfold BlockB.Valid at valid
      rw [htag] at valid
      obtain ⟨x, _, deg, _⟩ := valid
      rw [state, fourT] at deg
      exact absurd deg (by norm_num)
  | three =>
      exfalso
      unfold BlockB.Valid at valid
      rw [htag] at valid
      obtain ⟨x, _, deg⟩ := valid
      rw [state, fourT] at deg
      exact absurd deg (by norm_num)
  | isolated =>
      left
      rcases witness htag with ⟨x, hx⟩ |
          ⟨m, n, pT, qT, different, hatoms, pOwner, qOwner, pSees, qSees⟩
      · obtain ⟨s, hs⟩ := (imageB x).mp (by rw [hx]; exact Finset.mem_singleton_self x)
        have univR : (Finset.univ : Finset R.data.incidence.Atom) = {s} := by
          ext b
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          apply R.atom.injective
          have member := (imageB (R.atom b)).mpr ⟨b, rfl⟩
          rw [hx] at member
          rw [Finset.mem_singleton.mp member, hs]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, univR, degreeR s⟩)))
      · obtain ⟨mR, hmR⟩ := (imageB m).mp (by rw [hatoms]; exact Finset.mem_insert_self m {n})
        obtain ⟨nR, hnR⟩ := (imageB n).mp (by rw [hatoms]; simp)
        have nativeDifferent : mR ≠ nR := by
          intro same
          apply different
          rw [← hmR, ← hnR, same]
        obtain ⟨pR, pROwner, pRSees⟩ := remainder_sees R faithful complete
          (pOwner.trans hmR.symm) (by rw [hnR]; exact pSees)
        obtain ⟨qR, qROwner, qRSees⟩ := remainder_sees R faithful complete
          (qOwner.trans hnR.symm) (by rw [hmR]; exact qSees)
        have bond : R.data.incidence.PieceBondBetween Finset.univ Finset.univ mR nR :=
          ⟨pR, qR, pROwner, qROwner,
            R.data.incidence.piecePortForm_eq_bond_of_seesAtom R.wf.linePathWellFormed
              (R.data.incidence.segmentIntact_univ _) (Finset.mem_univ nR)
              (by rw [pROwner]; exact nativeDifferent.symm) pRSees,
            R.data.incidence.piecePortForm_eq_bond_of_seesAtom R.wf.linePathWellFormed
              (R.data.incidence.segmentIntact_univ _) (Finset.mem_univ mR)
              (by rw [qROwner]; exact nativeDifferent) qRSees,
            pRSees, qRSees⟩
        have univR : (Finset.univ : Finset R.data.incidence.Atom) = {mR, nR} := by
          ext b
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          have member := (imageB (R.atom b)).mpr ⟨b, rfl⟩
          rw [hatoms, Finset.mem_insert, Finset.mem_singleton] at member
          rcases member with isM | isN
          · left
            apply R.atom.injective
            rw [isM, hmR]
          · right
            apply R.atom.injective
            rw [isN, hnR]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨mR, nR, nativeDifferent, univR, bond, degreeR mR, degreeR nR⟩))))
  | thirtyThreeB =>
      exfalso
      unfold BlockB.Valid at valid
      rw [htag] at valid
      obtain ⟨x, _, _, hxy, shape, _, _⟩ := valid
      have xMem : x ∈ B.atoms := by
        rw [hxy]
        exact Finset.mem_insert_self x _
      have deg := degreeIn_of_pieceIsThirtyThree T.incidence twf.linePathWellFormed
        (T.incidence.isRegular_of_isFull full) shape.1 xMem
      rw [state, fourT] at deg
      exact absurd deg (by norm_num)

/-- **Every literal leaf of a built extended co-spine has a whole shape**,
`{33B}` allowed. -/
theorem build_allLeafShapesB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (full : T.IsFull) :
    ∀ (R : FreeRemainder T) (rev : List (BlockB T.incidence)) (valid : RevValidB ∅ rev)
      (image : ∀ x, x ∈ atomsOfB rev ↔ x ∈ Set.range R.atom),
      SeesFaithful R → PortsComplete R →
      (∀ B ∈ rev, B.tag = .isolated → IsolatedWitnessB B) →
      AllLeafShapesB (buildB twf treg noTwo R rev valid image).1
  | R, [], valid, image, _, _, _ => by
      rw [buildB_nil]
      left
      left
      ext a
      simp only [Finset.mem_univ, Finset.notMem_empty, iff_false]
      intro _
      have member := (image (R.atom a)).mpr ⟨a, rfl⟩
      simp [atomsOfB] at member
  | R, [B], valid, image, faithful, complete, witness => by
      rw [buildB_singleton]
      exact baseLeaf_leafShapeB twf full R faithful complete B valid.1 image
        (witness B List.mem_cons_self)
  | R, B :: B' :: rest, valid, image, faithful, complete, witness => by
      rw [buildB_cons_cons]
      refine ⟨build_allLeafShapesB twf treg noTwo full _ (B' :: rest) valid.2.2
        (image_nextB twf treg noTwo R B (B' :: rest) valid.1 valid.2.1 image) (faithful.peel _)
        (complete.peel _) (fun C member => witness C (List.mem_cons_of_mem _ member)), ?_⟩
      change LeafShapeB (generalCutOutputData R.data R.wf
        (peelNodeB twf treg noTwo R B (∅ ∪ atomsOfB (B' :: rest)) valid.1 valid.2.1
          (image_headB image)).selection false)
      rw [peelNodeB_selection twf treg noTwo R B _ valid.1 valid.2.1 (image_headB image)]
      exact fixedLeaf_leafShapeB twf treg noTwo R faithful complete B _ valid.1 valid.2.1
        (image_headB image) (witness B List.mem_cons_self)

end Remainder

/-! ### The refined blocks of a run output -/

/-- A degree-4 block of a component of the extended plan is its whole `{4}`
atom or its whole `{44}` pair with the component's original bond. -/
theorem isolatedWitness_of_mem_refineComponentB {M : RawIncidence} (select : Bool) (k : ℕ)
    (X : M.CutComponent) (B : BlockB M) (member : B ∈ refineComponentB select k X)
    (isolated : B.tag = .isolated) : IsolatedWitnessB B := by
  unfold refineComponentB at member
  by_cases htwo : X.IsTwo
  · rw [ite_eq_left htwo, List.mem_singleton] at member
    subst member
    exact TagB.noConfusion isolated
  rw [ite_eq_right htwo] at member
  by_cases hthree : X.IsThree
  · rw [ite_eq_left hthree, List.mem_singleton] at member
    subst member
    exact TagB.noConfusion isolated
  rw [ite_eq_right hthree] at member
  by_cases hiso : X.IsFour ∨ X.IsFortyFour
  · rw [ite_eq_left hiso, List.mem_singleton] at member
    subst member
    rcases hiso with ⟨n, hn, _⟩ | ⟨m, n, different, hatoms, bond, _, _⟩
    · exact Or.inl ⟨n, hn⟩
    · obtain ⟨p, q, pOwner, qOwner, _, _, pSees, qSees⟩ := bond
      exact Or.inr ⟨m, n, p, q, different, hatoms, pOwner, qOwner, pSees, qSees⟩
  rw [ite_eq_right hiso] at member
  by_cases hA : X.IsThirtyThreeA
  · rw [dite_eq_left hA] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with same | same
    · subst same
      exact TagB.noConfusion isolated
    · subst same
      exact TagB.noConfusion isolated
  · rw [dite_eq_right hA] at member
    by_cases hB : X.IsThirtyThreeB
    · rw [ite_eq_left hB, List.mem_singleton] at member
      subst member
      exact TagB.noConfusion isolated
    · rw [ite_eq_right hB] at member
      exact absurd member List.not_mem_nil

theorem isolatedWitness_of_mem_refinePlanB {M : RawIncidence} (select : ℕ → Bool)
    (mol : M.CutMolecule) (B : BlockB M) (member : B ∈ refinePlanB select mol)
    (isolated : B.tag = .isolated) : IsolatedWitnessB B := by
  obtain ⟨k, X, _, inComponent⟩ := (mem_refinePlanFromB select 0 mol B).mp member
  exact isolatedWitness_of_mem_refineComponentB _ _ X B inComponent isolated

/-! ### The word -/

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **Every complete terminal component of a word leaf's extended refined
co-spine is elementary or atom-free.** -/
theorem wordTerminalShapesB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∀ terminal : TerminalComponent (outputCoSpineBCore output leaf select noTwo).1,
      (terminalData (outputCoSpineBCore output leaf select noTwo).1
          terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
        (terminalData (outputCoSpineBCore output leaf select noTwo).1 terminal).incidence.atomCount =
          0 := by
  let twf := (output.word.trace leaf.1).target_wellFormed
  let full := targetFullCore output leaf
  have regular := (output.word.target leaf.1).incidence.isRegular_of_isFull full
  have chrono := chronoValidB_refinePlan_run twf.linePathWellFormed twf.parentAcyclic regular
    select leaf.2 Set.univ (output.legal leaf) (output_shapesBCore output leaf)
  apply terminal_shapes_of_allLeafShapesB _ regular
  exact build_allLeafShapesB twf regular (output_target_noTwoCore output leaf noTwo) full
    (FreeRemainder.root _ twf full)
    (refinePlanB select (outputMolecule output.word leaf)).reverse
    (revValidB_reverse_of_chronoValidB ∅ _ chrono.1) (image_rootB twf full chrono.2)
    (seesFaithful_root twf full) (portsComplete_root twf full)
    (fun B member isolated => isolatedWitness_of_mem_refinePlanB _ _ B
      (List.mem_reverse.mp member) isolated)

/-- **The shape hypothesis of the velocity-image consumer** on a word leaf's
extended refined co-spine: every unselected terminal is elementary or
atom-free. -/
theorem wordShapesB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∀ terminal : TerminalComponent (outputCoSpineBCore output leaf select noTwo).1,
      terminal ∉ selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2 →
      (terminalData (outputCoSpineBCore output leaf select noTwo).1
          terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
        (terminalData (outputCoSpineBCore output leaf select noTwo).1 terminal).incidence.atomCount =
          0 :=
  fun terminal _ => wordTerminalShapesB output leaf select noTwo terminal

end Shapes

/-! ## The leaf pairing: algebra

Mirrors `MixedFixedRootCompositionReorderWordAlgebra`. -/

section Algebra

open ActualProfileCutTree ActualProfileCutTree.P818 ActualODeletionPrefixClockBlock
open ActualNormalThreeAngularChart ActualODeletionContactReconstruction

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

-- copy of the private measurable_cellTest in MixedFixedRootCompositionReorderWordAlgebra
private theorem measurable_cellTest (output : PerLeafCore constants input) (leaf : Leaf output.word)
    {Theta : Type*} [MeasurableSpace Theta]
    {H : Theta × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence →
      ℝ≥0∞}
    (hH : Measurable H) :
    Measurable (fun point : Theta × Definition73AllEdgeRealAssociatedVariables d
        source.molecule.data.incidence =>
      (allEdgeCellCore output leaf).indicator (fun state => H (point.1, state)) point.2) := by
  simp only [Set.indicator_apply]
  exact Measurable.ite ((measurableSet_allEdgeCellCore output leaf).preimage measurable_snd) hH
    measurable_const

/-- **The extended leaf pairing is jointly measurable in the selected angles**
when the test depends measurably on them. -/
theorem measurable_wordPairingB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    {H : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) →
        ℝ≥0∞}
    (hH : Measurable H) :
    Measurable (fun theta => wordPairingB output leaf select noTwo choices sourceSchedule
      sourcePresentations theta (fun obs => H (theta, obs))) := by
  have cell := measurable_cellTest output leaf
    (Theta := AnglesB (outputCoSpineBCore output leaf select noTwo).2 d × ℝ≥0∞)
    (H := fun point => H (point.1.1, (point.1.2, point.2)))
    (hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have restored := measurable_restoredObservable_parameter (output.word.trace leaf.1)
    sourceSchedule sourcePresentations epsilon cell
  have outer : Measurable (fun point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence) =>
      restoredObservable (output.word.trace leaf.1) sourceSchedule sourcePresentations epsilon
        ((allEdgeCellCore output leaf).indicator (fun state => H (point.1, (point.2.1, state))))
        point.2.2) :=
    restored.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  exact measurable_unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
    (targetFullCore output leaf) d epsilon outer

/-- **The extended leaf pairing is monotone** in a measurable test. -/
theorem wordPairing_monoB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    {W V : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence →
      ℝ≥0∞}
    (hW : Measurable W) (hV : Measurable V) (hle : ∀ obs, W obs ≤ V obs) :
    wordPairingB output leaf select noTwo choices sourceSchedule sourcePresentations theta W ≤
      wordPairingB output leaf select noTwo choices sourceSchedule sourcePresentations theta
        V := by
  unfold wordPairingB
  apply unweighted_monoB _ d epsilon _ choices theta
  intro obs
  have hWcell : Measurable ((allEdgeCellCore output leaf).indicator (fun state => W (obs.1, state))) :=
    (hW.comp (measurable_const.prodMk measurable_id)).indicator
      (measurableSet_allEdgeCellCore output leaf)
  have hVcell : Measurable ((allEdgeCellCore output leaf).indicator (fun state => V (obs.1, state))) :=
    (hV.comp (measurable_const.prodMk measurable_id)).indicator
      (measurableSet_allEdgeCellCore output leaf)
  refine restoredObservable_mono (output.word.trace leaf.1) sourceSchedule sourcePresentations
    epsilon hWcell hVcell (fun state => ?_) obs.2
  by_cases member : state ∈ allEdgeCellCore output leaf
  · rw [Set.indicator_of_mem member, Set.indicator_of_mem member]
    exact hle _
  · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member]

/-- **A finite constant factor leaves the extended leaf pairing.** -/
theorem wordPairing_const_mulB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (c : ℝ≥0∞)
    (finite : c ≠ ⊤)
    {W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence →
      ℝ≥0∞}
    (hW : Measurable W) :
    wordPairingB output leaf select noTwo choices sourceSchedule sourcePresentations theta
        (fun obs => c * W obs) =
      c * wordPairingB output leaf select noTwo choices sourceSchedule sourcePresentations theta
        W := by
  unfold wordPairingB
  rw [← unweighted_const_mulB _ d epsilon c finite]
  congr 1
  funext obs
  have hcell : Measurable ((allEdgeCellCore output leaf).indicator (fun state => W (obs.1, state))) :=
    (hW.comp (measurable_const.prodMk measurable_id)).indicator
      (measurableSet_allEdgeCellCore output leaf)
  rw [allEdgeCell_indicator_const_mulCore output leaf c (fun state => W (obs.1, state))]
  exact congrFun (restoredObservable_const_mul (output.word.trace leaf.1) sourceSchedule
    sourcePresentations epsilon c _ hcell) obs.2

end Algebra

/-! ## Target-to-source readers on the word graph

Mirrors `MixedFixedRootCompositionReorderWordTransport`. -/

section Transport

open ActualProfileCutTree ActualODeletionPrefixClockBlock ActualCutTreeRegularContact
open ActualCutTreeFinalComponentOrder ActualProjectedClockDomain

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The extended word graph gives the extended target readback graph** at
the transported state, for every target presentation family. -/
theorem readbackGraph_of_wordReadbackGraphB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations :
      (output.word.target leaf.1).incidence.Definition73AtomBranchPresentationFamily)
    {parameters : ParametersB (outputCoSpineBCore output leaf select noTwo).2 d}
    {state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence}
    (graph : (parameters, state) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations sourcePresentations) :
    (parameters, (output.word.trace leaf.1).stateTransport state) ∈
      readbackGraphB (outputCoSpineBCore output leaf select noTwo).2 choices orientations
        (targetFullCore output leaf) d epsilon targetPresentations :=
  ⟨regular_stateTransport (output.word.trace leaf.1) sourcePresentations targetPresentations
    epsilon state graph.1, graph.2⟩

/-- **W3 on the extended co-spine: the selected source clocks are the
original clocks** of their retained source atoms, on the extended word
graph. -/
theorem wordSelectedClocks_eq_of_graphB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (omega : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) →
      HardSphere.CollisionNormal d)
    (time : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) → ℝ)
    (velocity : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) →
      Velocity d)
    (state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d
        ((terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))), state) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations sourcePresentations) :
    wordSelectedClocksB output leaf select noTwo time = fun atom => state.2 atom.val := by
  funext atom
  have member : atom.val ∈ sourceSelectedAtomsB output leaf select noTwo := by
    by_contra absent
    exact (Finset.mem_sdiff.mp atom.property).2
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, absent⟩)
  have decoded : (output.word.trace leaf.1).retainedAtomEmbedding
      ((sourceSelectedEquivB output leaf select noTwo).symm ⟨atom.val, member⟩).val =
        atom.val :=
    congrArg Subtype.val ((sourceSelectedEquivB output leaf select noTwo).apply_symm_apply
      ⟨atom.val, member⟩)
  have clock := timeReadbackB (outputCoSpineBCore output leaf select noTwo).2 choices orientations
    (targetFullCore output leaf) d epsilon _ ((output.word.trace leaf.1).stateTransport state) graph.2
    ((sourceSelectedEquivB output leaf select noTwo).symm ⟨atom.val, member⟩)
  rw [MeasurableEquiv.apply_symm_apply, stateTransport_clock, decoded] at clock
  exact clock

/-- **W3 on the extended co-spine: nonzero support in time.** On the extended
word graph, an original state in the original strict time domain puts the
selected clocks in the original projected domain, the unselected source atoms
omitted. -/
theorem wordSelectedClocks_mem_projectedDomain_of_graphB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (omega : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) →
      HardSphere.CollisionNormal d)
    (time : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) → ℝ)
    (velocity : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) →
      Velocity d)
    (state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d
        ((terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))), state) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations sourcePresentations)
    (tau : PositiveLayerWidth)
    (intime : state.2 ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers tau) :
    wordSelectedClocksB output leaf select noTwo time ∈
      projectedDomain source.molecule.data.layers tau
        (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo) := by
  rw [wordSelectedClocks_eq_of_graphB output leaf select noTwo choices orientations
    sourcePresentations omega time velocity state graph]
  exact ⟨state.2, intime, rfl⟩

/-- **W4 on the extended co-spine: the C-scattering / O-copy inputs of the
actual velocity image on the extended word graph.** For any slot geometry of
the selected terminals of the leaf's extended co-spine tree, at the state
transported from the original state: the O copies of every target O atom at
the glued restricted state, the literal slot velocities of a selected C
terminal scattered by its selected normal, the copied slot velocities of a
selected O terminal, and the selected velocity at every `F` slot. -/
theorem wordOverlapVelocityImage_inputsB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (witness : IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations :
      (output.word.target leaf.1).incidence.Definition73AtomBranchPresentationFamily)
    (omega : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) →
      HardSphere.CollisionNormal d)
    (time : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) → ℝ)
    (velocity : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) →
      Velocity d)
    (state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d
        ((terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))), state) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations sourcePresentations)
    (atom : (t : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2)) →
      (terminalData (outputCoSpineBCore output leaf select noTwo).1 t.1).incidence.Atom)
    (p : (t : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2)) →
      (terminalData (outputCoSpineBCore output leaf select noTwo).1
        t.1).incidence.Definition73AtomBranchPresentation (atom t))
    (side : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) → Side)
    (H : (t : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2)) →
      Definition73FixedEdge (terminalData (outputCoSpineBCore output leaf select noTwo).1 t.1).incidence)
    (F : (t : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2)) →
      Definition73StarEdge (terminalData (outputCoSpineBCore output leaf select noTwo).1 t.1).incidence)
    (slots : ∀ t : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2),
      (H t).1 = (if side t = .bottom then (p t).bottomEdgeAtSlot 0 else (p t).topEdgeAtSlot 0) ∧
      (F t).1 = (if side t = .bottom then (p t).bottomEdgeAtSlot 1 else (p t).topEdgeAtSlot 1)) :
    let targetState := (output.word.trace leaf.1).stateTransport state
    let originalFixed :=
      definition73RestrictFixedPhase d (output.word.target leaf.1).incidence targetState.1
    let starInput : Definition73RealAssociatedVariables d (output.word.target leaf.1).incidence :=
      (definition73RestrictStarPhase d (output.word.target leaf.1).incidence targetState.1,
        targetState.2)
    let read := fun (t : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2))
        (edge : (terminalData (outputCoSpineBCore output leaf select noTwo).1 t.val).incidence.Edge) =>
      ((terminalState (outputCoSpineBCore output leaf select noTwo).1 d originalFixed starInput
        t.val).1 edge).2
    (∀ targetAtom : (output.word.target leaf.1).incidence.Atom,
      (output.word.target leaf.1).incidence.atomKind targetAtom = .O →
        (targetPresentations targetAtom).outgoingPhasePair
            (definition73GlueFixedPhase d (output.word.target leaf.1).incidence originalFixed
              starInput.1) =
          (targetPresentations targetAtom).incomingPhasePair
            (definition73GlueFixedPhase d (output.word.target leaf.1).incidence originalFixed
              starInput.1)) ∧
    (∀ t : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2),
      (terminalData (outputCoSpineBCore output leaf select noTwo).1 t.val).incidence.atomKind
          (atom t) = .C →
        read t ((p t).topEdgeAtSlot 0) =
          HardSphere.postVelocity (read t ((p t).bottomEdgeAtSlot 0))
            (read t ((p t).bottomEdgeAtSlot 1)) (omega t : Velocity d) ∧
        read t ((p t).topEdgeAtSlot 1) =
          HardSphere.postPartnerVelocity (read t ((p t).bottomEdgeAtSlot 0))
            (read t ((p t).bottomEdgeAtSlot 1)) (omega t : Velocity d)) ∧
    (∀ t : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2),
      (terminalData (outputCoSpineBCore output leaf select noTwo).1 t.val).incidence.atomKind
          (atom t) = .O →
        read t ((p t).topEdgeAtSlot 0) = read t ((p t).bottomEdgeAtSlot 0) ∧
        read t ((p t).topEdgeAtSlot 1) = read t ((p t).bottomEdgeAtSlot 1)) ∧
    (∀ t : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2),
      read t (F t).val = velocity t) :=
  overlapVelocityImage_inputsB (outputCoSpineBCore output leaf select noTwo).2 choices orientations
    witness (targetFullCore output leaf) d epsilon targetPresentations omega time velocity
    ((output.word.trace leaf.1).stateTransport state)
    (readbackGraph_of_wordReadbackGraphB output leaf select noTwo choices orientations
      sourcePresentations targetPresentations graph)
    atom p side H F slots

end Transport

end

end Boltzmann.Estimates.MixedFixedRootCompositionReorderWordB
