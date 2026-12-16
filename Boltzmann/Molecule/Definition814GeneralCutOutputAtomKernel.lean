module

public import Boltzmann.Molecule.Definition812GeneralCutOutputFactors
public import Boltzmann.Molecule.Definition73RawAtomStateKernel
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Actual one-atom joint transitions on the two general-cut outputs

The source is the actual WHOLE cut, not its pre-cut molecule. The two
existing complete-component readers retain every whole-cut edge and atom.
An actual atom transition commutes with its own component reader and
leaves the other component state literally unchanged. Consequently the
JOINT image of the genuine regular-contact state kernel is the actual
active-side state kernel times the Dirac at the unchanged other state.

Both coordinates are retained. The active contact mass is not normalized,
and the inactive marginal is not asserted to have unit mass. The same
arbitrary joint test may involve all phase and real-time coordinates of
both outputs. No contact, independence, fullness or fixed-end compatibility
premise is added. This is not the pre-cut source measure identity, a
fixed-top disintegration or the full Proposition 8.14 operator equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutOutputAtomKernel

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem inversePort_edge
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    (port : target.incidence.Port) :
    source.incidence.portEdge (restriction.portEquiv.symm port).val =
      (restriction.edgeEquiv.symm (target.incidence.portEdge port)).val := by
  have same : (restriction.portEquiv.symm port).edge =
      restriction.edgeEquiv.symm (target.incidence.portEdge port) := by
    apply restriction.edgeEquiv.injective
    rw [← restriction.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val same

private theorem restriction_target_top_edges
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    {atom : target.incidence.Atom}
    (original : source.incidence.Definition73AtomBranchPresentation
      (restriction.atomEquiv.symm atom).val) :
    (restriction.edgeEquiv.symm
        (target.incidence.portEdge (restriction.targetAtomBranchPresentation original).topFirst)).val =
        source.incidence.portEdge original.topFirst ∧
      (restriction.edgeEquiv.symm
        (target.incidence.portEdge (restriction.targetAtomBranchPresentation original).topSecond)).val =
        source.incidence.portEdge original.topSecond := by
  have direct := restriction.targetAtomBranchPresentation_source_direct original
  constructor
  · exact (inversePort_edge restriction _).symm.trans
      (congrArg source.incidence.portEdge direct.2.2.1)
  · exact (inversePort_edge restriction _).symm.trans
      (congrArg source.incidence.portEdge direct.2.2.2)

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) {d : ℕ}

local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Out" side => MoleculeData.incidence (generalCutOutputData data wellFormed selection side)
local notation "State" X => Definition73AllEdgeRealAssociatedVariables d X

/-- The existing complete output reader is measurable on the entire
all-edge and real-time carrier, without a contact restriction. -/
theorem measurable_generalCutOutputState (side : Bool) :
    Measurable (generalCutOutputState (d := d) data wellFormed selection side) := by
  change Measurable (fun state : State Whole =>
    ((fun edge => state.1
        ((generalCutOutputRealization data wellFormed selection side).edgeEquiv.symm edge).val),
      fun atom => state.2
        ((generalCutOutputRealization data wellFormed selection side).atomEquiv.symm atom).val))
  fun_prop

/-- The two target top edges decode to the same whole-cut top edges in
the same order. No equality of just their phase values is used. -/
theorem generalCutOutput_top_edges (side : Bool)
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (atom : (Out side).Atom) :
    (generalCutOutputEdgeEquiv data wellFormed selection side
      ((Out side).portEdge
        (generalCutOutputBranchPresentationFamily data wellFormed selection side original atom).topFirst)).val =
      (Whole).portEdge
        (original (generalCutOutputAtomEquiv data wellFormed selection side atom).val).topFirst ∧
    (generalCutOutputEdgeEquiv data wellFormed selection side
      ((Out side).portEdge
        (generalCutOutputBranchPresentationFamily data wellFormed selection side original atom).topSecond)).val =
      (Whole).portEdge
        (original (generalCutOutputAtomEquiv data wellFormed selection side atom).val).topSecond := by
  exact restriction_target_top_edges (generalCutOutputRealization data wellFormed selection side)
    (original (generalCutOutputAtomEquiv data wellFormed selection side atom).val)

private theorem edgeDecoder_injective (side : Bool) :
    Function.Injective (fun edge : (Out side).Edge =>
      (generalCutOutputEdgeEquiv data wellFormed selection side edge).val) := by
  intro first second same
  exact (generalCutOutputEdgeEquiv data wellFormed selection side).injective (Subtype.ext same)

private theorem atomDecoder_injective (side : Bool) :
    Function.Injective (fun atom : (Out side).Atom =>
      (generalCutOutputAtomEquiv data wellFormed selection side atom).val) := by
  intro first second same
  exact (generalCutOutputAtomEquiv data wellFormed selection side).injective (Subtype.ext same)

private theorem edgeDecoder_ne_other {side other : Bool} (different : side ≠ other)
    (edge : (Out side).Edge) (otherEdge : (Out other).Edge) :
    (generalCutOutputEdgeEquiv data wellFormed selection other otherEdge).val ≠
      (generalCutOutputEdgeEquiv data wellFormed selection side edge).val := by
  intro same
  have first := (generalCutOutputEdgeEquiv data wellFormed selection side edge).property
  have second := (generalCutOutputEdgeEquiv data wellFormed selection other otherEdge).property
  rw [same] at second
  exact different (first.symm.trans second)

private theorem atomDecoder_ne_other {side other : Bool} (different : side ≠ other)
    (atom : (Out side).Atom) (otherAtom : (Out other).Atom) :
    (generalCutOutputAtomEquiv data wellFormed selection other otherAtom).val ≠
      (generalCutOutputAtomEquiv data wellFormed selection side atom).val := by
  intro same
  have first := (generalCutOutputAtomEquiv data wellFormed selection side atom).property
  have second := (generalCutOutputAtomEquiv data wellFormed selection other otherAtom).property
  rw [same] at second
  exact different (first.symm.trans second)

/-- Restriction to the active output commutes with the literal outgoing
edge writes AND the same actual atom-time write, at every source state. -/
theorem generalCutOutputState_update_active (side : Bool)
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (atom : (Out side).Atom) (state : State Whole)
    (output : Definition73LocalPhaseTimeOutput d) :
    generalCutOutputState data wellFormed selection side
        ((original (generalCutOutputAtomEquiv data wellFormed selection side atom).val).updateAllEdgePhaseTimeState state output) =
      (generalCutOutputBranchPresentationFamily data wellFormed selection side original atom).updateAllEdgePhaseTimeState
          (generalCutOutputState data wellFormed selection side state) output := by
  let originalAtom := (generalCutOutputAtomEquiv data wellFormed selection side atom).val
  let target := generalCutOutputBranchPresentationFamily data wellFormed selection side original atom
  have tops := generalCutOutput_top_edges data wellFormed selection side original atom
  apply Prod.ext
  · funext edge
    have first :
        (generalCutOutputEdgeEquiv data wellFormed selection side edge).val =
            (Whole).portEdge (original originalAtom).topFirst ↔
          edge = (Out side).portEdge target.topFirst := by
      rw [← tops.1]
      exact (edgeDecoder_injective data wellFormed selection side).eq_iff
    have second :
        (generalCutOutputEdgeEquiv data wellFormed selection side edge).val =
            (Whole).portEdge (original originalAtom).topSecond ↔
          edge = (Out side).portEdge target.topSecond := by
      rw [← tops.2]
      exact (edgeDecoder_injective data wellFormed selection side).eq_iff
    change Function.update
        (Function.update state.1 ((Whole).portEdge (original originalAtom).topFirst) output.1.1)
        ((Whole).portEdge (original originalAtom).topSecond) output.1.2
        (generalCutOutputEdgeEquiv data wellFormed selection side edge).val =
      Function.update
        (Function.update (generalCutOutputState data wellFormed selection side state).1
          ((Out side).portEdge target.topFirst) output.1.1)
        ((Out side).portEdge target.topSecond) output.1.2 edge
    simp only [Function.update_apply, first, second]
    rfl
  · funext otherAtom
    exact congrFun (Function.update_comp_eq_of_injective
      (state.2 : data.incidence.Atom → ℝ)
      (atomDecoder_injective data wellFormed selection side) atom output.2) otherAtom

/-- The complete complementary output state is unchanged pointwise.
This is a state identity, not a claim that its marginal measure has mass one. -/
theorem generalCutOutputState_update_inactive {side other : Bool}
    (different : side ≠ other)
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (atom : (Out side).Atom) (state : State Whole)
    (output : Definition73LocalPhaseTimeOutput d) :
    generalCutOutputState data wellFormed selection other
        ((original (generalCutOutputAtomEquiv data wellFormed selection side atom).val).updateAllEdgePhaseTimeState state output) =
      generalCutOutputState data wellFormed selection other state := by
  let originalAtom := (generalCutOutputAtomEquiv data wellFormed selection side atom).val
  have tops := generalCutOutput_top_edges data wellFormed selection side original atom
  apply Prod.ext
  · funext edge
    have first : (generalCutOutputEdgeEquiv data wellFormed selection other edge).val ≠
        (Whole).portEdge (original originalAtom).topFirst := by
      rw [← tops.1]
      exact edgeDecoder_ne_other data wellFormed selection different _ edge
    have second : (generalCutOutputEdgeEquiv data wellFormed selection other edge).val ≠
        (Whole).portEdge (original originalAtom).topSecond := by
      rw [← tops.2]
      exact edgeDecoder_ne_other data wellFormed selection different _ edge
    change Function.update
        (Function.update state.1 ((Whole).portEdge (original originalAtom).topFirst) output.1.1)
        ((Whole).portEdge (original originalAtom).topSecond) output.1.2
        (generalCutOutputEdgeEquiv data wellFormed selection other edge).val = _
    simp only [Function.update_apply, first, second, ite_false]
    rfl
  · funext otherAtom
    have differentAtom := atomDecoder_ne_other data wellFormed selection different atom otherAtom
    change Function.update state.2 originalAtom output.2
        (generalCutOutputAtomEquiv data wellFormed selection other otherAtom).val =
      state.2 (generalCutOutputAtomEquiv data wellFormed selection other otherAtom).val
    exact Function.update_of_ne differentAtom _ _

/-- The genuine local contact output measures coincide under the exact
ordered phase and atom-kind readers, before their state-update maps. -/
theorem generalCutOutput_rawAtomPhaseTimeKernel (side : Bool)
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (atom : (Out side).Atom) (epsilon : ℝ) (state : State Whole) :
    (original (generalCutOutputAtomEquiv data wellFormed selection side atom).val).definition73RawAtomPhaseTimeKernel epsilon state =
      (generalCutOutputBranchPresentationFamily data wellFormed selection side original atom).definition73RawAtomPhaseTimeKernel epsilon
          (generalCutOutputState data wellFormed selection side state) := by
  rw [definition73RawAtomPhaseTimeKernel_apply, definition73RawAtomPhaseTimeKernel_apply,
    generalCutOutput_atomKind,
    (generalCutOutput_phasePairs data wellFormed selection side original state atom).1]

/-- Full joint transition law in active/inactive order. The actual contact
mass stays in the active factor; only the unchanged-coordinate kernel is Dirac. -/
theorem generalCutOutput_rawAtomStateKernel_joint {side other : Bool}
    (different : side ≠ other)
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (atom : (Out side).Atom) (epsilon : ℝ) (state : State Whole) :
    ((original (generalCutOutputAtomEquiv data wellFormed selection side atom).val).definition73RawAtomStateKernel epsilon state).map
        (fun next => (generalCutOutputState data wellFormed selection side next,
          generalCutOutputState data wellFormed selection other next)) =
      ((generalCutOutputBranchPresentationFamily data wellFormed selection side original atom).definition73RawAtomStateKernel epsilon
          (generalCutOutputState data wellFormed selection side state)).prod
            (Measure.dirac (generalCutOutputState data wellFormed selection other state)) := by
  let source := original (generalCutOutputAtomEquiv data wellFormed selection side atom).val
  let target := generalCutOutputBranchPresentationFamily data wellFormed selection side original atom
  letI := target.isSFiniteKernel_definition73RawAtomStateKernel (d := d) epsilon
  have jointMeasurable : Measurable (fun next : State Whole =>
      (generalCutOutputState data wellFormed selection side next,
        generalCutOutputState data wellFormed selection other next)) :=
    (measurable_generalCutOutputState data wellFormed selection side).prodMk
      (measurable_generalCutOutputState data wellFormed selection other)
  have sourceUpdate : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      source.updateAllEdgePhaseTimeState state output) :=
    source.measurable_updateAllEdgePhaseTimeState.comp (measurable_const.prodMk measurable_id)
  have targetUpdate : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      target.updateAllEdgePhaseTimeState
        (generalCutOutputState data wellFormed selection side state) output) :=
    target.measurable_updateAllEdgePhaseTimeState.comp (measurable_const.prodMk measurable_id)
  rw [definition73RawAtomStateKernel_apply, Measure.map_map jointMeasurable sourceUpdate,
    Measure.prod_dirac, definition73RawAtomStateKernel_apply,
    Measure.map_map measurable_prodMk_right targetUpdate,
    generalCutOutput_rawAtomPhaseTimeKernel data wellFormed selection side original atom epsilon state]
  congr 1
  funext output
  exact Prod.ext
    (generalCutOutputState_update_active data wellFormed selection side original atom state output)
    (generalCutOutputState_update_inactive data wellFormed selection different original atom state output)

/-- An actual free-side atom updates the free component, with the fixed
component retained as the second joint coordinate at its original state. -/
theorem generalCutOutput_freeAtomStateKernel_joint
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (atom : (Out true).Atom) (epsilon : ℝ) (state : State Whole) :
    ((original (generalCutOutputAtomEquiv data wellFormed selection true atom).val).definition73RawAtomStateKernel epsilon state).map
        (fun next => (generalCutOutputState data wellFormed selection true next,
          generalCutOutputState data wellFormed selection false next)) =
      ((generalCutOutputBranchPresentationFamily data wellFormed selection true original atom).definition73RawAtomStateKernel epsilon
          (generalCutOutputState data wellFormed selection true state)).prod
            (Measure.dirac (generalCutOutputState data wellFormed selection false state)) :=
  generalCutOutput_rawAtomStateKernel_joint data wellFormed selection
    (side := true) (other := false) (by decide) original atom epsilon state

/-- An actual fixed-side atom updates the fixed component. The displayed
joint carrier is STILL free first, fixed second, matching the eventual
ordered operator carrier without changing the atom's genuine contact mass. -/
theorem generalCutOutput_fixedAtomStateKernel_joint
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (atom : (Out false).Atom) (epsilon : ℝ) (state : State Whole) :
    ((original (generalCutOutputAtomEquiv data wellFormed selection false atom).val).definition73RawAtomStateKernel epsilon state).map
        (fun next => (generalCutOutputState data wellFormed selection true next,
          generalCutOutputState data wellFormed selection false next)) =
      (Measure.dirac (generalCutOutputState data wellFormed selection true state)).prod
        ((generalCutOutputBranchPresentationFamily data wellFormed selection false original atom).definition73RawAtomStateKernel epsilon
            (generalCutOutputState data wellFormed selection false state)) := by
  letI := (generalCutOutputBranchPresentationFamily data wellFormed selection false original atom).isSFiniteKernel_definition73RawAtomStateKernel (d := d) epsilon
  have joint := generalCutOutput_rawAtomStateKernel_joint data wellFormed selection
    (side := false) (other := true) (by decide) original atom epsilon state
  have swapped := congrArg (fun measure : Measure ((State (Out false)) × (State (Out true))) =>
    measure.map Prod.swap) joint
  rw [Measure.map_map measurable_swap
    ((measurable_generalCutOutputState data wellFormed selection false).prodMk
      (measurable_generalCutOutputState data wellFormed selection true)), Measure.prod_swap] at swapped
  exact swapped

end

end Boltzmann.Molecule.GeneralCutOutputAtomKernel
