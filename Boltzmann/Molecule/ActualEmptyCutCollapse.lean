module

public import Boltzmann.Molecule.ActualNormalCNativeState
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration

/-!
# Genuine empty index blocks in actual fixed-child refinements

Absence of empty-end edges descends through either actual cut output.
For a well-formed zero-atom molecule with this property, true edge arity
forces the entire edge carrier to be empty. Only then does the existing
retained-top law reduce to unit Dirac on its unique raw state.

The final applications use the actual co-singleton fixed child's proved
no-empty geometry. Original empty-edge spectators remain in its parent's
free output: no isolated empty-end phase volume is normalized here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyCutCollapse

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open RawIncidence.OvSegment.GeneralCutLayers
open RetainedFixedTopDisintegration RegularJointBackwardAssembly
open BackwardPrefixJoint BackwardPrefixBase
open scoped ENNReal ProbabilityTheory

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)

/-- The actual cut creates no empty edge, on either allocated side. -/
theorem generalCutOutput_noEmpty
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (edge : (generalCutOutputData data wf selection side).incidence.Edge) :
    (generalCutOutputData data wf selection side).incidence.edgeForm edge ≠ .emptyEnd := by
  intro empty
  let whole := generalCutOutputEdgeEquiv data wf selection side edge
  have wholeEmpty : (generalCutData data wf selection).incidence.edgeForm whole.val =
      .emptyEnd :=
    (generalCutOutputEdgeEquiv_edgeForm data wf selection side edge).trans empty
  obtain ⟨original, originalEmpty, _⟩ := generalCut_emptyEnd_inherited
    wf.linePathWellFormed wf.parentAcyclic selection whole.val wholeEmpty
  exact noEmpty original originalEmpty

private theorem isEmpty_atoms_of_zero (zero : data.incidence.atomCount = 0) :
    IsEmpty data.incidence.Atom := by
  refine ⟨fun atom => ?_⟩
  have bounded := atom.val.isLt
  omega

include wf in
/-- Zero atoms alone do not suffice: true port arities plus exclusion of
empty ends force every alleged edge to supply an impossible atom. -/
theorem isEmpty_edges_of_zero_atoms_noEmpty
    (zero : data.incidence.atomCount = 0)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) :
    IsEmpty data.incidence.Edge := by
  letI := isEmpty_atoms_of_zero data zero
  refine ⟨fun edge => ?_⟩
  have ports : (data.incidence.portsOfEdge edge).Nonempty := by
    apply Finset.card_pos.mp
    cases form : data.incidence.edgeForm edge with
    | bond =>
        rw [wf.bondsHaveTwoPorts edge form]
        exact Nat.zero_lt_succ 1
    | nonemptyEnd status =>
        rw [wf.nonemptyEndsHaveOnePort edge status form]
        exact Nat.zero_lt_one
    | emptyEnd => exact False.elim (noEmpty edge form)
  obtain ⟨port, _⟩ := ports
  exact isEmptyElim (data.incidence.portAtom port)

include wf in
theorem edgeCount_eq_zero_of_zero_atoms_noEmpty
    (zero : data.incidence.atomCount = 0)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) :
    data.incidence.edgeCount = 0 := by
  letI := isEmpty_edges_of_zero_atoms_noEmpty data wf zero noEmpty
  simpa only [Identity.card] using (Fintype.card_eq_zero (α := data.incidence.Edge))

private theorem isMarkov_backwardPrefix_of_zero {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount) (zero : count = 0) :
    IsMarkovKernel (backwardPrefixKernel (d := d)
      schedule path presentations epsilon count bound) := by
  subst count
  rw [backwardPrefixKernel_zero]
  exact isMarkovKernel_backwardPrefixZero path

/-- Native unit Dirac is derived ONLY for a genuinely empty index block.
Every supplied fixed tuple and every candidate raw state are its unique
points; dimension and epsilon remain unrestricted. -/
theorem retainedFixedTopKernel_eq_dirac_of_zero_atoms_noEmpty
    (zero : data.incidence.atomCount = 0)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (d : ℕ) (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    retainedFixedTopKernel schedule wf.linePathWellFormed presentations epsilon fixed =
      Measure.dirac state := by
  letI := isEmpty_atoms_of_zero data zero
  letI := isEmpty_edges_of_zero_atoms_noEmpty data wf zero noEmpty
  letI : IsEmpty data.incidence.Line :=
    ⟨fun line => isEmptyElim (wf.linePathWellFormed.lineEnds.topEndOf line).val⟩
  letI : IsEmpty (ComplementTopLine wf.linePathWellFormed) := inferInstance
  letI : IsProbabilityMeasure
      (volume : Measure (ComplementTopPhase d wf.linePathWellFormed)) := by
    rw [Measure.volume_pi_eq_dirac]
    infer_instance
  letI := isMarkov_backwardPrefix_of_zero (d := d) schedule wf.linePathWellFormed
    presentations epsilon data.incidence.atomCount le_rfl zero
  letI : IsMarkovKernel (backwardRegularStateKernel (d := d)
      schedule wf.linePathWellFormed presentations epsilon) := by
    unfold backwardRegularStateKernel
    exact Kernel.IsMarkovKernel.map _
      (terminalStateMeasurableEquiv schedule wf.linePathWellFormed presentations).measurable
  letI : IsMarkovKernel (retainedFixedTopKernel (d := d)
      schedule wf.linePathWellFormed presentations epsilon) := by
    unfold retainedFixedTopKernel
    infer_instance
  let mu := retainedFixedTopKernel (d := d)
    schedule wf.linePathWellFormed presentations epsilon fixed
  change mu = Measure.dirac state
  calc
    mu = mu.map (fun point => point) := Measure.map_id.symm
    _ = mu.map (fun _ => state) := by
      apply Measure.map_congr
      apply Filter.Eventually.of_forall
      intro point
      exact Prod.ext (funext fun edge => isEmptyElim edge)
        (funext fun atom => isEmptyElim atom)
    _ = Measure.dirac state := by
      rw [Measure.map_const, measure_univ, one_smul]

private theorem free_empty_atomCount :
    (generalCutOutputData data wf ∅ true).incidence.atomCount = 0 := by
  letI : IsEmpty (generalCutOutputData data wf ∅ true).incidence.Atom := by
    refine ⟨fun atom => ?_⟩
    have impossible := (generalCutOutputAtomEquiv data wf ∅ true atom).property
    simp at impossible
  simpa only [Identity.card] using
    (Fintype.card_eq_zero (α := (generalCutOutputData data wf ∅ true).incidence.Atom))

private theorem fixed_total_atomCount :
    (generalCutOutputData data wf Finset.univ false).incidence.atomCount = 0 := by
  letI : IsEmpty (generalCutOutputData data wf Finset.univ false).incidence.Atom := by
    refine ⟨fun atom => ?_⟩
    have impossible :=
      (generalCutOutputAtomEquiv data wf Finset.univ false atom).property
    simp at impossible
  simpa only [Identity.card] using
    (Fintype.card_eq_zero
      (α := (generalCutOutputData data wf Finset.univ false).incidence.Atom))

variable (source : MoleculeData) (sourceWF : source.WellFormed)
  (site : source.incidence.Atom)

local notation "B" => generalCutOutputData source sourceWF (Finset.univ.erase site) false
local notation "bWF" =>
  generalCutOutputData_wellFormed source sourceWF (Finset.univ.erase site) false
local notation "EmptyFree" => generalCutOutputData (B) (bWF) ∅ true
local notation "EmptyFixed" => generalCutOutputData (B) (bWF) Finset.univ false

/-- The empty-selection FREE child of the actual co-singleton fixed child
is a true unit index block. No no-empty or mass premise is supplied. -/
theorem actualFixed_empty_free_retainedTop_eq_dirac
    (d : ℕ) (schedule : (EmptyFree).incidence.Definition73AtomLinearization)
    (presentations : (EmptyFree).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : FixedTopPhase d (EmptyFree).incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d (EmptyFree).incidence) :
    retainedFixedTopKernel schedule
        (generalCutOutputData_wellFormed (B) (bWF) ∅ true).linePathWellFormed
        presentations epsilon fixed = Measure.dirac state := by
  exact retainedFixedTopKernel_eq_dirac_of_zero_atoms_noEmpty
    (EmptyFree) (generalCutOutputData_wellFormed (B) (bWF) ∅ true)
    (free_empty_atomCount (B) (bWF))
    (generalCutOutput_noEmpty (B) (bWF)
      (ActualNormalCNativeState.fixed_noEmpty source sourceWF site) ∅ true)
    d schedule presentations epsilon fixed state

/-- The total-selection FIXED child is likewise genuinely coordinate-free.
Original isolated empty edges are in the parent's FREE output, not here. -/
theorem actualFixed_total_fixed_retainedTop_eq_dirac
    (d : ℕ) (schedule : (EmptyFixed).incidence.Definition73AtomLinearization)
    (presentations : (EmptyFixed).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : FixedTopPhase d (EmptyFixed).incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d (EmptyFixed).incidence) :
    retainedFixedTopKernel schedule
        (generalCutOutputData_wellFormed (B) (bWF) Finset.univ false).linePathWellFormed
        presentations epsilon fixed = Measure.dirac state := by
  exact retainedFixedTopKernel_eq_dirac_of_zero_atoms_noEmpty
    (EmptyFixed) (generalCutOutputData_wellFormed (B) (bWF) Finset.univ false)
    (fixed_total_atomCount (B) (bWF))
    (generalCutOutput_noEmpty (B) (bWF)
      (ActualNormalCNativeState.fixed_noEmpty source sourceWF site) Finset.univ false)
    d schedule presentations epsilon fixed state

end

end Boltzmann.Molecule.ActualEmptyCutCollapse
