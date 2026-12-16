module

public import Boltzmann.Molecule.Cutting.Proposition1210ActualComponentAssignment
public import Boltzmann.Molecule.Cutting.Proposition1211
public import Boltzmann.Molecule.Cutting.ToyCutOutputGraph
public import Boltzmann.Molecule.Cutting.ToyUp
public import Boltzmann.Molecule.Cutting.Section15LocalFreeFullness

/-!
# The actual marked-union free cut and its legal UP run

`p1211MarkedUnion` is an atom subset of the source molecule, not itself a
`RawIncidence`.  The free side of `MoleculeData.toyCutOutput` is the actual
cut incidence.  This file constructs that side, its decoded upper/lower atom
sets, and a complete indexed `p1210Run` chosen by UP termination.  Its
component number is exactly the original induced component number of `Y`.

The original forest and no-down-parent hypotheses are supplied by the
existing Proposition 12.11 thin-layer lemmas.  The no-down-parent clause is
transported here.  Transport of the multigraph forest and cyclic-component
count remains separate: a simple-graph isomorphism alone does not preserve
the bond multiplicities in `recollisionNumber`.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

/-- A list-recorded legal UP run has a numbered realization with the same
start, final state and *every actual step*.  This is the missing conversion
from the termination theorem to the run type used by Proposition 12.10. -/
theorem ToyUpRun.exists_p1210_indexed {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)}
    (h : M.ToyUpRun st steps fin) :
    ∃ (length : ℕ) (state : ℕ → UpState M)
      (piece : ℕ → Finset M.Atom),
      state 0 = st ∧ state length = fin ∧
        ∀ i, i < length → M.UpStep (state i) (piece i) (state (i + 1)) := by
  induction h with
  | nil st =>
      refine ⟨0, fun _ => st, fun _ => ∅, rfl, rfl, ?_⟩
      intro i hi
      omega
  | @cons st st' fin A steps hstep _ ih =>
      obtain ⟨length, state, piece, hstart, hend, hsteps⟩ := ih
      let state' : ℕ → UpState M := fun
        | 0 => st
        | i + 1 => state i
      let piece' : ℕ → Finset M.Atom := fun
        | 0 => A
        | i + 1 => piece i
      refine ⟨length + 1, state', piece', rfl, ?_, ?_⟩
      · change state length = fin
        exact hend
      · intro i hi
        cases i with
        | zero =>
            change M.UpStep st A (state 0)
            rw [hstart]
            exact hstep
        | succ j =>
            change M.UpStep (state j) (piece j) (state (j + 1))
            exact hsteps j (by omega)

/-- A complete `p1210Run` is produced from Definition 11.10's actual legal
termination proof.  No run or final-state condition is assumed. -/
theorem p1210_exists_complete_run (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) :
    ∃ R : M.p1210Run, R.finalState.remaining = ∅ := by
  obtain ⟨steps, fin, hrun, hfin⟩ := M.toyUp_exists_complete_run hacyclic
  obtain ⟨length, state, piece, hstart, hend, hsteps⟩ :=
    hrun.exists_p1210_indexed
  let R : M.p1210Run := {
    length := length
    state := state
    piece := piece
    start := hstart
    isStep := hsteps
  }
  refine ⟨R, ?_⟩
  change (state length).remaining = ∅
  rw [hend]
  exact hfin

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The *actual* standalone free output obtained by cutting Proposition
12.11's whole marked union `Y` from the well-formed source. -/
abbrev p1211MarkedFreeOutput (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) {J : Type*}
    (X : J → Finset data.incidence.Atom) : MoleculeData :=
  data.toyCutOutput wf (data.incidence.p1211MarkedUnion A X) true

/-- Pull a set of original atoms into the genuine marked free output through
its original-atom decoder. -/
def p1211MarkedCutLift (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) {J : Type*}
    (X : J → Finset data.incidence.Atom)
    (S : Finset data.incidence.Atom) :
    Finset (data.p1211MarkedFreeOutput wf A X).incidence.Atom :=
  Finset.univ.filter fun a =>
    (data.toyCutOutputAtoms wf (data.incidence.p1211MarkedUnion A X) true a).1 ∈ S

@[simp] theorem mem_p1211MarkedCutLift (data : MoleculeData)
    (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {J : Type*} (X : J → Finset data.incidence.Atom)
    (S : Finset data.incidence.Atom)
    (a : (data.p1211MarkedFreeOutput wf A X).incidence.Atom) :
    a ∈ data.p1211MarkedCutLift wf A X S ↔
      (data.toyCutOutputAtoms wf (data.incidence.p1211MarkedUnion A X) true a).1 ∈ S := by
  simp [p1211MarkedCutLift]

/-- The true output side contains precisely the marked atoms, including
isolated ones; its full native certificate is the existing cut theorem. -/
theorem p1211MarkedFreeOutput_wellFormed (data : MoleculeData)
    (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {J : Type*} (X : J → Finset data.incidence.Atom) :
    (data.p1211MarkedFreeOutput wf A X).WellFormed :=
  data.toyCutOutput_wellFormed wf (data.incidence.p1211MarkedUnion A X) true

/-- The exact original-port condition for the marked free output to be full.
It is local to `Y`; the source may have fixed ends outside the cut. -/
theorem p1211MarkedFreeOutput_full_of_noFixed (data : MoleculeData)
    (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) {J : Type*}
    (X : J → Finset data.incidence.Atom)
    (noFixed : ∀ p : data.incidence.Port,
      data.incidence.portAtom p ∈ data.incidence.p1211MarkedUnion A X →
        data.incidence.edgeForm (data.incidence.portEdge p) ≠
          .nonemptyEnd .fixed) :
    (data.p1211MarkedFreeOutput wf A X).incidence.IsFull := by
  exact (data.section15FreeOutput_full_iff wf
    (data.incidence.p1211MarkedUnion A X)).mpr noFixed

/-- Global source fullness is one sufficient original condition for the
local marked-output criterion. -/
theorem p1211MarkedFreeOutput_full (data : MoleculeData)
    (wf : data.WellFormed) (full : data.incidence.IsFull)
    (A : Finset data.incidence.Atom) {J : Type*}
    (X : J → Finset data.incidence.Atom) :
    (data.p1211MarkedFreeOutput wf A X).incidence.IsFull := by
  apply data.p1211MarkedFreeOutput_full_of_noFixed wf A X
  intro p _
  exact data.incidence.isFull_iff_no_fixedEnd.mp full _

/-- Every native free-output atom decodes into the original `Y`. -/
theorem p1211MarkedFreeOutput_atom_mem (data : MoleculeData)
    (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {J : Type*} (X : J → Finset data.incidence.Atom)
    (a : (data.p1211MarkedFreeOutput wf A X).incidence.Atom) :
    (data.toyCutOutputAtoms wf (data.incidence.p1211MarkedUnion A X) true a).1 ∈
      data.incidence.p1211MarkedUnion A X := by
  exact (decide_eq_true_iff).mp
    (data.toyCutOutputAtoms wf (data.incidence.p1211MarkedUnion A X) true a).2

/-- A source partition of `Y` covers the complete native free-output atom
carrier after transporting both sides through the actual atom decoder. -/
theorem p1211MarkedCutLift_cover (data : MoleculeData)
    (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {J : Type*} (X : J → Finset data.incidence.Atom)
    (U D : Finset data.incidence.Atom)
    (cover : data.incidence.p1211MarkedUnion A X = U ∪ D) :
    data.p1211MarkedCutLift wf A X U ∪
        data.p1211MarkedCutLift wf A X D =
      (data.p1211MarkedFreeOutput wf A X).incidence.atomFinset := by
  classical
  ext a
  constructor
  · intro _
    exact (data.p1211MarkedFreeOutput wf A X).incidence.mem_atomFinset a
  · intro _
    have hY := data.p1211MarkedFreeOutput_atom_mem wf A X a
    have included : data.incidence.p1211MarkedUnion A X ⊆ U ∪ D := by rw [cover]
    rcases Finset.mem_union.mp (included hY) with hU | hD
    · exact Finset.mem_union.mpr
        (Or.inl ((data.mem_p1211MarkedCutLift wf A X U a).mpr hU))
    · exact Finset.mem_union.mpr
        (Or.inr ((data.mem_p1211MarkedCutLift wf A X D a).mpr hD))

/-- Disjoint source sides remain disjoint under the injective output-atom
decoder. -/
theorem p1211MarkedCutLift_disjoint (data : MoleculeData)
    (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {J : Type*} (X : J → Finset data.incidence.Atom)
    (U D : Finset data.incidence.Atom) (disjoint : Disjoint U D) :
    Disjoint (data.p1211MarkedCutLift wf A X U)
      (data.p1211MarkedCutLift wf A X D) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact (Finset.disjoint_left.mp disjoint
    ((data.mem_p1211MarkedCutLift wf A X U a).mp ha))
      ((data.mem_p1211MarkedCutLift wf A X D a).mp hb)

/-- Actual output parenthood is the original parenthood of the decoded
atoms.  Thus the printed no-down-parent condition survives the free cut. -/
theorem p1211MarkedCutLift_no_down_parent (data : MoleculeData)
    (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {J : Type*} (X : J → Finset data.incidence.Atom)
    (U D : Finset data.incidence.Atom)
    (noParent : ∀ a ∈ D, ∀ b ∈ U, ¬ data.incidence.Parent a b) :
    ∀ a ∈ data.p1211MarkedCutLift wf A X D,
      ∀ b ∈ data.p1211MarkedCutLift wf A X U,
        ¬ (data.p1211MarkedFreeOutput wf A X).incidence.Parent a b := by
  intro a ha b hb parent
  exact noParent _ ((data.mem_p1211MarkedCutLift wf A X D a).mp ha)
    _ ((data.mem_p1211MarkedCutLift wf A X U b).mp hb)
    ((data.toyCutOutput_parent wf (data.incidence.p1211MarkedUnion A X) true a b).mp
      parent)

/-- The native free output's *whole* component count is exactly the
original induced component count of `Y`, as required by (12.21). -/
theorem p1211MarkedFreeOutput_componentNumber (data : MoleculeData)
    (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {J : Type*} (X : J → Finset data.incidence.Atom) :
    (data.p1211MarkedFreeOutput wf A X).incidence.bondComponentNumber
        (data.p1211MarkedFreeOutput wf A X).incidence.atomFinset =
      data.incidence.bondComponentNumber (data.incidence.p1211MarkedUnion A X) := by
  classical
  let Y := data.incidence.p1211MarkedUnion A X
  have selected : (Finset.univ.filter fun a : data.incidence.Atom =>
      decide (a ∈ Y) = true) = Y := by
    ext a
    simp
  have h := data.toyCutOutput_bondComponentNumber wf Y true
  simpa only [p1211MarkedFreeOutput, RawIncidence.atomFinset, selected]
    using h

/-- A complete legitimate UP run is available on the actual marked free
output from its derived acyclicity.  The execution starts from the whole
native output and ends with no atoms left. -/
theorem p1211MarkedFreeOutput_exists_complete_up (data : MoleculeData)
    (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {J : Type*} (X : J → Finset data.incidence.Atom) :
    ∃ R : (data.p1211MarkedFreeOutput wf A X).incidence.p1210Run,
      R.finalState.remaining = ∅ :=
  (data.p1211MarkedFreeOutput wf A X).incidence.p1210_exists_complete_run
    (data.p1211MarkedFreeOutput_wellFormed wf A X).parentAcyclic

/-- The actual Proposition 12.11 thin-layer data produces the native
free-cut incidence, the real upper/lower partition, the inherited parent
exclusion, the exact whole-component count and a complete legal UP run.
The first conjunct records the already proved *source* forest.  Its
multigraph transport to the cut incidence remains to be established. -/
theorem p1211MarkedFreeOutput_actual_thin_split
    (data : MoleculeData) (wf : data.WellFormed)
    (Rf : data.layers.Refinement) (gamma : ℕ)
    (hwf : Rf.WellFormed wf.bondOrientation gamma)
    (hmono : data.layers.ParentLayersMonotone)
    (A : Finset data.incidence.Atom) {J : Type*}
    (X : J → Finset data.incidence.Atom)
    (zetaBot zeta zetaPlus : ThinLayer data.layers.bounds)
    (hsplit : A =
      Rf.atomsAtThin zetaPlus ∪ Rf.atomsThinIcc zetaBot zeta)
    (hlt : zeta.Lt zetaPlus)
    (noFixedY : ∀ p : data.incidence.Port,
      data.incidence.portAtom p ∈ data.incidence.p1211MarkedUnion A X →
        data.incidence.edgeForm (data.incidence.portEdge p) ≠
          .nonemptyEnd .fixed) :
    let Y := data.incidence.p1211MarkedUnion A X
    let U := Y ∩ Rf.atomsAtThin zetaPlus
    let D := Y ∩ Rf.atomsThinIcc zetaBot zeta
    let F := (data.p1211MarkedFreeOutput wf A X).incidence
    let up := data.p1211MarkedCutLift wf A X U
    let down := data.p1211MarkedCutLift wf A X D
    data.incidence.IsForestIn wf.bondOrientation U ∧
      F.IsFull ∧ up ∪ down = F.atomFinset ∧ Disjoint up down ∧
        (∀ a ∈ down, ∀ b ∈ up, ¬ F.Parent a b) ∧
        F.bondComponentNumber F.atomFinset = data.incidence.bondComponentNumber Y ∧
        ∃ R : F.p1210Run, R.finalState.remaining = ∅ := by
  let M := data.incidence
  let Y := M.p1211MarkedUnion A X
  let U := Y ∩ Rf.atomsAtThin zetaPlus
  let D := Y ∩ Rf.atomsThinIcc zetaBot zeta
  have forestSource : M.IsForestIn wf.bondOrientation U :=
    M.p1211_yUp_isForest Rf wf.bondOrientation gamma hwf Y zetaPlus
  have coverSource : Y = U ∪ D :=
    M.p1211_markedUnion_split Rf A X zetaBot zeta zetaPlus hsplit
  have disjointSource : Disjoint U D := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have haThin := ((Rf.mem_atomsAtThin zetaPlus a).mp (Finset.mem_inter.mp ha).2).2
    have hbLe := ((Rf.mem_atomsThinIcc zetaBot zeta a).mp (Finset.mem_inter.mp hb).2).2.2
    rw [haThin] at hbLe
    exact ((ThinLayer.not_lt_iff_le zeta zetaPlus).mpr hbLe) hlt
  have noParentSource : ∀ a ∈ D, ∀ b ∈ U, ¬ M.Parent a b :=
    M.p1211_yDown_not_parent_yUp Rf wf.bondOrientation gamma hwf hmono
      Y zetaBot zeta zetaPlus hlt
  dsimp only
  refine ⟨forestSource,
    data.p1211MarkedFreeOutput_full_of_noFixed wf A X noFixedY,
    data.p1211MarkedCutLift_cover wf A X U D coverSource,
    data.p1211MarkedCutLift_disjoint wf A X U D disjointSource,
    data.p1211MarkedCutLift_no_down_parent wf A X U D noParentSource,
    data.p1211MarkedFreeOutput_componentNumber wf A X,
    data.p1211MarkedFreeOutput_exists_complete_up wf A X⟩

end
end Boltzmann.Molecule.MoleculeData
