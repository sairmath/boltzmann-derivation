module

public import Boltzmann.Molecule.Cutting.Prop1215ActualThinBandGeometry
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedFullComponents
public import Boltzmann.Molecule.ActualGeneralFreeFullness

/-!
# Literal thin names on the actual free band

Use the actual output's physical layers and read its index through the
canonical atom decoder. A native parent edge, including a joined edge,
decodes to a genuine original parent path, so the thin order is preserved.
On the free closed-band output this gives a full native molecule whose
entire atom carrier is precisely its own closed thin interval.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Thin indices on an already constructed output, with its actual
physical layers and no further deletion. -/
noncomputable def q1215_actual_output_thin_refinement
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (side : Bool) (R : data.layers.Refinement) :
    (generalCutOutputData data wf A side).layers.Refinement where
  deleted := ∅
  index := fun a => R.index (generalCutOutputAtomEquiv data wf A side a).val

/-- The physical thin-layer name is exactly the decoded original name. -/
theorem q1215_actual_output_thin_reader
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (side : Bool) (R : data.layers.Refinement)
    (a : (generalCutOutputData data wf A side).incidence.Atom) :
    (q1215_actual_output_thin_refinement data wf A side R).thinLayer a =
      R.thinLayer (generalCutOutputAtomEquiv data wf A side a).val := by
  rfl

/-- Every actual thin fiber reads the original fiber through the same
literal atom map; the source has already undergone its deletions. -/
theorem q1215_actual_output_thin_fiber
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (side : Bool) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (zeta : ThinLayer data.layers.bounds)
    (a : (generalCutOutputData data wf A side).incidence.Atom) :
    a ∈ (q1215_actual_output_thin_refinement data wf A side R).atomsAtThin zeta ↔
      (generalCutOutputAtomEquiv data wf A side a).val ∈ R.atomsAtThin zeta := by
  simp only [LayerData.Refinement.mem_atomsAtThin, q1215_actual_output_thin_refinement,
    empty, Finset.notMem_empty, not_false_eq_true, true_and]
  rfl

/-- Joined native bonds retain the source thin order because their
literal decoders form an original nonempty parent path. -/
theorem q1215_actual_output_thin_parent_order
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (side : Bool) (R : data.layers.Refinement)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a)) :
    let output := generalCutOutputData data wf A side
    let view := q1215_actual_output_thin_refinement data wf A side R
    ∀ a b : output.incidence.Atom, output.incidence.Parent a b →
      (view.thinLayer b).Le (view.thinLayer a) := by
  intro output view a b parent
  change (R.thinLayer (generalCutOutputAtomEquiv data wf A side b).val).Le
    (R.thinLayer (generalCutOutputAtomEquiv data wf A side a).val)
  exact q1215_thin_parent_path_order data.incidence R ordered
    (p1218_actual_output_parent_original_path data wf A side a b parent)

/-- The actual free closed band is full, keeps the literal thin order,
and has its whole atom carrier in that same closed interval. -/
theorem q1215_actual_free_band_thin_source
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (R : data.layers.Refinement)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) :
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let view := q1215_actual_output_thin_refinement data wf A true R
    free.IsFull ∧ view.deleted = ∅ ∧
      (∀ a b : free.incidence.Atom, free.incidence.Parent a b →
        (view.thinLayer b).Le (view.thinLayer a)) ∧
      view.atomsThinIcc lower upper = Finset.univ := by
  intro A free view
  refine ⟨ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf A full,
    rfl, q1215_actual_output_thin_parent_order data wf A true R ordered, ?_⟩
  apply Finset.eq_univ_of_forall
  intro a
  have selected : (generalCutOutputAtomEquiv data wf A true a).val ∈ A :=
    of_decide_eq_true (generalCutOutputAtomEquiv data wf A true a).property
  have interval := (R.mem_atomsThinIcc lower upper _).mp selected
  apply (view.mem_atomsThinIcc lower upper a).mpr
  exact ⟨Finset.notMem_empty _, interval.2⟩

end Boltzmann.Molecule.RawIncidence
