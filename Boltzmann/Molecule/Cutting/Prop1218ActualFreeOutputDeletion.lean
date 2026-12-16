module

public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputState
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectedCutDeletion

/-!
# Later deletions on the actual standalone free output

The selected raw cut's deletion law passes through the complete-component
restriction. Deleting selected atoms from this same standalone output
preserves the source fixed-port predicate and degree after that deletion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents OvSegment.GeneralCutLinePath

/-- A segment in the same actual free output remains intact after a
selected deletion exactly when the corresponding source segment does. -/
theorem p1218_actual_free_output_segmentIntact_sdiff_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    ∀ p : F.incidence.Port,
      F.incidence.SegmentIntact (Finset.univ.filter (fun a => (atoms a).val ∉ D))
          (F.incidence.portEdge p) ↔
        data.incidence.SegmentIntact (Finset.univ \ D)
          (data.incidence.portEdge (ports p).val) := by
  classical
  intro F atoms ports p
  have state : (Finset.univ.filter (fun a : F.incidence.Atom => (atoms a).val ∉ D)) =
      Finset.univ.filter (fun a => (atoms a).val ∈ A \ D) := by
    ext a
    have selected : (atoms a).val ∈ A := of_decide_eq_true (atoms a).property
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected, true_and]
  rw [state, p1218_actual_output_state_segmentIntact data wf A (A \ D) true]
  exact p1218_selectedCut_segmentIntact_sdiff_iff wf.linePathWellFormed wf.parentAcyclic
    A D inside (of_decide_eq_true (ports p).property)

/-- Later deletions on the actual free output have exactly the source
fixed predicate under its literal port decoder. -/
theorem p1218_actual_free_output_fixed_sdiff_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    ∀ p : F.incidence.Port,
      F.incidence.portForm (Finset.univ.filter (fun a => (atoms a).val ∉ D)) p =
          .nonemptyEnd .fixed ↔
        data.incidence.portForm (Finset.univ \ D) (ports p).val = .nonemptyEnd .fixed := by
  classical
  intro F atoms ports p
  have state : (Finset.univ.filter (fun a : F.incidence.Atom => (atoms a).val ∉ D)) =
      Finset.univ.filter (fun a => (atoms a).val ∈ A \ D) := by
    ext a
    have selected : (atoms a).val ∈ A := of_decide_eq_true (atoms a).property
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected, true_and]
  rw [state, p1218_actual_output_state_portForm data wf A (A \ D) true]
  exact p1218_selectedCut_fixed_sdiff_iff wf.linePathWellFormed wf.parentAcyclic
    A D inside (of_decide_eq_true (ports p).property)

/-- A later state of the same free output has the source degree after
the corresponding deletion; no fresh output or execution is substituted. -/
theorem p1218_actual_free_output_degree_sdiff
    (data : MoleculeData) (wf : data.WellFormed)
    (A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    ∀ a : F.incidence.Atom,
      F.incidence.degreeIn (Finset.univ.filter (fun b => (atoms b).val ∉ D)) a =
        data.incidence.degreeIn (Finset.univ \ D) (atoms a).val := by
  classical
  intro F atoms a
  let N := generalCutIncidence wf.linePathWellFormed wf.parentAcyclic A
  have state : (Finset.univ.filter (fun b : F.incidence.Atom => (atoms b).val ∉ D)) =
      Finset.univ.filter (fun b => (atoms b).val ∈ A \ D) := by
    ext b
    have selected : (atoms b).val ∈ A := of_decide_eq_true (atoms b).property
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected, true_and]
  rw [state, p1218_actual_output_state_degree data wf A (A \ D) true]
  change N.degreeIn (A \ D) (atoms a).val =
    data.incidence.degreeIn (Finset.univ \ D) (atoms a).val
  apply congrArg Finset.card
  apply Finset.ext
  intro p
  refine (N.mem_nonFixedPortsIn _ _ _).trans ?_
  refine Iff.trans ?_ (data.incidence.mem_nonFixedPortsIn _ _ _).symm
  change (data.incidence.portAtom p = (atoms a).val ∧
      N.portForm (A \ D) p ≠ .nonemptyEnd .fixed) ↔
    (data.incidence.portAtom p = (atoms a).val ∧
      data.incidence.portForm (Finset.univ \ D) p ≠ .nonemptyEnd .fixed)
  refine and_congr_right fun owner => ?_
  exact not_congr (p1218_selectedCut_fixed_sdiff_iff
    wf.linePathWellFormed wf.parentAcyclic A D inside
    (owner ▸ of_decide_eq_true (atoms a).property))

end Boltzmann.Molecule.RawIncidence
