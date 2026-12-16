module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePieceForms
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeTallyReplay

/-!
# Produce actual native singleton shapes from original selected pieces

The endpoint-exact general free cut retains original selected atom/port
identities. Its whole-piece degree equals the original selected-piece
degree. Original Two/Three/Four singleton shapes therefore PRODUCE the
corresponding native whole shape required by the actual component analytic
APIs. The Two proof transports the actual C fixed side and derives the
O condition from actual regularity. No all-C surrogate or target shape is
assumed. Empty edges remain in the actual output carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Degree on the whole actual free output equals the degree of the
same original selected piece at the literal retained original atom. -/
theorem q1217_actual_native_free_whole_degree
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    ∀ a : free.incidence.Atom,
      free.incidence.pieceDegree Finset.univ Finset.univ a =
        data.incidence.pieceDegree Finset.univ A (atoms a).val := by
  intro free atoms a
  rw [free.incidence.pieceDegree_eq_degreeIn
      (generalCutOutputData_wellFormed data wf A true).linePathWellFormed
      (generalCutOutputData_isRegular data wf A regular true) (Finset.mem_univ a),
    data.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
      (of_decide_eq_true (atoms a).property)]
  simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using
    p1218_actual_free_output_degree_sdiff data wf A ∅ (Finset.empty_subset _) a

/-- Original singleton shapes construct the actual native whole-output
shapes with exactly the original fixed-side convention. -/
theorem q1217_actual_native_free_singleton_shapes
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    let free := generalCutOutputData data wf A true
    (data.incidence.PieceIsTwo Finset.univ A → free.incidence.PieceIsTwo Finset.univ Finset.univ) ∧
      (data.incidence.PieceIsThree Finset.univ A → free.incidence.PieceIsThree Finset.univ Finset.univ) ∧
      (data.incidence.PieceIsFour Finset.univ A → free.incidence.PieceIsFour Finset.univ Finset.univ) := by
  intro free
  let atoms := generalCutOutputAtomEquiv data wf A true
  let ports := generalCutOutputPortEquiv data wf A true
  let nativeWf := generalCutOutputData_wellFormed data wf A true
  have nativeRegular := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨kinds, owners, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf A true
  have singleton (n : data.incidence.Atom) (one : A = {n}) :
      ∃ a : free.incidence.Atom, Finset.univ = {a} ∧ (atoms a).val = n := by
    have member : n ∈ A := by rw [one]; exact Finset.mem_singleton_self n
    let a := atoms.symm ⟨n, decide_eq_true member⟩
    have decoded : (atoms a).val = n := congrArg Subtype.val (atoms.apply_symm_apply _)
    refine ⟨a, ?_, decoded⟩
    apply Finset.ext
    intro b
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply atoms.injective
    apply Subtype.ext
    have retained := of_decide_eq_true (atoms b).property
    have retained : (atoms b).val = n := Finset.mem_singleton.mp (one ▸ retained)
    exact retained.trans decoded.symm
  have degree (a : free.incidence.Atom) := q1217_actual_native_free_whole_degree data wf regular A a
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨n, one, shape⟩
    obtain ⟨a, whole, decoded⟩ := singleton n one
    refine ⟨a, whole, ?_⟩
    have actualDegree : free.incidence.degreeIn Finset.univ a = 2 := by
      rw [← free.incidence.pieceDegree_eq_degreeIn nativeWf.linePathWellFormed nativeRegular
        (Finset.mem_univ a), degree a, decoded]
      exact shape.1
    have nativeTwo : free.incidence.PieceIsTwoAt Finset.univ {a} a := by
      apply free.incidence.pieceIsTwoAt_of_degreeIn_two nativeWf.linePathWellFormed
        nativeWf.parentAcyclic nativeRegular (Finset.mem_univ a) actualDegree
      intro isC
      have originalC : data.incidence.atomKind n = .C := by
        rw [← decoded, ← kinds]
        exact isC
      have fixed (p : free.incidence.Port) (owner : free.incidence.portAtom p = a)
          (form : free.incidence.portForm Finset.univ p = .nonemptyEnd .fixed) :
          (ports p).val ∈ data.incidence.fixedPiecePortsAt Finset.univ A n := by
        rw [data.incidence.fixedPiecePortsAt_eq wf.linePathWellFormed regular
          (by rw [one]; exact Finset.mem_singleton_self n)]
        apply (data.incidence.mem_fixedPortsIn _ _ _).mpr
        refine ⟨(owners p).trans ((congrArg (fun b => (atoms b).val) owner).trans decoded), ?_⟩
        have same := p1218_actual_free_output_fixed_sdiff_iff data wf A ∅ (Finset.empty_subset _) p
        simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] at same
        exact same.mp form
      rcases shape.2.1 originalC with top | bottom
      · exact ⟨.top, fun p owner form => (sides p).trans (top _ (fixed p owner form))⟩
      · exact ⟨.bottom, fun p owner form => (sides p).trans (bottom _ (fixed p owner form))⟩
    simpa only [← whole] using nativeTwo
  · rintro ⟨n, one, three⟩
    obtain ⟨a, whole, decoded⟩ := singleton n one
    refine ⟨a, whole, ?_⟩
    rw [degree a, decoded]
    exact three
  · rintro ⟨n, one, four⟩
    obtain ⟨a, whole, decoded⟩ := singleton n one
    refine ⟨a, whole, ?_⟩
    rw [degree a, decoded]
    exact four

end Boltzmann.HardSphere
