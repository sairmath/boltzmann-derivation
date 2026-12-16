module

public import Boltzmann.Molecule.Cutting.Section15NonprimitiveNativeGoodness

/-!
# Original-time coverage by genuinely earlier native outputs

Source: Definition 9.4(3a), Lemma 12.6, and Proposition 15.1. Every
already removed original atom is read at an actual earlier free-end or
bond port. This structural, support-independent invariant survives a
refinement that replaces an earlier A-pair by its real three/two outputs.
It does not suppose any goodness or numerical gain. The trace adapter
constructs it from the existing original-piece certificates; the initial
full state has the invariant without any earlier output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence} {d : ℕ}

/-- A removed original atom has an actual earlier nonfixed port whose
event time is copied from that same original atom at every source point. -/
def Section15NativePriorTimeCover (M : RawIncidence) (d : ℕ)
    (prior : List (ToyCutReadOutput M d)) (remaining : Finset M.Atom) : Prop :=
  ∀ q, q ∉ remaining → ∃ earlier ∈ prior, ∃ p : earlier.1.incidence.Port,
    (earlier.1.incidence.edgeForm (earlier.1.incidence.portEdge p) = .nonemptyEnd .free ∨
      earlier.1.incidence.edgeForm (earlier.1.incidence.portEdge p) = .bond) ∧
    ∀ z, (earlier.2 z).2 (earlier.1.incidence.portAtom p) = z.2 q

theorem section15_native_prior_time_cover_initial (M : RawIncidence) (d : ℕ) :
    M.Section15NativePriorTimeCover d [] Finset.univ := by
  intro q absent
  exact (absent (Finset.mem_univ q)).elim

theorem Section15NativePriorTimeCover.mono
    {prior extended : List (ToyCutReadOutput M d)} {S : Finset M.Atom}
    (cover : M.Section15NativePriorTimeCover d prior S)
    (includes : ∀ output ∈ prior, output ∈ extended) :
    M.Section15NativePriorTimeCover d extended S := by
  intro q absent
  obtain ⟨earlier, member, port, form, reads⟩ := cover q absent
  exact ⟨earlier, includes earlier member, port, form, reads⟩

/-- Append real emitted outputs. New witnesses are needed only for atoms
removed by this cut, not for any retained original atom. -/
theorem Section15NativePriorTimeCover.append
    {prior emitted : List (ToyCutReadOutput M d)} {S A : Finset M.Atom}
    (cover : M.Section15NativePriorTimeCover d prior S)
    (new : ∀ q ∈ A, ∃ output ∈ emitted, ∃ p : output.1.incidence.Port,
      (output.1.incidence.edgeForm (output.1.incidence.portEdge p) = .nonemptyEnd .free ∨
        output.1.incidence.edgeForm (output.1.incidence.portEdge p) = .bond) ∧
      ∀ z, (output.2 z).2 (output.1.incidence.portAtom p) = z.2 q) :
    M.Section15NativePriorTimeCover d (prior ++ emitted) (S \ A) := by
  intro q absent
  by_cases retained : q ∈ S
  · have cut : q ∈ A := by
      by_contra notCut
      exact absent (Finset.mem_sdiff.mpr ⟨retained, notCut⟩)
    obtain ⟨output, member, port, form, reads⟩ := new q cut
    exact ⟨output, List.mem_append_right prior member, port, form, reads⟩
  · obtain ⟨output, member, port, form, reads⟩ := cover q retained
    exact ⟨output, List.mem_append_left emitted member, port, form, reads⟩

/-- The original structural read certificate supplies the actual witness
port, including its nonfixed form and universal original-time identity. -/
theorem Section15WeakReadPiece.nonfixed_time
    {entry : Finset M.Atom × Finset M.Atom} {output : ToyCutReadOutput M d}
    (certificate : M.Section15WeakReadPiece d entry output)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {q : M.Atom} (member : q ∈ entry.2)
    (positive : 0 < M.pieceDegree entry.1 entry.2 q) :
    ∃ p : output.1.incidence.Port,
      (output.1.incidence.edgeForm (output.1.incidence.portEdge p) = .nonemptyEnd .free ∨
        output.1.incidence.edgeForm (output.1.incidence.portEdge p) = .bond) ∧
      ∀ z, (output.2 z).2 (output.1.incidence.portAtom p) = z.2 q := by
  obtain ⟨p, atAtom, form⟩ := M.section15_piece_positive_degree_nonfixed_port path allC positive
  have retained : M.portAtom p ∈ entry.2 := atAtom.symm ▸ member
  refine ⟨certificate.liftPort p retained, ?_, ?_⟩
  · have actual := certificate.liftPort_form path allC p retained
    exact form.elim (fun free => Or.inl (actual.trans free)) (fun bond => Or.inr (actual.trans bond))
  · intro z
    simpa only [atAtom] using certificate.liftPort_time p retained z

/-- An actual full original trace constructs the invariant. No goodness,
support condition or conclusion of Proposition 15.2 is used. -/
theorem section15_native_prior_time_cover_of_trace
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {records : List (Finset M.Atom × Finset M.Atom)} {S : Finset M.Atom}
    (trace : M.Section15OptionOneOriginalTrace Finset.univ records S)
    (positive : ∀ entry ∈ records, ∀ q ∈ entry.2, 0 < M.pieceDegree entry.1 entry.2 q)
    {outputs : List (ToyCutReadOutput M d)}
    (paired : List.Forall₂ (fun out entry => Nonempty (M.Section15WeakReadPiece d entry out))
      outputs records) : M.Section15NativePriorTimeCover d outputs S := by
  intro q absent
  obtain ⟨entry, recorded, member⟩ := trace.mem_cut_of_not_mem_final (Finset.mem_univ q) absent
  obtain ⟨output, emitted, ⟨certificate⟩⟩ := section15_list_related paired.flip entry recorded
  obtain ⟨port, form, reads⟩ := certificate.nonfixed_time path allC member
    (positive entry recorded q member)
  exact ⟨output, emitted, port, form, reads⟩

/-- Actual positive whole-piece degree produces a literal native nonfixed
port. This is used on both real outputs of a binary A-refinement. -/
theorem section15_native_nonfixed_port_of_degree {data : MoleculeData}
    (wf : data.WellFormed) (allC : data.IsCMolecule) (a : data.incidence.Atom)
    (positive : 0 < data.incidence.pieceDegree Finset.univ Finset.univ a) :
    ∃ p : data.incidence.Port, data.incidence.portAtom p = a ∧
      (data.incidence.edgeForm (data.incidence.portEdge p) = .nonemptyEnd .free ∨
        data.incidence.edgeForm (data.incidence.portEdge p) = .bond) := by
  obtain ⟨p, atAtom, form⟩ := data.incidence.section15_piece_positive_degree_nonfixed_port
    wf.linePathWellFormed allC positive
  rw [data.incidence.piecePortForm_of_inside
    (data.incidence.segmentIntact_univ _) (data.incidence.segmentIntact_univ _)] at form
  exact ⟨p, atAtom, form⟩

end
end Boltzmann.Molecule.RawIncidence
