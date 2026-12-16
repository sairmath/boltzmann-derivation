module

public import Boltzmann.Estimates.ActualClusterFeedbackEnergySum
public import Boltzmann.Molecule.ActualSplitDeletionForest
public import Boltzmann.Molecule.LineTraversalEndFibers

/-!
# Exact incident-boundary charge after actual atom deletion

Locked arXiv:2408.07818v3, printed93, Proposition9.8 Part3 and (9.98).
The surviving molecule is the actual split-line `toyCutOutput`, on the
complement of the removed original atoms. Its velocity is read through
the literal original-edge decoder; neither velocities nor inherited
fixed-end flags are changed in this argument.

Every incident output end is an inherited original end on the same side
or a crossing original bond incident to a removed atom. The incident
bottom and top output carriers are disjoint by the output's constructed
one-port arity. The original-edge decoder is injective on this one cut
side. Consequently each crossing bond is charged ONCE, with coefficient1,
by the original union `feedbackBonds`, rather than once per side or atom.

Original empty ends remain in the actual output. They have no incident
port and do not enter either incident-boundary sum. No forest, target
line-path certificate, local energy, C-kind, or analytic estimate is an
input. This is the boundary term needed before applying the independent
forest product and feedback-energy estimates, not their full assembly.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletionBoundarySubquadratic

open MoleculeData ActualClusterFeedbackEnergySum
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem incident_ends_disjoint (M : RawIncidence)
    (path : M.LinePathWellFormed) :
    Disjoint (M.bottomEndEdges.filter (fun edge =>
      ∃ atom, M.EdgeAtAtomOnSide atom .bottom edge))
      (M.topEndEdges.filter (fun edge =>
        ∃ atom, M.EdgeAtAtomOnSide atom .top edge)) := by
  apply Finset.disjoint_left.mpr
  intro edge bottom top
  obtain ⟨atom, atSide⟩ := (Finset.mem_filter.mp bottom).2
  obtain ⟨port, _atom, _side, atEdge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp atSide
  have nonempty : M.edgeForm edge ≠ .emptyEnd := by
    intro empty
    have member := (M.mem_portsOfEdge edge port).mpr atEdge
    rw [M.portsOfEdge_eq_empty_of_emptyEnd path.emptyEndArity empty] at member
    exact Finset.notMem_empty port member
  exact M.not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd path.nonemptyEndArity nonempty
    ⟨(Finset.mem_filter.mp bottom).1, (Finset.mem_filter.mp top).1⟩

private theorem decoded_boundary_mem
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (removed : Finset data.incidence.Atom) (side : Side)
    (edge : (data.toyCutOutput wellFormed (Finset.univ \ removed) true).incidence.Edge)
    (boundary :
      (data.toyCutOutput wellFormed (Finset.univ \ removed) true).incidence.IsEndOnSide side edge)
    (incident : ∃ atom,
      (data.toyCutOutput wellFormed (Finset.univ \ removed) true).incidence.EdgeAtAtomOnSide
        atom side edge) :
    let original := data.toyCutOutputEdgeOriginal wellFormed (Finset.univ \ removed) true edge
    (data.incidence.IsEndOnSide side original ∧
      ∃ atom, data.incidence.EdgeAtAtomOnSide atom side original) ∨
      original ∈ feedbackBonds data.incidence removed := by
  let selected := Finset.univ \ removed
  let target := data.toyCutOutput wellFormed selected true
  let original := data.toyCutOutputEdgeOriginal wellFormed selected true
  change (data.incidence.IsEndOnSide side (original edge) ∧
      ∃ atom, data.incidence.EdgeAtAtomOnSide atom side (original edge)) ∨
    original edge ∈ feedbackBonds data.incidence removed
  obtain ⟨atom, incidence⟩ := incident
  obtain ⟨port, _atom, atSide, atEdge⟩ :=
    (target.incidence.edgeAtAtomOnSide_iff atom side edge).mp incidence
  let oldPort := (data.toyCutOutputPorts wellFormed selected true port).1
  have readers := data.toyCutOutput_port_incidence wellFormed selected true port
  have oldEdge : data.incidence.portEdge oldPort = original edge :=
    readers.2.2.symm.trans (congrArg original atEdge)
  have oldSide : data.incidence.portSide oldPort = side := readers.2.1.symm.trans atSide
  have oldIncident : data.incidence.EdgeAtAtomOnSide
      (data.incidence.portAtom oldPort) side (original edge) :=
    (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨oldPort, rfl, oldSide, oldEdge⟩
  by_cases crossing : data.incidence.ToyCutCrosses selected (original edge)
  · apply Or.inr
    obtain ⟨port, edgeEq, outside⟩ := crossing.2
    have removedPort : data.incidence.portAtom port ∈ removed := by
      simpa only [selected, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using outside
    apply Finset.mem_biUnion.mpr
    refine ⟨data.incidence.portAtom port, removedPort, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, data.incidence.portSide port, ?_⟩
    · exact (data.incidence.mem_bondEdges _).mpr
        (data.incidence.toyCutCrosses_form_bond selected wellFormed.linePathWellFormed crossing)
    · exact (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, edgeEq⟩
  · have sameForm : target.incidence.edgeForm edge = data.incidence.edgeForm (original edge) := by
      rw [RawIncidence.toyCutOutput_edgeForm, RawIncidence.toyCutRaw_edgeForm]
      exact ite_eq_right crossing
    have targetEnd := ((target.incidence.isEndOnSide_iff side edge).mp boundary).1
    have originalEnd : original edge ∈ data.incidence.endEdges := by
      apply (data.incidence.mem_endEdges _).mpr
      rcases (target.incidence.mem_endEdges edge).mp targetEnd with free | fixed | empty
      · exact Or.inl (sameForm.symm.trans free)
      · exact Or.inr (Or.inl (sameForm.symm.trans fixed))
      · exact Or.inr (Or.inr (sameForm.symm.trans empty))
    refine Or.inl ⟨?_, data.incidence.portAtom oldPort, oldIncident⟩
    exact (data.incidence.isEndOnSide_iff side _).mpr
      ⟨originalEnd, Or.inr ⟨oldPort, (data.incidence.mem_portsOfEdge _ _).mpr oldEdge, oldSide⟩⟩

private theorem sum_union_le {ι : Type*} [DecidableEq ι]
    (first second : Finset ι) (weight : ι → ℝ) (nonnegative : ∀ i, 0 ≤ weight i) :
    (∑ i ∈ first ∪ second, weight i) ≤
      (∑ i ∈ first, weight i) + ∑ i ∈ second, weight i := by
  have identity := Finset.sum_union_inter (s₁ := first) (s₂ := second) (f := weight)
  have intersection : 0 ≤ ∑ i ∈ first ∩ second, weight i :=
    Finset.sum_nonneg (fun i _ => nonnegative i)
  linarith

/-- The actual surviving molecule's incident two-sided 4/3 boundary sum
is bounded by the ORIGINAL incident ends and one copy of E-star. The
deleted atoms and velocities are arbitrary; no forest or energy premise
is needed for this exact coefficient-one boundary comparison. -/
theorem incident_fourThird_le_original_plus_feedback
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (removed : Finset data.incidence.Atom) (velocity : data.incidence.Edge → Velocity d) :
    let selected := Finset.univ \ removed
    let target := (data.toyCutOutput wellFormed selected true).incidence
    let v := fun edge => velocity (data.toyCutOutputEdgeOriginal wellFormed selected true edge)
    (∑ edge ∈ target.bottomEndEdges.filter (fun edge =>
      ∃ atom, target.EdgeAtAtomOnSide atom .bottom edge), ‖v edge‖ ^ (4 / 3 : ℝ)) +
      (∑ edge ∈ target.topEndEdges.filter (fun edge =>
        ∃ atom, target.EdgeAtAtomOnSide atom .top edge), ‖v edge‖ ^ (4 / 3 : ℝ)) ≤
      ((∑ edge ∈ data.incidence.bottomEndEdges.filter (fun edge =>
          ∃ atom, data.incidence.EdgeAtAtomOnSide atom .bottom edge),
        ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
        ∑ edge ∈ data.incidence.topEndEdges.filter (fun edge =>
          ∃ atom, data.incidence.EdgeAtAtomOnSide atom .top edge),
          ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
        ∑ edge ∈ feedbackBonds data.incidence removed, ‖velocity edge‖ ^ (4 / 3 : ℝ) := by
  let selected := Finset.univ \ removed
  let target := (data.toyCutOutput wellFormed selected true).incidence
  let original := data.toyCutOutputEdgeOriginal wellFormed selected true
  let weight : data.incidence.Edge → ℝ := fun edge => ‖velocity edge‖ ^ (4 / 3 : ℝ)
  let bottom := target.bottomEndEdges.filter fun edge =>
    ∃ atom, target.EdgeAtAtomOnSide atom .bottom edge
  let top := target.topEndEdges.filter fun edge =>
    ∃ atom, target.EdgeAtAtomOnSide atom .top edge
  let oldBottom := data.incidence.bottomEndEdges.filter fun edge =>
    ∃ atom, data.incidence.EdgeAtAtomOnSide atom .bottom edge
  let oldTop := data.incidence.topEndEdges.filter fun edge =>
    ∃ atom, data.incidence.EdgeAtAtomOnSide atom .top edge
  let feedback := feedbackBonds data.incidence removed
  have nonnegative : ∀ edge, 0 ≤ weight edge :=
    fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have disjoint : Disjoint bottom top := incident_ends_disjoint target
    (data.toyCutOutput_wellFormed wellFormed selected true).linePathWellFormed
  have injective : Function.Injective original :=
    ActualSplitDeletionForest.edgeOriginal_injective data wellFormed selected true
  have included : (bottom ∪ top).image original ⊆ (oldBottom ∪ oldTop) ∪ feedback := by
    intro oldEdge member
    obtain ⟨edge, edgeMember, rfl⟩ := Finset.mem_image.mp member
    rcases Finset.mem_union.mp edgeMember with bottomMember | topMember
    · rcases decoded_boundary_mem data wellFormed removed .bottom edge
        (Finset.mem_filter.mp bottomMember).1 (Finset.mem_filter.mp bottomMember).2 with
          inherited | newEnd
      · exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr inherited))))
      · exact Finset.mem_union.mpr (Or.inr newEnd)
    · rcases decoded_boundary_mem data wellFormed removed .top edge
        (Finset.mem_filter.mp topMember).1 (Finset.mem_filter.mp topMember).2 with
          inherited | newEnd
      · exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr inherited))))
      · exact Finset.mem_union.mpr (Or.inr newEnd)
  change (∑ edge ∈ bottom, weight (original edge)) +
    (∑ edge ∈ top, weight (original edge)) ≤
    ((∑ edge ∈ oldBottom, weight edge) + ∑ edge ∈ oldTop, weight edge) +
      ∑ edge ∈ feedback, weight edge
  calc
    _ = ∑ edge ∈ bottom ∪ top, weight (original edge) := (Finset.sum_union disjoint).symm
    _ = ∑ edge ∈ (bottom ∪ top).image original, weight edge := by
      rw [Finset.sum_image (fun first _ second _ equal => injective equal)]
    _ ≤ ∑ edge ∈ (oldBottom ∪ oldTop) ∪ feedback, weight edge :=
      Finset.sum_le_sum_of_subset_of_nonneg included (fun edge _ _ => nonnegative edge)
    _ ≤ (∑ edge ∈ oldBottom ∪ oldTop, weight edge) + ∑ edge ∈ feedback, weight edge :=
      sum_union_le _ _ weight nonnegative
    _ ≤ _ := add_le_add (sum_union_le oldBottom oldTop weight nonnegative) (le_refl _)

end

end Boltzmann.Molecule.ActualDeletionBoundarySubquadratic
