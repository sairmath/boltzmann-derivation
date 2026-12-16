module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutFixedEndLoss
public import Boltzmann.HardSphere.Equation588CandidateLayerCutIsomorphism

/-!
# Exact existence domain for every candidate-cut isomorphism

A genuinely consumed source edge is an actual nonempty line end, hence has
exactly the free or fixed status. The complete fixed-edge loss theorem
excludes ANY raw isomorphism when that status is fixed. Consequently the
local consumed-free condition is necessary for every possible raw map,
not merely for the prescribed port map. The already constructed canonical
full isomorphism proves sufficiency. With the explicit inherited-label
kernel, the same exact criterion applies to physical and coarse labeled
isomorphisms. No kernel or source qualification is silently inferred.

Source: complete Definitions 3.1--3.3, printed pages 25--27; the merge before
(5.88), pages 57--58; ordinary submolecule Definition 8.1(3), pages 67--68.
This is a structural existence criterion, not a sum identity or a proof
that all source sequences satisfy the necessary condition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)

/-- Every consumed source edge is a genuine nonempty end, with its literal
free or fixed status; neither internal bonds nor empty ends are consumed. -/
theorem equation588TaggedEdgeConsumed_nonemptyEnd
    (edge : Equation588TaggedEdge sequence)
    (consumed : Equation588TaggedEdgeConsumed edge) :
    ∃ status : EndStatus,
      equation588TaggedEdgeForm sequence edge = .nonemptyEnd status := by
  obtain ⟨bond, role, rfl⟩ := consumed
  cases role with
  | leftTop =>
      let occurrence := (equation588GlobalCompressionBondRun bond).lower
      let M := (sequence.pieces occurrence.1.1).1
      have nonempty := M.wellFormed.linePathWellFormed
        |>.exists_traversal_of_bottom_not_emptyEnd occurrence.1.2
          (equation588GlobalCompressionBondRun bond).lower_nonempty
      exact equation588_nonemptyEndForm_of_end_of_not_empty M.data.incidence _
        ((M.data.incidence.mem_topEndEdges _).mp
          (M.wellFormed.lineEndWellFormed.topEndOf occurrence.1.2).2).1 nonempty.1
  | rightBottom =>
      let occurrence := (equation588GlobalCompressionBondRun bond).upper
      let M := (sequence.pieces occurrence.1.1).1
      exact equation588_nonemptyEndForm_of_end_of_not_empty M.data.incidence _
        ((M.data.incidence.mem_bottomEndEdges _).mp
          (M.wellFormed.lineEndWellFormed.bottomEndOf occurrence.1.2).2).1
        (equation588GlobalCompressionBondRun bond).upper_nonempty

variable (piece : PositiveCumulantLayerIndex ell.1)

/-- Exact existence criterion for ANY raw incidence isomorphism, with no
prescribed port, edge or other carrier map in the statement. -/
theorem equation588CandidateLayerCut_consumedFree_iff_nonempty_rawIso :
    (∀ edge : (sequence.pieces piece).1.data.incidence.Edge,
      Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩ →
        (sequence.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .free) ↔
      Nonempty (RawIncidenceIso
        ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer piece)).incidence
        (sequence.pieces piece).1.data.incidence) := by
  constructor
  · intro free
    exact ⟨equation588CandidateLayerCutRawIncidenceIsoOfConsumedFree sequence piece free⟩
  · intro iso edge consumed
    obtain ⟨status, form⟩ :=
      equation588TaggedEdgeConsumed_nonemptyEnd sequence ⟨piece, edge⟩ consumed
    cases status with
    | free => exact form
    | fixed =>
        exact False.elim
          (equation588CandidateLayerCut_no_rawIso_of_fixed_consumed
            sequence piece edge consumed form iso)

/-- Under the explicit full inherited-label kernel, the very same local
condition characterizes existence of ANY complete physical labeled iso. -/
theorem equation588CandidateLayerCut_consumedFree_iff_nonempty_physicalIso
    (hkernel : Equation588InheritedLabelKernelExact sequence) :
    (∀ edge : (sequence.pieces piece).1.data.incidence.Edge,
      Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩ →
        (sequence.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .free) ↔
      Nonempty (PhysicalLabeledMoleculeIso
        ((equation588CandidateLabeledMolecule sequence hkernel).layerCut
          (equation588CandidatePieceLayer piece)) (sequence.pieces piece).1) := by
  constructor
  · intro free
    exact ⟨equation588CandidateLayerCutPhysicalLabeledMoleculeIsoOfConsumedFree
      sequence piece free hkernel⟩
  · rintro ⟨iso⟩
    exact (equation588CandidateLayerCut_consumedFree_iff_nonempty_rawIso
      sequence piece).mpr ⟨iso.dataIso.incidenceIso⟩

/-- Even coarse Definition-3.3 labeled equivalence exists exactly on the
same domain; forgetting non-root labels cannot recover consumed fixed ends. -/
theorem equation588CandidateLayerCut_consumedFree_iff_labeledEquivalent
    (hkernel : Equation588InheritedLabelKernelExact sequence) :
    (∀ edge : (sequence.pieces piece).1.data.incidence.Edge,
      Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩ →
        (sequence.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .free) ↔
      LabeledMoleculeEquivalent
        ((equation588CandidateLabeledMolecule sequence hkernel).layerCut
          (equation588CandidatePieceLayer piece)) (sequence.pieces piece).1 := by
  constructor
  · intro free
    exact ⟨equation588CandidateLayerCutLabeledMoleculeIsoOfConsumedFree
      sequence piece free hkernel⟩
  · rintro ⟨iso⟩
    exact (equation588CandidateLayerCut_consumedFree_iff_nonempty_rawIso
      sequence piece).mpr ⟨iso.dataIso.incidenceIso⟩

end

end Boltzmann.HardSphere
