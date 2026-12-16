module

public import Boltzmann.Molecule.CanonicalCReductionIncidenceIso
public import Boltzmann.Molecule.Definition73ScheduledFrontierInput

/-!
# Recover mixed incidence from the same chronological branch data

Reuse the exact edge decomposition into original bottom ends and atom output
slots. The existing frontier theorem recovers every incoming edge from the
same schedule and physical branch owners, including empty particle lines.
This is finite incidence reconstruction, with no dynamical premise.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule
open Classical
noncomputable section

namespace Section5ScheduledIncidence

variable {source target : MoleculeData}
  (sourceWF : source.WellFormed) (targetWF : target.WellFormed)
  (atoms : source.incidence.Atom ≃ target.incidence.Atom)
  (lines : source.incidence.Line ≃ target.incidence.Line)
  (sourcePorts : source.incidence.Definition73AtomBranchPresentationFamily)
  (targetPorts : target.incidence.Definition73AtomBranchPresentationFamily)

/-- The existing exact edge decomposition transports through the aligned
atom slots and the physical line equivalence. -/
def edgeEquiv : source.incidence.Edge ≃ target.incidence.Edge :=
  (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots sourceWF.linePathWellFormed sourcePorts).symm.trans
    ((Equiv.sumCongr
      (sourceWF.lineEndWellFormed.lineEquivBottomEnd.symm.trans
        (lines.trans targetWF.lineEndWellFormed.lineEquivBottomEnd))
      (Equiv.prodCongr atoms (Equiv.refl (Fin 2)))).trans
        (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots targetWF.linePathWellFormed targetPorts))

theorem edgeEquiv_bottom (line : source.incidence.Line) :
    edgeEquiv sourceWF targetWF atoms lines sourcePorts targetPorts
        (sourceWF.lineEndWellFormed.bottomEndOf line).1 =
      (targetWF.lineEndWellFormed.bottomEndOf (lines line)).1 := by
  unfold edgeEquiv
  simp only [Equiv.trans_apply, RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_symm_bottom,
    Equiv.sumCongr_apply, Sum.map_inl]
  change (targetWF.lineEndWellFormed.lineEquivBottomEnd
    (lines (sourceWF.lineEndWellFormed.lineEquivBottomEnd.symm
      (sourceWF.lineEndWellFormed.lineEquivBottomEnd line)))).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem edgeEquiv_top (atom : source.incidence.Atom) (slot : Fin 2) :
    edgeEquiv sourceWF targetWF atoms lines sourcePorts targetPorts ((sourcePorts atom).topEdgeAtSlot slot) =
      (targetPorts (atoms atom)).topEdgeAtSlot slot := by
  unfold edgeEquiv
  simp only [Equiv.trans_apply]
  rw [RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_symm_topSlot
    sourceWF.linePathWellFormed sourcePorts (atom, slot)]
  rfl

variable
  (sourceSchedule : source.incidence.Definition73AtomLinearization)
  (targetSchedule : target.incidence.Definition73AtomLinearization)
  (countEq : source.incidence.atomCount = target.incidence.atomCount)
  (scheduled : ∀ index, targetSchedule.atomAt (finCongr countEq index) = atoms (sourceSchedule.atomAt index))
  (firstOwner : ∀ atom,
    target.incidence.lineOfEdge (target.incidence.portEdge (targetPorts (atoms atom)).bottomFirst) =
      lines (source.incidence.lineOfEdge (source.incidence.portEdge (sourcePorts atom).bottomFirst)))
  (secondOwner : ∀ atom,
    target.incidence.lineOfEdge (target.incidence.portEdge (targetPorts (atoms atom)).bottomSecond) =
      lines (source.incidence.lineOfEdge (source.incidence.portEdge (sourcePorts atom).bottomSecond)))

include scheduled firstOwner secondOwner

/-- Every chronological frontier is reconstructed from the same physical
branch data. This uses the already proved original two-owner recurrence. -/
theorem edgeEquiv_frontier (count : ℕ) (sourceBound : count ≤ source.incidence.atomCount)
    (targetBound : count ≤ target.incidence.atomCount) (line : source.incidence.Line) :
    edgeEquiv sourceWF targetWF atoms lines sourcePorts targetPorts
      (sourceSchedule.definition73ScheduledFrontierEdges sourceWF.linePathWellFormed sourcePorts count sourceBound line) =
    targetSchedule.definition73ScheduledFrontierEdges targetWF.linePathWellFormed targetPorts count targetBound (lines line) := by
  induction count with
  | zero => exact edgeEquiv_bottom sourceWF targetWF atoms lines sourcePorts targetPorts line
  | succ count ih =>
    let index : Fin source.incidence.atomCount := ⟨count, Nat.lt_of_succ_le sourceBound⟩
    have atomEq : targetSchedule.atomAt ⟨count, Nat.lt_of_succ_le targetBound⟩ =
        atoms (sourceSchedule.atomAt index) := scheduled index
    rw [RawIncidence.Definition73AtomLinearization.definition73ScheduledFrontierEdges_succ,
      RawIncidence.Definition73AtomLinearization.definition73ScheduledFrontierEdges_succ]
    rw [atomEq, firstOwner, secondOwner]
    simp only [Function.update_apply, Equiv.apply_eq_iff_eq]
    split_ifs
    · exact edgeEquiv_top sourceWF targetWF atoms lines sourcePorts targetPorts _ 1
    · exact edgeEquiv_top sourceWF targetWF atoms lines sourcePorts targetPorts _ 0
    · exact ih (Nat.le_trans (Nat.le_succ count) sourceBound)
        (Nat.le_trans (Nat.le_succ count) targetBound)

/-- Each first incoming branch is forced by the preceding frontier. -/
theorem edgeEquiv_bottomFirst (atom : source.incidence.Atom) :
    edgeEquiv sourceWF targetWF atoms lines sourcePorts targetPorts
      (source.incidence.portEdge (sourcePorts atom).bottomFirst) =
    target.incidence.portEdge (targetPorts (atoms atom)).bottomFirst := by
  let index := sourceSchedule.indexOf atom
  have atSource : sourceSchedule.atomAt index = atom := sourceSchedule.atomAt.apply_symm_apply atom
  have atTarget : targetSchedule.atomAt (finCongr countEq index) = atoms atom :=
    (scheduled index).trans (congrArg atoms atSource)
  have firstRead := sourceSchedule.definition73ScheduledFrontierEdges_bottomPort
    sourceWF.linePathWellFormed sourcePorts index (sourcePorts atom).bottomFirst
      (by rw [atSource]; exact (sourcePorts atom).bottomFirst_mem)
  have secondRead := targetSchedule.definition73ScheduledFrontierEdges_bottomPort
    targetWF.linePathWellFormed targetPorts (finCongr countEq index) (targetPorts (atoms atom)).bottomFirst
      (by rw [atTarget]; exact (targetPorts (atoms atom)).bottomFirst_mem)
  rw [← firstRead, edgeEquiv_frontier sourceWF targetWF atoms lines sourcePorts targetPorts
    sourceSchedule targetSchedule countEq scheduled firstOwner secondOwner index.val _
    (by omega), ← firstOwner]
  exact secondRead

/-- Each second incoming branch is forced by the preceding frontier. -/
theorem edgeEquiv_bottomSecond (atom : source.incidence.Atom) :
    edgeEquiv sourceWF targetWF atoms lines sourcePorts targetPorts
      (source.incidence.portEdge (sourcePorts atom).bottomSecond) =
    target.incidence.portEdge (targetPorts (atoms atom)).bottomSecond := by
  let index := sourceSchedule.indexOf atom
  have atSource : sourceSchedule.atomAt index = atom := sourceSchedule.atomAt.apply_symm_apply atom
  have atTarget : targetSchedule.atomAt (finCongr countEq index) = atoms atom :=
    (scheduled index).trans (congrArg atoms atSource)
  have firstRead := sourceSchedule.definition73ScheduledFrontierEdges_bottomPort
    sourceWF.linePathWellFormed sourcePorts index (sourcePorts atom).bottomSecond
      (by rw [atSource]; exact (sourcePorts atom).bottomSecond_mem)
  have secondRead := targetSchedule.definition73ScheduledFrontierEdges_bottomPort
    targetWF.linePathWellFormed targetPorts (finCongr countEq index) (targetPorts (atoms atom)).bottomSecond
      (by rw [atTarget]; exact (targetPorts (atoms atom)).bottomSecond_mem)
  rw [← firstRead, edgeEquiv_frontier sourceWF targetWF atoms lines sourcePorts targetPorts
    sourceSchedule targetSchedule countEq scheduled firstOwner secondOwner index.val _
    (by omega), ← secondOwner]
  exact secondRead

omit scheduled in
/-- Every original edge keeps its physical particle-line owner. -/
theorem edgeEquiv_owners (edge : source.incidence.Edge) :
    target.incidence.lineOfEdge (edgeEquiv sourceWF targetWF atoms lines sourcePorts targetPorts edge) =
      lines (source.incidence.lineOfEdge edge) := by
  obtain ⟨entry, rfl⟩ :=
    (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots sourceWF.linePathWellFormed sourcePorts).surjective edge
  cases entry with
  | inl bottom =>
    change target.incidence.lineOfEdge (edgeEquiv sourceWF targetWF atoms lines sourcePorts targetPorts bottom.1) = _
    have reader := edgeEquiv_bottom sourceWF targetWF atoms lines sourcePorts targetPorts
      (source.incidence.lineOfEdge bottom.1)
    rw [sourceWF.lineEndWellFormed.bottomEndOf_lineOfEdge bottom] at reader
    rw [reader, targetWF.lineEndWellFormed.lineOfEdge_bottomEndOf]
    rfl
  | inr pair =>
    rcases pair with ⟨atom, slot⟩
    change target.incidence.lineOfEdge
      (edgeEquiv sourceWF targetWF atoms lines sourcePorts targetPorts ((sourcePorts atom).topEdgeAtSlot slot)) = _
    rw [edgeEquiv_top]
    fin_cases slot
    · exact (targetPorts (atoms atom)).first_serial.2.2.symm.trans
        ((firstOwner atom).trans (congrArg lines (sourcePorts atom).first_serial.2.2))
    · exact (targetPorts (atoms atom)).second_serial.2.2.symm.trans
        ((secondOwner atom).trans (congrArg lines (sourcePorts atom).second_serial.2.2))

omit scheduled firstOwner secondOwner in
private theorem bottom_incidence_iff {M : RawIncidence} {atom : M.Atom}
    (ports : M.Definition73AtomBranchPresentation atom) (edge : M.Edge) :
    M.EdgeAtAtomOnSide atom .bottom edge ↔
      edge = M.portEdge ports.bottomFirst ∨ edge = M.portEdge ports.bottomSecond := by
  constructor
  · intro incident
    obtain ⟨port, atomEq, sideEq, edgeEq⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp incident
    rcases ports.bottom_exhaustive port ((M.mem_bottomPortsAt atom port).mpr ⟨atomEq, sideEq⟩) with rfl | rfl
    · exact Or.inl edgeEq.symm
    · exact Or.inr edgeEq.symm
  · rintro (rfl | rfl)
    · exact RawIncidence.edgeAtAtomOnBottom_portEdge ports.bottomFirst_mem
    · exact RawIncidence.edgeAtAtomOnBottom_portEdge ports.bottomSecond_mem

omit scheduled firstOwner secondOwner in
private theorem top_incidence_iff {M : RawIncidence} {atom : M.Atom}
    (ports : M.Definition73AtomBranchPresentation atom) (edge : M.Edge) :
    M.EdgeAtAtomOnSide atom .top edge ↔
      edge = ports.topEdgeAtSlot 0 ∨ edge = ports.topEdgeAtSlot 1 := by
  constructor
  · intro incident
    obtain ⟨port, atomEq, sideEq, edgeEq⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp incident
    rcases ports.top_exhaustive port ((M.mem_topPortsAt atom port).mpr ⟨atomEq, sideEq⟩) with rfl | rfl
    · exact Or.inl edgeEq.symm
    · exact Or.inr edgeEq.symm
  · rintro (rfl | rfl)
    · exact ports.topEdgeAtSlot_incidence 0
    · exact ports.topEdgeAtSlot_incidence 1

/-- Both original sides of every atom have exactly the corresponding edge
incidence. The incoming side follows from the already reconstructed frontier. -/
theorem edgeEquiv_incidence (atom : source.incidence.Atom) (edge : source.incidence.Edge) (side : Side) :
    source.incidence.EdgeAtAtomOnSide atom side edge ↔
      target.incidence.EdgeAtAtomOnSide (atoms atom) side
        (edgeEquiv sourceWF targetWF atoms lines sourcePorts targetPorts edge) := by
  cases side with
  | bottom =>
    rw [bottom_incidence_iff (sourcePorts atom), bottom_incidence_iff (targetPorts (atoms atom)),
      ← edgeEquiv_bottomFirst sourceWF targetWF atoms lines sourcePorts targetPorts
        sourceSchedule targetSchedule countEq scheduled firstOwner secondOwner,
      ← edgeEquiv_bottomSecond sourceWF targetWF atoms lines sourcePorts targetPorts
        sourceSchedule targetSchedule countEq scheduled firstOwner secondOwner]
    simp only [Equiv.apply_eq_iff_eq]
  | top =>
    rw [top_incidence_iff (sourcePorts atom), top_incidence_iff (targetPorts (atoms atom)),
      ← edgeEquiv_top sourceWF targetWF atoms lines sourcePorts targetPorts atom 0,
      ← edgeEquiv_top sourceWF targetWF atoms lines sourcePorts targetPorts atom 1]
    simp only [Equiv.apply_eq_iff_eq]

/-- The existing full-incidence reconstruction now gives a genuine mixed
C/O raw isomorphism. Port carriers and edge forms use the old constructor. -/
def fullRawIso (sourceFull : source.IsFull) (targetFull : target.IsFull)
    (sourceNoLinks : source.incidence.linkCount = 0) (targetNoLinks : target.incidence.linkCount = 0)
    (kinds : ∀ atom, target.incidence.atomKind (atoms atom) = source.incidence.atomKind atom) :
    RawIncidenceIso source.incidence target.incidence :=
  fullRawIncidenceIsoOfIncidence sourceWF targetWF sourceFull targetFull sourceNoLinks targetNoLinks
    atoms (edgeEquiv sourceWF targetWF atoms lines sourcePorts targetPorts) lines kinds
    (edgeEquiv_owners sourceWF targetWF atoms lines sourcePorts targetPorts firstOwner secondOwner)
    (edgeEquiv_incidence sourceWF targetWF atoms lines sourcePorts targetPorts
      sourceSchedule targetSchedule countEq scheduled firstOwner secondOwner)

end Section5ScheduledIncidence
end
end Boltzmann.Molecule
