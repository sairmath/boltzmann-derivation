module

public import Boltzmann.HardSphere.Section5ScheduledIncidenceComparison
public import Boltzmann.Molecule.Definition75AllScheduleTimePartition

/-!
# Mixed incidence uniqueness from original clocks and physical line pairs

Align the two local branch orientations by their unordered physical pair.
The source's actual clock order supplies both schedules. Then the established
frontier reconstruction supplies the full mixed incidence isomorphism.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule
open Classical
noncomputable section

private def swappedBranchPresentation {M : RawIncidence} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) : M.Definition73AtomBranchPresentation atom where
  bottomFirst := p.bottomSecond
  bottomSecond := p.bottomFirst
  topFirst := p.topSecond
  topSecond := p.topFirst
  bottomFirst_mem := p.bottomSecond_mem
  bottomSecond_mem := p.bottomFirst_mem
  topFirst_mem := p.topSecond_mem
  topSecond_mem := p.topFirst_mem
  bottomFirst_ne_second := p.bottomFirst_ne_second.symm
  topFirst_ne_second := p.topFirst_ne_second.symm
  first_serial := p.second_serial
  second_serial := p.first_serial
  bottom_exhaustive port member := (p.bottom_exhaustive port member).symm
  top_exhaustive port member := (p.top_exhaustive port member).symm

/-- Equal physical line pairs and corresponding injective chronological
clocks determine the full mixed raw incidence, including all original empty
edges. Exact atom and physical-line readers are retained in the conclusion. -/
theorem exists_fullRawIncidenceIso_of_clocks_and_linePairs
    {source target : MoleculeData} (sourceWF : source.WellFormed) (targetWF : target.WellFormed)
    (sourceFull : source.IsFull) (targetFull : target.IsFull)
    (sourceNoLinks : source.incidence.linkCount = 0) (targetNoLinks : target.incidence.linkCount = 0)
    (atoms : source.incidence.Atom ≃ target.incidence.Atom)
    (lines : source.incidence.Line ≃ target.incidence.Line)
    (kinds : ∀ atom, target.incidence.atomKind (atoms atom) = source.incidence.atomKind atom)
    (pairs : ∀ atom,
      Sym2.map lines (source.incidence.lineEndpoints sourceWF.atomsHaveTwoBottomPorts atom) =
        target.incidence.lineEndpoints targetWF.atomsHaveTwoBottomPorts (atoms atom))
    (sourceTimes : source.incidence.Atom → ℝ) (targetTimes : target.incidence.Atom → ℝ)
    (injective : Function.Injective sourceTimes)
    (sourceOrder : ∀ child parent, source.incidence.Precedes child parent → sourceTimes child < sourceTimes parent)
    (targetOrder : ∀ child parent, target.incidence.Precedes child parent → targetTimes child < targetTimes parent)
    (clocks : ∀ atom, targetTimes (atoms atom) = sourceTimes atom) :
    ∃ iso : RawIncidenceIso source.incidence target.incidence,
      iso.atomEquiv = atoms ∧ iso.lineEquiv = lines := by
  let sourcePorts : source.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    RawIncidence.Definition73AtomBranchPresentation.ofBottomPortPair sourceWF.linePathWellFormed
      (source.incidence.bottomPortPair sourceWF.atomsHaveTwoBottomPorts atom)
  let defaultTarget : target.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    RawIncidence.Definition73AtomBranchPresentation.ofBottomPortPair targetWF.linePathWellFormed
      (target.incidence.bottomPortPair targetWF.atomsHaveTwoBottomPorts atom)
  have oriented (targetAtom : target.incidence.Atom) :
      ∃ presentation : target.incidence.Definition73AtomBranchPresentation targetAtom,
        target.incidence.lineOfEdge (target.incidence.portEdge presentation.bottomFirst) =
          lines (source.incidence.lineOfEdge (source.incidence.portEdge (sourcePorts (atoms.symm targetAtom)).bottomFirst)) ∧
        target.incidence.lineOfEdge (target.incidence.portEdge presentation.bottomSecond) =
          lines (source.incidence.lineOfEdge (source.incidence.portEdge (sourcePorts (atoms.symm targetAtom)).bottomSecond)) := by
    have original := pairs (atoms.symm targetAtom)
    rw [Equiv.apply_symm_apply] at original
    change Sym2.mk
      (lines (source.incidence.lineOfEdge (source.incidence.portEdge (sourcePorts (atoms.symm targetAtom)).bottomFirst)))
      (lines (source.incidence.lineOfEdge (source.incidence.portEdge (sourcePorts (atoms.symm targetAtom)).bottomSecond))) =
      Sym2.mk
        (target.incidence.lineOfEdge (target.incidence.portEdge (defaultTarget targetAtom).bottomFirst))
        (target.incidence.lineOfEdge (target.incidence.portEdge (defaultTarget targetAtom).bottomSecond)) at original
    rcases Sym2.eq_iff.mp original with aligned | swapped
    · exact ⟨defaultTarget targetAtom, aligned.1.symm, aligned.2.symm⟩
    · exact ⟨swappedBranchPresentation (defaultTarget targetAtom), swapped.1.symm, swapped.2.symm⟩
  choose targetPorts firstOwner secondOwner using oriented
  have firstAligned (atom : source.incidence.Atom) :
      target.incidence.lineOfEdge (target.incidence.portEdge (targetPorts (atoms atom)).bottomFirst) =
        lines (source.incidence.lineOfEdge (source.incidence.portEdge (sourcePorts atom).bottomFirst)) := by
    have read := firstOwner (atoms atom)
    erw [Equiv.symm_apply_apply] at read
    exact read
  have secondAligned (atom : source.incidence.Atom) :
      target.incidence.lineOfEdge (target.incidence.portEdge (targetPorts (atoms atom)).bottomSecond) =
        lines (source.incidence.lineOfEdge (source.incidence.portEdge (sourcePorts atom).bottomSecond)) := by
    have read := secondOwner (atoms atom)
    erw [Equiv.symm_apply_apply] at read
    exact read
  have countEq : source.incidence.atomCount = target.incidence.atomCount :=
    (show Fintype.card source.incidence.Atom = source.incidence.atomCount from Identity.card).symm.trans
      ((Fintype.card_congr atoms).trans Identity.card)
  let sourceSchedule := RawIncidence.definition75TimeInducedAtomLinearization sourceTimes injective sourceOrder
  have strict := RawIncidence.definition75TimeInducedAtomLinearization_strictMono sourceTimes injective sourceOrder
  let targetSchedule : target.incidence.Definition73AtomLinearization := {
    atomAt := (finCongr countEq.symm).trans (sourceSchedule.atomAt.trans atoms)
    index_lt_of_precedes := by
      intro child parent before
      change sourceSchedule.atomAt.symm (atoms.symm child) < sourceSchedule.atomAt.symm (atoms.symm parent)
      apply strict.lt_iff_lt.mp
      change sourceTimes (sourceSchedule.atomAt (sourceSchedule.atomAt.symm (atoms.symm child))) <
        sourceTimes (sourceSchedule.atomAt (sourceSchedule.atomAt.symm (atoms.symm parent)))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← clocks, ← clocks,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact targetOrder child parent before }
  have scheduled (index : Fin source.incidence.atomCount) :
      targetSchedule.atomAt (finCongr countEq index) = atoms (sourceSchedule.atomAt index) := by
    change atoms (sourceSchedule.atomAt ((finCongr countEq).symm (finCongr countEq index))) = _
    rw [Equiv.symm_apply_apply]
  let iso := Section5ScheduledIncidence.fullRawIso sourceWF targetWF atoms lines sourcePorts targetPorts
    sourceSchedule targetSchedule countEq scheduled firstAligned secondAligned
    sourceFull targetFull sourceNoLinks targetNoLinks kinds
  exact ⟨iso, rfl, rfl⟩

end
end Boltzmann.Molecule
