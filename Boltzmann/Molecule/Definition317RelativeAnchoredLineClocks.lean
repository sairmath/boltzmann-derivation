module

public import Boltzmann.Molecule.Definition317RelativeAnchoredLinePrefix
public import Boltzmann.Molecule.Definition317RelativeLineSegment
public import Boltzmann.Molecule.SubmoleculeTraversalTransport
public import Boltzmann.Molecule.AssociatedReductionCollisionTimeInjectivity
public import Mathlib.Data.List.Sort

/-!
# Literal atom identity and clocks throughout an earlier-anchored line

The derived anchored-line atom-set equality and actual traversal transport
supply two strictly ordered lists of physical collision times on the SAME
original atom list. Exact event matching makes their time memberships equal,
so the ordered lists agree pointwise. Actual C-event injectivity then fixes
both the original atom identity and its candidate clock, even in the final
clipped layer on that anchored line.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativeAnchoredLineClocks
open Classical Boltzmann.HardSphere MeasureTheory
open Definition317RelativeAnchoredLinePrefix Definition317RelativeActualLineEvents
open Definition317RelativeActualPrefixEvents
open scoped NNReal
noncomputable section

private theorem ordered_clock_list
    {raw : RawIncidence} {incoming top : raw.Edge} {start : raw.Atom}
    (walk : raw.LineTraversal incoming start top) (time : raw.Atom → ℝ≥0)
    (ordered : ∀ parent child, raw.Parent parent child → time child < time parent) :
    (walk.atoms.map time).Pairwise (· < ·) := by
  letI : IsTrans raw.Atom (fun first second => time first < time second) := ⟨fun _ _ _ => lt_trans⟩
  have chain : walk.atoms.IsChain (fun first second => time first < time second) :=
    walk.atoms_isChain_child.imp (fun first second related => ordered second first related)
  exact List.pairwise_map.mpr (List.isChain_iff_pairwise.mp chain)

/-- On a line containing an original atom below the candidate's final
clipped layer, EVERY retained atom has its SAME original identity and its
SAME actual event clock. This includes final-layer atoms on that line;
no identity, clock alignment, per-line count or list alignment is assumed. -/
theorem actual_identity_and_clock_on_early_line
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (named : whole.lineParticleEquiv = labels)
    (line : ambient.incidence.Line) (earlyAtom : ambient.incidence.Atom)
    (earlyOnLine : ambient.incidence.AtomOnLine earlyAtom line)
    (early : (ambient.layers.atomLayer earlyAtom).1 - ambient.layers.bounds.ellLo + 1 <
      candidate.data.layers.bounds.ellHi)
    (atom : RetainedSubmoleculeAtom ambient completed)
    (atomOnLine : ambient.incidence.AtomOnLine atom.1 line) :
    (atomEquivActualCompleted admissible relative whole onlyC bounded atom).1 = atom.1 ∧
      candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv atom) =
        whole.events.eventTime atom.1 := by
  have setEqual := retained_line_eq_actual_of_early_atom admissible relative whole onlyC bounded domain
    named line earlyAtom earlyOnLine early
  obtain ⟨port, portAtom, portOwner⟩ := atomOnLine
  let retainedPort : RetainedSubmoleculePort ambient completed := ⟨port, portAtom ▸ atom.2⟩
  obtain ⟨lower, upper, start, segment, sourceAtoms, _, _, _, _, _⟩ :=
    relative.exists_original_retained_line_segment retainedPort
  have sourceSet : segment.atoms.toFinset = completed ∩ ambient.incidence.atomsOnLine line := by
    simpa only [retainedPort, portOwner] using sourceAtoms
  have sourceMembership (a : ambient.incidence.Atom) : a ∈ segment.atoms ↔
      a ∈ completed ∧ a ∈ ambient.incidence.atomsOnLine line := by
    rw [← List.mem_toFinset, sourceSet, Finset.mem_inter]
  have actualMembership (a : ambient.incidence.Atom) : a ∈ segment.atoms ↔
      a ∈ whole.completedBefore query ∧ a ∈ ambient.incidence.atomsOnLine line := by
    rw [← List.mem_toFinset, sourceSet, setEqual, Finset.mem_inter]
  obtain ⟨atomMap, _, atomRead, _, mapped, _, mappedAtoms, _, _⟩ :=
    relative.submoleculeRealization.exists_mapped_traversal segment
      (fun a member => ((sourceMembership a).mp member).1)
  let candidateTime := fun a => candidate.reduction.events.eventTime (atomMap a)
  let events := atomEquivActualCompleted admissible relative whole onlyC bounded
  have clockRead (a : ambient.incidence.Atom) (retained : a ∈ completed) :
      candidateTime a = whole.events.eventTime (events ⟨a, retained⟩).1 := by
    dsimp only [candidateTime]
    rw [atomRead a retained]
    exact (atomEquivActualCompleted_time admissible relative whole onlyC bounded ⟨a, retained⟩).symm
  have lineRead (a : RetainedSubmoleculeAtom ambient completed) :
      (events a).1 ∈ ambient.incidence.atomsOnLine line ↔ a.1 ∈ ambient.incidence.atomsOnLine line := by
    simp only [ambient.incidence.mem_atomsOnLine]
    exact atomEquivActualCompleted_onLine_iff admissible relative whole onlyC bounded named a line
  have candidateOrdered : (segment.atoms.map candidateTime).Pairwise (· < ·) := by
    have ordered := ordered_clock_list mapped candidate.reduction.events.eventTime
      (fun _ _ related => candidate.reduction.parent_time_order related)
    simpa only [mappedAtoms, List.map_map, Function.comp_def, candidateTime] using ordered
  have actualOrdered : (segment.atoms.map whole.events.eventTime).Pairwise (· < ·) :=
    ordered_clock_list segment whole.events.eventTime (fun _ _ related => whole.parent_time_order related)
  have timeMembers (time : ℝ≥0) : time ∈ segment.atoms.map candidateTime ↔
      time ∈ segment.atoms.map whole.events.eventTime := by
    constructor
    · intro member
      obtain ⟨a, aMember, clock⟩ := List.mem_map.mp member
      have source := (sourceMembership a).mp aMember
      let b : RetainedSubmoleculeAtom ambient completed := ⟨a, source.1⟩
      have actualMember : (events b).1 ∈ segment.atoms :=
        (actualMembership _).mpr ⟨(events b).2, (lineRead b).mpr source.2⟩
      exact List.mem_map.mpr ⟨(events b).1, actualMember, (clockRead a source.1).symm.trans clock⟩
    · intro member
      obtain ⟨a, aMember, clock⟩ := List.mem_map.mp member
      have actual := (actualMembership a).mp aMember
      let b := events.symm ⟨a, actual.1⟩
      have matched : (events b).1 = a := congrArg Subtype.val (events.apply_symm_apply ⟨a, actual.1⟩)
      have bOnLine : b.1 ∈ ambient.incidence.atomsOnLine line := by
        apply (lineRead b).mp
        rw [matched]
        exact actual.2
      have sourceMember := (sourceMembership b.1).mpr ⟨b.2, bOnLine⟩
      exact List.mem_map.mpr ⟨b.1, sourceMember,
        (clockRead b.1 b.2).trans ((congrArg whole.events.eventTime matched).trans clock)⟩
  have sameList := candidateOrdered.eq_of_mem_iff actualOrdered timeMembers
  have member : atom.1 ∈ segment.atoms := (sourceMembership atom.1).mpr
    ⟨atom.2, (ambient.incidence.mem_atomsOnLine _ _).mpr ⟨port, portAtom, portOwner⟩⟩
  have sameClock : candidateTime atom.1 = whole.events.eventTime atom.1 :=
    (List.map_inj_left.mp sameList) atom.1 member
  have identity : (events atom).1 = atom.1 :=
    whole.eventTime_injective_of_isCMolecule onlyC ((clockRead atom.1 atom.2).symm.trans sameClock)
  refine ⟨identity, ?_⟩
  exact (atomEquivActualCompleted_time admissible relative whole onlyC bounded atom).symm.trans
    (congrArg whole.events.eventTime identity)

/-- ONE original physical-input conull set fixes the literal original
clock of every retained atom on every earlier-anchored line of every
relative candidate, including its clipped final layer. -/
theorem ae_actualReduction_anchored_line_clocks
    {d : ℕ} {ambient : MoleculeData} (wf : ambient.WellFormed) (onlyC : ambient.IsCMolecule)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d ambient.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d ambient.incidence.lineCount)
        (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1),
        gamma 0 = initial → AdmissibleTrajectory epsilon gamma →
          ∀ query : ℝ≥0, query ≤ associatedTransportTime ambient tau.1 →
            ∀ (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
                (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query)
              (completed : AtomSubmolecule ambient)
              (relative : CompletedPrescribedCandidateSubmoleculeRealization whole.lineParticleEquiv candidate completed)
              (line : ambient.incidence.Line) (earlyAtom : ambient.incidence.Atom),
              ambient.incidence.AtomOnLine earlyAtom line →
              (ambient.layers.atomLayer earlyAtom).1 - ambient.layers.bounds.ellLo + 1 <
                candidate.data.layers.bounds.ellHi →
              ∀ atom : RetainedSubmoleculeAtom ambient completed,
                ambient.incidence.AtomOnLine atom.1 line →
                candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv atom) =
                  whole.events.eventTime atom.1 := by
  filter_upwards [wf.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
    wf.linePathWellFormed wf.definition73AtomBranchPresentationFamily hd positive tau] with initial generic
  intro gamma whole initialized admissible query bounded candidate completed relative line earlyAtom earlyOn early atom onLine
  exact (actual_identity_and_clock_on_early_line admissible relative whole onlyC bounded
    (generic gamma whole initialized).2.1 rfl line earlyAtom earlyOn early atom onLine).2

end
end Boltzmann.Molecule.Definition317RelativeAnchoredLineClocks
