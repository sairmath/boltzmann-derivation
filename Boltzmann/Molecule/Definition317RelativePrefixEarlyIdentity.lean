module

public import Boltzmann.Molecule.SubmoleculeParentTransport
public import Boltzmann.Molecule.Definition317RelativePrefixEarlyCoverage
public import Boltzmann.Molecule.Definition317RelativeActualPrefixPairs
public import Boltzmann.Molecule.EnabledNextCollisionAtomUnique

/-!
# Literal original atom identities before the final clipped layer

The arbitrary relative candidate contains all earlier layers. Its genuine
induced incidence therefore retains every descendant path below an early
atom. Strict candidate clocks preserve those paths. Induction on the finite
physical event order and uniqueness of an enabled atom for a given pair
then fixes the exact original identity of every early matched atom.
This theorem asserts identity only in earlier layers. The corrected
relative predicate excludes higher-layer aliases, while atom identities
inside the final partial layer require a separate argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativePrefixEarlyIdentity
open Classical Boltzmann.HardSphere Definition317RelativePrefixEarlyCoverage
open Definition317RelativeActualPrefixEvents Definition317RelativePrefixLayerReadback
open Definition317RelativeActualPrefixPairs
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
variable {labels : NormalizedLineLabeling ambient.incidence}
variable {gamma : RawTrajectory d ambient.incidence.lineCount}
variable (admissible : AdmissibleTrajectory epsilon gamma)
variable {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
  (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query}
variable {completed : AtomSubmolecule ambient}
variable (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
variable (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
variable (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau.1)
variable (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)

include relative in
private theorem early_of_precedes {lower upper : ambient.incidence.Atom}
    (related : ambient.incidence.Precedes lower upper)
    (early : (ambient.layers.atomLayer upper).1 - ambient.layers.bounds.ellLo + 1 <
      candidate.data.layers.bounds.ellHi) :
    (ambient.layers.atomLayer lower).1 - ambient.layers.bounds.ellLo + 1 <
      candidate.data.layers.bounds.ellHi := by
  have ordered := relative.submoleculeRealization.ambientWellFormed.layerWellFormed.atomLayer_le_of_precedes related
  omega

include admissible whole onlyC bounded domain in
/-- All proper original descendants of an early retained atom are retained
and have strictly earlier CANDIDATE clocks. Closure is derived from full
early-layer coverage and original layer monotonicity, never assumed. -/
theorem early_descendant_clock
    (upper : RetainedSubmoleculeAtom ambient completed)
    (early : (ambient.layers.atomLayer upper.1).1 - ambient.layers.bounds.ellLo + 1 <
      candidate.data.layers.bounds.ellHi)
    (lower : ambient.incidence.Atom) (related : ambient.incidence.Precedes lower upper.1) :
    ∃ retained : lower ∈ completed,
      candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv ⟨lower, retained⟩) <
        candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv upper) := by
  have allRetained (atom : ambient.incidence.Atom)
      (earlier : (ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo + 1 <
        candidate.data.layers.bounds.ellHi) : atom ∈ completed :=
    all_early_layers_mem admissible relative whole onlyC bounded domain atom earlier
  have order {a b : ambient.incidence.Atom} (path : ambient.incidence.Precedes b a) :
      ∀ (aMem : a ∈ completed) (bMem : b ∈ completed),
        (ambient.layers.atomLayer a).1 - ambient.layers.bounds.ellLo + 1 < candidate.data.layers.bounds.ellHi →
        candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv ⟨b, bMem⟩) <
          candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv ⟨a, aMem⟩) := by
    induction path using Relation.TransGen.trans_induction_on with
    | single step =>
      intro aMem bMem _earlier
      exact candidate.reduction.parent_time_order
        (relative.submoleculeRealization.parent_map ⟨_, aMem⟩ ⟨_, bMem⟩ step)
    | @trans a middle b first second firstOrder secondOrder =>
      intro aMem bMem earlier
      have middleEarly := early_of_precedes relative first earlier
      have middleMem := allRetained middle middleEarly
      exact (secondOrder middleMem bMem middleEarly).trans (firstOrder aMem middleMem earlier)
  have lowerEarly := early_of_precedes relative related early
  exact ⟨allRetained lower lowerEarly, order related upper.2 (allRetained lower lowerEarly) early⟩

private theorem intersects_of_endpoints
    (wf : ambient.WellFormed) (atom : ambient.incidence.Atom)
    (pair : DistinctParticlePair ambient.incidence.lineCount)
    (endpoints : pair.1 = Sym2.map labels (ambient.incidence.lineEndpoints wf.atomsHaveTwoBottomPorts atom)) :
    NormalizedParticlePairIntersectsAtAtom ambient labels pair atom := by
  let ports := ambient.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom
  refine ⟨ambient.incidence.lineOfEdge (ambient.incidence.portEdge ports.first),
    ambient.incidence.lineOfEdge (ambient.incidence.portEdge ports.second), ?_, ?_, ?_⟩
  · exact endpoints.trans (by simp only [RawIncidence.lineEndpoints, Sym2.map_mk, ports])
  · exact ⟨ports.first, ((ambient.incidence.mem_bottomPortsAt atom _).mp ports.first_mem).1, rfl⟩
  · exact ⟨ports.second, ((ambient.incidence.mem_bottomPortsAt atom _).mp ports.second_mem).1, rfl⟩

include domain in
/-- With the SAME original physical labeling, the arbitrary relative event
bijection fixes every literal original atom strictly below its final clipped
layer. This is derived eventwise by finite induction; no atom-identity or
intermediate completed-subset equality is supplied as a hypothesis. -/
theorem atomEquivActualCompleted_eq_self_of_early
    (named : whole.lineParticleEquiv = labels)
    (atom : RetainedSubmoleculeAtom ambient completed)
    (early : (ambient.layers.atomLayer atom.1).1 - ambient.layers.bounds.ellLo + 1 <
      candidate.data.layers.bounds.ellHi) :
    (atomEquivActualCompleted admissible relative whole onlyC bounded atom).1 = atom.1 := by
  let events := atomEquivActualCompleted admissible relative whole onlyC bounded
  let earlier : RetainedSubmoleculeAtom ambient completed → RetainedSubmoleculeAtom ambient completed → Prop :=
    fun first second => whole.events.eventTime (events first).1 < whole.events.eventTime (events second).1
  letI : IsTrans (RetainedSubmoleculeAtom ambient completed) earlier := ⟨fun _ _ _ => lt_trans⟩
  letI : Std.Irrefl earlier := ⟨fun _ => lt_irrefl _⟩
  have fixed : ∀ a : RetainedSubmoleculeAtom ambient completed,
      (ambient.layers.atomLayer a.1).1 - ambient.layers.bounds.ellLo + 1 < candidate.data.layers.bounds.ellHi →
        (events a).1 = a.1 := by
    intro a
    induction a using (Finite.wellFounded_of_trans_of_irrefl earlier).induction with
    | h a ih =>
      intro aEarly
      let time := whole.events.eventTime (events a).1
      have aNotPast : a.1 ∉ whole.completedBefore time := by
        intro past
        have less : whole.events.eventTime a.1 < time := by
          simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
            Finset.mem_univ, true_and] using past
        have matchedBefore : time < query := by
          change whole.events.eventTime (events a).1 < query
          simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
            Finset.mem_univ, true_and] using (events a).2
        have aPast : a.1 ∈ whole.completedBefore query := by
          simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
            Finset.mem_univ, true_and] using less.trans matchedBefore
        let b := events.symm ⟨a.1, aPast⟩
        have matched : (events b).1 = a.1 := congrArg Subtype.val (events.apply_symm_apply ⟨a.1, aPast⟩)
        have bEarly : (ambient.layers.atomLayer b.1).1 - ambient.layers.bounds.ellLo + 1 <
            candidate.data.layers.bounds.ellHi := by
          apply (atomEquivActualCompleted_earlyLayer admissible relative whole onlyC bounded domain b).1.mp
          change (ambient.layers.atomLayer (events b).1).1 - ambient.layers.bounds.ellLo + 1 < _
          rw [matched]
          exact aEarly
        have before : earlier b a := by change whole.events.eventTime (events b).1 < time; rw [matched]; exact less
        have bFixed := ih b before bEarly
        have same : b = a := Subtype.ext (bFixed.symm.trans matched)
        have aFixed : (events a).1 = a.1 := same ▸ matched
        have sameTime : whole.events.eventTime a.1 = time := (congrArg whole.events.eventTime aFixed).symm
        exact (lt_irrefl time) (sameTime ▸ less)
      have aReady : IsEnabledNextCollisionAtom ambient (whole.completedBefore time) a.1 := by
        refine ⟨onlyC a.1, aNotPast, ?_⟩
        intro lower proper
        obtain ⟨different, descendant⟩ := (mem_properDescendantsOf ambient a.1 lower).mp proper
        have path := ((ambient.incidence.isDescendant_iff_eq_or_precedes lower a.1).mp descendant).resolve_left different
        obtain ⟨retained, prior⟩ := early_descendant_clock admissible relative whole onlyC bounded domain a aEarly lower path
        let b : RetainedSubmoleculeAtom ambient completed := ⟨lower, retained⟩
        have before : earlier b a := by
          change whole.events.eventTime (events b).1 < whole.events.eventTime (events a).1
          rw [atomEquivActualCompleted_time admissible relative whole onlyC bounded b,
            atomEquivActualCompleted_time admissible relative whole onlyC bounded a]
          exact prior
        have bFixed := ih b before (early_of_precedes relative path aEarly)
        have past : whole.events.eventTime lower < time := by
          have read : whole.events.eventTime (events b).1 < time := before
          rwa [bFixed] at read
        simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
          Finset.mem_univ, true_and] using past
      let wf := relative.submoleculeRealization.ambientWellFormed
      let ports := ambient.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts a.1
      let pair := distinctParticlePair
        (labels (ambient.incidence.lineOfEdge (ambient.incidence.portEdge ports.first)))
        (labels (ambient.incidence.lineOfEdge (ambient.incidence.portEdge ports.second)))
        (fun equal => ports.lineOfPortEdge_ne wf.linePathWellFormed (labels.injective equal))
      have pairSource : pair.1 = Sym2.map labels
          (ambient.incidence.lineEndpoints wf.atomsHaveTwoBottomPorts a.1) := by
        simp only [pair, distinctParticlePair_val, RawIncidence.lineEndpoints, Sym2.map_mk, ports]
      have pairMatched : pair.1 = Sym2.map labels
          (ambient.incidence.lineEndpoints whole.moleculeWellFormed.atomsHaveTwoBottomPorts (events a).1) := by
        have endpoints := atomEquivActualCompleted_physicalEndpoints admissible relative whole onlyC bounded a
        rw [named] at endpoints
        exact pairSource.trans endpoints.symm
      exact wf.eq_of_enabledNextCollisionAtom_same_pair labels (whole.completedBefore time) pair
        (events a).1 a.1 (whole.isEnabledNextCollisionAtom_completedBefore ⟨(events a).1, onlyC _⟩) aReady
        (intersects_of_endpoints whole.moleculeWellFormed (events a).1 pair pairMatched)
        (intersects_of_endpoints wf a.1 pair pairSource)
  exact fixed atom early

end
end Boltzmann.Molecule.Definition317RelativePrefixEarlyIdentity
