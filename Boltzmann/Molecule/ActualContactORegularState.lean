module

public import Boltzmann.Molecule.ActualContactOInsertion
public import Boltzmann.Molecule.Definition75RetainedAtomPresentation
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance

/-!
# The genuine regular associated state of one forward O insertion

The original strict incoming contact produces the new O contact equations.
Every retained atom reads its original four phases and clock through the
actual creation certificate. Thus regularity of the expanded state is a
conclusion, for any genuine presentation family. The full strict time domain
uses the original cells and physical contact window. Neither a target state
regularity hypothesis nor a source-to-BODY implication is used.

This is the forward source producer needed by the extra-O term in (5.85).
The actual contact coverage, its almost-everywhere qualifications, signed
residual and quantitative majorant remain separate necessary consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualContactORegularState

open Classical Set ActualContactOInsertion
open RawIncidence.Definition73AtomBranchPresentation
open scoped NNReal

noncomputable section

/-- Copy the original phases onto both split halves and keep every old
clock, with precisely the physical contact clock at the new O atom. -/
def extendedState {d : ℕ} (source : MoleculeData)
    (edges : Fin 2 → source.incidence.Edge)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (q : ℝ≥0) : Definition73AllEdgeRealAssociatedVariables d (raw source edges) :=
  (extendedPhases source edges state.1, extendedTimes source edges state.2 q)

private theorem insertedPresentation {source target : MoleculeData}
    (created : OCreation source target) :
    ∃ presentation : target.incidence.Definition73AtomBranchPresentation created.site.atom,
      target.incidence.portEdge presentation.bottomFirst = created.site.first.lower ∧
      target.incidence.portEdge presentation.bottomSecond = created.site.second.lower ∧
      target.incidence.portEdge presentation.topFirst = created.site.first.upper ∧
      target.incidence.portEdge presentation.topSecond = created.site.second.upper := by
  obtain ⟨bottomFirst, bottomFirstMember, bottomFirstEdge⟩ := created.site.first.serial.1
  obtain ⟨bottomSecond, bottomSecondMember, bottomSecondEdge⟩ := created.site.second.serial.1
  obtain ⟨topFirst, topFirstMember, topFirstEdge⟩ := created.site.first.serial.2.1
  obtain ⟨topSecond, topSecondMember, topSecondEdge⟩ := created.site.second.serial.2.1
  have bottomDifferent : bottomFirst ≠ bottomSecond := by
    intro equal
    exact created.site.first_lower_ne_second_lower
      (bottomFirstEdge.symm.trans ((congrArg target.incidence.portEdge equal).trans bottomSecondEdge))
  have topDifferent : topFirst ≠ topSecond := by
    intro equal
    exact created.site.first_upper_ne_second_upper
      (topFirstEdge.symm.trans ((congrArg target.incidence.portEdge equal).trans topSecondEdge))
  have bottomPair : ({bottomFirst, bottomSecond} : Finset target.incidence.Port) =
      target.incidence.bottomPortsAt created.site.atom := by
    apply Finset.eq_of_subset_of_card_le
    · intro port member
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl
      · exact bottomFirstMember
      · exact bottomSecondMember
    · rw [created.sourceWellFormed.atomsHaveTwoBottomPorts]
      rw [Finset.card_pair bottomDifferent]
  have topPair : ({topFirst, topSecond} : Finset target.incidence.Port) =
      target.incidence.topPortsAt created.site.atom := by
    apply Finset.eq_of_subset_of_card_le
    · intro port member
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl
      · exact topFirstMember
      · exact topSecondMember
    · rw [created.sourceWellFormed.atomsHaveTwoTopPorts]
      rw [Finset.card_pair topDifferent]
  refine ⟨{
    bottomFirst := bottomFirst
    bottomSecond := bottomSecond
    topFirst := topFirst
    topSecond := topSecond
    bottomFirst_mem := bottomFirstMember
    bottomSecond_mem := bottomSecondMember
    topFirst_mem := topFirstMember
    topSecond_mem := topSecondMember
    bottomFirst_ne_second := bottomDifferent
    topFirst_ne_second := topDifferent
    first_serial := ?_
    second_serial := ?_
    bottom_exhaustive := ?_
    top_exhaustive := ?_
  }, bottomFirstEdge, bottomSecondEdge, topFirstEdge, topSecondEdge⟩
  · refine ⟨bottomFirstMember, topFirstMember, ?_⟩
    simpa only [bottomFirstEdge, topFirstEdge] using created.site.first.serial.2.2
  · refine ⟨bottomSecondMember, topSecondMember, ?_⟩
    simpa only [bottomSecondEdge, topSecondEdge] using created.site.second.serial.2.2
  · intro port member
    rw [← bottomPair] at member
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  · intro port member
    rw [← topPair] at member
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member

variable {d : ℕ} (source : MoleculeData) (edges : Fin 2 → source.incidence.Edge)
  (sourceWellFormed : source.WellFormed) (full : source.IsFull)
  (linkFree : source.incidence.linkCount = 0)
  (singleLayer : source.layers.bounds.ellLo = source.layers.bounds.ellHi)
  (different : edges 0 ≠ edges 1)
  (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) (q : ℝ≥0)
  (order : ∀ parent child, source.incidence.Parent parent child → state.2 child < state.2 parent)
  (cells : ∀ i, q ∈ definition73EdgeTimeCell state.2 (edges i))
  (upperStrict : ∀ i atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) →
    (q : ℝ) < state.2 atom)

private abbrev actualCreation := creation source edges sourceWellFormed full linkFree
  singleLayer different state.2 q order cells upperStrict

private theorem retained_regular
    (original : source.incidence.Definition73AtomBranchPresentationFamily)
    (expanded : (raw source edges).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (regular : ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon)
    (atom : source.incidence.Atom) :
    extendedState source edges state q ∈
      (expanded ((actualCreation source edges sourceWellFormed full linkFree singleLayer
        different state q order cells upperStrict).atomEquiv.symm atom).1).definition73RegularContactStateSet epsilon := by
  let created := actualCreation source edges sourceWellFormed full linkFree singleLayer
    different state q order cells upperStrict
  let phases : Definition73AllEdgePhaseConfiguration d (data source edges linkFree).incidence :=
    extendedPhases source edges state.1
  let clocks : Definition73RealAtomTimes (data source edges linkFree).incidence :=
    extendedTimes source edges state.2 q
  let expandedData : (data source edges linkFree).incidence.Definition73AtomBranchPresentationFamily := expanded
  let pulled := created.pullbackDefinition73AtomBranchPresentation (original atom)
  have portReader (port : source.incidence.Port) :
      phases ((data source edges linkFree).incidence.portEdge (created.portEquiv.symm port).1) =
        state.1 (source.incidence.portEdge port) := by
    change state.1 (created.edgeMap ((data source edges linkFree).incidence.portEdge
      (created.portEquiv.symm port).1)) = state.1 (source.incidence.portEdge port)
    exact congrArg state.1 ((created.portEdge_map (created.portEquiv.symm port)).symm.trans
      (congrArg source.incidence.portEdge (created.portEquiv.apply_symm_apply port)))
  have incoming : pulled.incomingPhasePair phases = (original atom).incomingPhasePair state.1 :=
    Prod.ext (portReader (original atom).bottomFirst) (portReader (original atom).bottomSecond)
  have outgoing : pulled.outgoingPhasePair phases = (original atom).outgoingPhasePair state.1 :=
    Prod.ext (portReader (original atom).topFirst) (portReader (original atom).topSecond)
  have clock : clocks (created.atomEquiv.symm atom).1 = state.2 atom := by
    have read := creation_retained_clock source edges sourceWellFormed full linkFree
      singleLayer different state.2 q order cells upperStrict (created.atomEquiv.symm atom)
    change clocks (created.atomEquiv.symm atom).1 =
      state.2 (created.atomEquiv (created.atomEquiv.symm atom)) at read
    rw [Equiv.apply_symm_apply] at read
    exact read
  have kind : (data source edges linkFree).incidence.atomKind (created.atomEquiv.symm atom).1 =
      source.incidence.atomKind atom := by
    simpa only [Equiv.apply_symm_apply] using (created.atomKind_map (created.atomEquiv.symm atom)).symm
  have pulledRegular : (phases, clocks) ∈ pulled.definition73RegularContactStateSet epsilon := by
    change clocks (created.atomEquiv.symm atom).1 ∈ definition73IncomingTimes
        ((pulled.incomingPhasePair phases).1.1 - (pulled.incomingPhasePair phases).2.1)
        ((pulled.incomingPhasePair phases).1.2 - (pulled.incomingPhasePair phases).2.2) ∧
      ‖(pulled.incomingPhasePair phases).1.1 - (pulled.incomingPhasePair phases).2.1 +
        clocks (created.atomEquiv.symm atom).1 •
          ((pulled.incomingPhasePair phases).1.2 - (pulled.incomingPhasePair phases).2.2)‖ = epsilon ∧
      pulled.outgoingPhasePair phases = definition73SerialOutput
        ((data source edges linkFree).incidence.atomKind (created.atomEquiv.symm atom).1)
        epsilon (clocks (created.atomEquiv.symm atom).1, pulled.incomingPhasePair phases)
    rw [incoming, outgoing, clock, kind]
    exact regular atom
  have equality := definition73RegularContactStateSet_eq_of_presentation (d := d)
    created.sourceWellFormed.linePathWellFormed pulled
    (expandedData (created.atomEquiv.symm atom).1) epsilon
  exact (congrArg (fun states : Set (Definition73AllEdgeRealAssociatedVariables d
    (data source edges linkFree).incidence) => (phases, clocks) ∈ states) equality).mp pulledRegular

include sourceWellFormed full linkFree singleLayer different order cells upperStrict in
/-- The original incoming affine contact produces all actual regular
equations of the expanded associated state, including the inserted O.
Only original regularity and the physical strict contact are inputs. -/
theorem all_regular
    (original : source.incidence.Definition73AtomBranchPresentationFamily)
    (expanded : (raw source edges).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (regular : ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon)
    (incoming : (q : ℝ) ∈ definition73IncomingTimes
      ((state.1 (edges 0)).1 - (state.1 (edges 1)).1)
      ((state.1 (edges 0)).2 - (state.1 (edges 1)).2))
    (radius : ‖(state.1 (edges 0)).1 - (state.1 (edges 1)).1 +
      (q : ℝ) • ((state.1 (edges 0)).2 - (state.1 (edges 1)).2)‖ = epsilon) :
    ∀ atom, extendedState source edges state q ∈
      (expanded atom).definition73RegularContactStateSet epsilon := by
  let created := actualCreation source edges sourceWellFormed full linkFree singleLayer
    different state q order cells upperStrict
  have firstSelected : created.firstReplacement = edges 0 :=
    creation_first_selected source edges sourceWellFormed full linkFree singleLayer different
      state.2 q order cells upperStrict
  have secondSelected : created.secondReplacement = edges 1 :=
    creation_second_selected source edges sourceWellFormed full linkFree singleLayer different
      state.2 q order cells upperStrict
  let phases : Definition73AllEdgePhaseConfiguration d (data source edges linkFree).incidence :=
    extendedPhases source edges state.1
  let clocks : Definition73RealAtomTimes (data source edges linkFree).incidence :=
    extendedTimes source edges state.2 q
  let expandedData : (data source edges linkFree).incidence.Definition73AtomBranchPresentationFamily := expanded
  intro atom
  by_cases inserted : atom = created.site.atom
  · subst atom
    obtain ⟨presentation, firstLower, secondLower, firstUpper, secondUpper⟩ :=
      insertedPresentation created
    have inputReader : presentation.incomingPhasePair phases =
        (state.1 (edges 0), state.1 (edges 1)) := by
      apply Prod.ext
      · change state.1 (created.edgeMap ((data source edges linkFree).incidence.portEdge presentation.bottomFirst)) = _
        rw [firstLower, created.edgeMap_first_lower, firstSelected]
      · change state.1 (created.edgeMap ((data source edges linkFree).incidence.portEdge presentation.bottomSecond)) = _
        rw [secondLower, created.edgeMap_second_lower, secondSelected]
    have outputReader : presentation.outgoingPhasePair phases =
        (state.1 (edges 0), state.1 (edges 1)) := by
      apply Prod.ext
      · change state.1 (created.edgeMap ((data source edges linkFree).incidence.portEdge presentation.topFirst)) = _
        rw [firstUpper, created.edgeMap_first_upper, firstSelected]
      · change state.1 (created.edgeMap ((data source edges linkFree).incidence.portEdge presentation.topSecond)) = _
        rw [secondUpper, created.edgeMap_second_upper, secondSelected]
    have clock : clocks created.site.atom = (q : ℝ) :=
      creation_clock_readback source edges sourceWellFormed full linkFree singleLayer
        different state.2 q order cells upperStrict
    have active : (phases, clocks) ∈ presentation.definition73RegularContactStateSet epsilon := by
      change clocks created.site.atom ∈ definition73IncomingTimes
          ((presentation.incomingPhasePair phases).1.1 - (presentation.incomingPhasePair phases).2.1)
          ((presentation.incomingPhasePair phases).1.2 - (presentation.incomingPhasePair phases).2.2) ∧
        ‖(presentation.incomingPhasePair phases).1.1 - (presentation.incomingPhasePair phases).2.1 +
          clocks created.site.atom •
            ((presentation.incomingPhasePair phases).1.2 - (presentation.incomingPhasePair phases).2.2)‖ = epsilon ∧
        presentation.outgoingPhasePair phases = definition73SerialOutput
          ((data source edges linkFree).incidence.atomKind created.site.atom) epsilon
          (clocks created.site.atom, presentation.incomingPhasePair phases)
      rw [inputReader, outputReader, clock, created.site.isO]
      exact ⟨incoming, radius, rfl⟩
    have equality := definition73RegularContactStateSet_eq_of_presentation (d := d)
      created.sourceWellFormed.linePathWellFormed presentation (expandedData created.site.atom) epsilon
    exact (congrArg (fun states : Set (Definition73AllEdgeRealAssociatedVariables d
      (data source edges linkFree).incidence) => (phases, clocks) ∈ states) equality).mp active
  · let retained : RetainedODeletionAtom created.site := ⟨atom, inserted⟩
    have same : (created.atomEquiv.symm (created.atomEquiv retained)).1 = atom :=
      congrArg Subtype.val (created.atomEquiv.symm_apply_apply retained)
    have retainedRegular := retained_regular source edges sourceWellFormed full linkFree singleLayer different
      state q order cells upperStrict original expanded epsilon regular (created.atomEquiv retained)
    exact (congrArg (fun oldAtom : (raw source edges).Atom =>
      extendedState source edges state q ∈ (expanded oldAtom).definition73RegularContactStateSet epsilon)
      same).mp retainedRegular

include different cells upperStrict in
/-- The same original strict layer and parent domain holds after insertion;
the old clocks are unchanged and the new physical clock has its true window. -/
theorem whole_domain (tau : PositiveLayerWidth)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
    (newWindow : (((source.layers.bounds.top).1 : ℝ) - 1) * (tau.1 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < ((source.layers.bounds.top).1 : ℝ) * (tau.1 : ℝ)) :
    (extendedState source edges state q).2 ∈
      definition73RealAssociatedTimeDomain (data source edges linkFree).layers tau :=
  extendedTimes_mem_wholeD source edges linkFree different tau state.2 q domain cells upperStrict newWindow

/-- A real regular extension inside the whole domain, retaining every
original bottom and top reader through the actual creation end bijections.
These exact readers supply the same whole input and physical root test in
the subsequent regular-extension set comparison. -/
theorem regular_extension
    (original : source.incidence.Definition73AtomBranchPresentationFamily)
    (expanded : (raw source edges).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (regular : ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon)
    (incoming : (q : ℝ) ∈ definition73IncomingTimes
      ((state.1 (edges 0)).1 - (state.1 (edges 1)).1)
      ((state.1 (edges 0)).2 - (state.1 (edges 1)).2))
    (radius : ‖(state.1 (edges 0)).1 - (state.1 (edges 1)).1 +
      (q : ℝ) • ((state.1 (edges 0)).2 - (state.1 (edges 1)).2)‖ = epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
    (newWindow : (((source.layers.bounds.top).1 : ℝ) - 1) * (tau.1 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < ((source.layers.bounds.top).1 : ℝ) * (tau.1 : ℝ)) :
    let created := actualCreation source edges sourceWellFormed full linkFree singleLayer
      different state q order cells upperStrict
    ∃ actual : Definition73AllEdgeRealAssociatedVariables d (raw source edges),
      (∀ atom, actual ∈ (expanded atom).definition73RegularContactStateSet epsilon) ∧
      actual.2 ∈ definition73RealAssociatedTimeDomain (data source edges linkFree).layers tau ∧
      (∀ bottom : (raw source edges).BottomEnd,
        actual.1 bottom.1 = state.1 (created.bottomEndEquiv bottom).1) ∧
      (∀ top : (raw source edges).TopEnd,
        actual.1 top.1 = state.1 (created.topEndEquiv top).1) := by
  refine ⟨extendedState source edges state q,
    all_regular source edges sourceWellFormed full linkFree singleLayer different state q
      order cells upperStrict original expanded epsilon regular incoming radius,
    whole_domain source edges linkFree different state q cells upperStrict tau domain newWindow,
    ?_, ?_⟩
  · exact creation_bottom_phase source edges sourceWellFormed full linkFree singleLayer
      different state.2 q order cells upperStrict state.1
  · exact creation_top_phase source edges sourceWellFormed full linkFree singleLayer
      different state.2 q order cells upperStrict state.1

end
end Boltzmann.Molecule.ActualContactORegularState
