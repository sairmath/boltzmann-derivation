module

public import Boltzmann.Molecule.Isomorphism
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance

/-!
# Exact all-edge regular-state transport under incidence isomorphism

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.7 and 3.22,
printed pages 25--27 and 32--33; Definition 7.3 and equations (7.5)--(7.8),
printed pages 64--67. These are explicit bridges for the existing carriers,
not a replacement definition or a termwise inference from total mass.
Actual physical labels, initial-link boundary choices, signed atom clocks,
whole strict D, original minus shifts and the E-star normalization remain.
The associated-integral conclusions are regular-only and integrate all
bottom ends. No unrestricted Delta, physical-prescription or full
Proposition 7.5 closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidenceIso

open Classical MeasureTheory

noncomputable section

variable {source target : RawIncidence} {d : ℕ}

/-- The exact original all-edge/real-time carrier renaming. No fixed edge,
empty end or atom time is discarded. -/
def definition73RealStateMeasurableEquiv (iso : RawIncidenceIso source target) (d : ℕ) :
    Definition73AllEdgeRealAssociatedVariables d source ≃ᵐ
      Definition73AllEdgeRealAssociatedVariables d target :=
  (MeasurableEquiv.piCongrLeft (fun _ : target.Edge => Boltzmann.PhasePoint d)
    iso.edgeEquiv).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ : target.Atom => ℝ) iso.atomEquiv)

/-- Every actual edge phase, including fixed and empty ends, is retained. -/
theorem definition73RealStateMeasurableEquiv_phase
    (iso : RawIncidenceIso source target)
    (state : Definition73AllEdgeRealAssociatedVariables d source) (edge : source.Edge) :
    (iso.definition73RealStateMeasurableEquiv d state).1 (iso.edgeEquiv edge) =
      state.1 edge :=
  MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : target.Edge => Boltzmann.PhasePoint d) iso.edgeEquiv state.1 edge

/-- Every atom retains its actual signed real clock. -/
theorem definition73RealStateMeasurableEquiv_time
    (iso : RawIncidenceIso source target)
    (state : Definition73AllEdgeRealAssociatedVariables d source) (atom : source.Atom) :
    (iso.definition73RealStateMeasurableEquiv d state).2 (iso.atomEquiv atom) =
      state.2 atom :=
  MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : target.Atom => ℝ) iso.atomEquiv state.2 atom

private theorem port_mem_iff (iso : RawIncidenceIso source target)
    (atom : source.Atom) (side : Side) (port : source.Port) :
    iso.portEquiv port ∈ target.portsAtAtomOnSide (iso.atomEquiv atom) side ↔
      port ∈ source.portsAtAtomOnSide atom side := by
  rw [target.mem_portsAtAtomOnSide, source.mem_portsAtAtomOnSide,
    iso.portAtom_map, iso.portSide_map]
  exact and_congr iso.atomEquiv.injective.eq_iff Iff.rfl

/-- Transport the four genuine ordered ports, their serial pairing and
exhaustivity through the existing exact incidence isomorphism. -/
def definition73TransportAtomBranchPresentation
    (iso : RawIncidenceIso source target) {atom : source.Atom}
    (presentation : source.Definition73AtomBranchPresentation atom) :
    target.Definition73AtomBranchPresentation (iso.atomEquiv atom) := by
  have bottomFirst := (port_mem_iff iso atom .bottom presentation.bottomFirst).mpr
    presentation.bottomFirst_mem
  have bottomSecond := (port_mem_iff iso atom .bottom presentation.bottomSecond).mpr
    presentation.bottomSecond_mem
  have topFirst := (port_mem_iff iso atom .top presentation.topFirst).mpr
    presentation.topFirst_mem
  have topSecond := (port_mem_iff iso atom .top presentation.topSecond).mpr
    presentation.topSecond_mem
  have owner (port : source.Port) :
      target.lineOfEdge (target.portEdge (iso.portEquiv port)) =
        iso.lineEquiv (source.lineOfEdge (source.portEdge port)) := by
    rw [iso.portEdge_map, iso.lineOfEdge_map]
  have exhaustive (side : Side) (first second : source.Port)
      (hexhaustive : ∀ port : source.Port,
        port ∈ source.portsAtAtomOnSide atom side → port = first ∨ port = second) :
      ∀ port : target.Port,
        port ∈ target.portsAtAtomOnSide (iso.atomEquiv atom) side →
          port = iso.portEquiv first ∨ port = iso.portEquiv second := by
    intro port member
    obtain ⟨original, rfl⟩ := iso.portEquiv.surjective port
    rcases hexhaustive original ((port_mem_iff iso atom side original).mp member) with eq | eq
    · exact Or.inl (congrArg iso.portEquiv eq)
    · exact Or.inr (congrArg iso.portEquiv eq)
  refine
    { bottomFirst := iso.portEquiv presentation.bottomFirst
      bottomSecond := iso.portEquiv presentation.bottomSecond
      topFirst := iso.portEquiv presentation.topFirst
      topSecond := iso.portEquiv presentation.topSecond
      bottomFirst_mem := bottomFirst
      bottomSecond_mem := bottomSecond
      topFirst_mem := topFirst
      topSecond_mem := topSecond
      bottomFirst_ne_second := fun eq => presentation.bottomFirst_ne_second
        (iso.portEquiv.injective eq)
      topFirst_ne_second := fun eq => presentation.topFirst_ne_second
        (iso.portEquiv.injective eq)
      first_serial := ⟨bottomFirst, topFirst, ?_⟩
      second_serial := ⟨bottomSecond, topSecond, ?_⟩
      bottom_exhaustive := exhaustive .bottom _ _ presentation.bottom_exhaustive
      top_exhaustive := exhaustive .top _ _ presentation.top_exhaustive }
  · rw [owner, owner, presentation.first_serial.2.2]
  · rw [owner, owner, presentation.second_serial.2.2]

/-- Incoming and outgoing phases retain the same physical branch order. -/
theorem definition73TransportAtomBranchPresentation_phasePairs
    (iso : RawIncidenceIso source target) {atom : source.Atom}
    (presentation : source.Definition73AtomBranchPresentation atom)
    (state : Definition73AllEdgeRealAssociatedVariables d source) :
    (iso.definition73TransportAtomBranchPresentation presentation).incomingPhasePair
        (iso.definition73RealStateMeasurableEquiv d state).1 =
      presentation.incomingPhasePair state.1 ∧
    (iso.definition73TransportAtomBranchPresentation presentation).outgoingPhasePair
        (iso.definition73RealStateMeasurableEquiv d state).1 =
      presentation.outgoingPhasePair state.1 := by
  constructor <;>
    simp only [RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair,
      RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair,
      definition73TransportAtomBranchPresentation, iso.portEdge_map,
      iso.definition73RealStateMeasurableEquiv_phase]

/-- Exact pointwise equivalence of the complete original contact equations,
not a termwise inference from equal kernel mass. -/
theorem mem_definition73RegularContactStateSet_transport_iff
    (iso : RawIncidenceIso source target) {atom : source.Atom}
    (presentation : source.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source) :
    iso.definition73RealStateMeasurableEquiv d state ∈
        (iso.definition73TransportAtomBranchPresentation presentation).definition73RegularContactStateSet
          epsilon ↔
      state ∈ presentation.definition73RegularContactStateSet epsilon := by
  have phases := iso.definition73TransportAtomBranchPresentation_phasePairs presentation state
  simp only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    Set.mem_ofPred_eq, phases.1, phases.2,
    iso.definition73RealStateMeasurableEquiv_time, iso.atomKind_map]

/-- Any independently chosen genuine target presentation family defines
the same regular states under exact renaming. Target well-formedness and
presentation matching are derived, not extra input data. -/
theorem all_mem_definition73RegularContactStateSet_transport_iff
    (iso : RawIncidenceIso source target) (hpath : source.LinePathWellFormed)
    (sourcePresentations : source.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d source) :
    (∀ atom, iso.definition73RealStateMeasurableEquiv d state ∈
      (targetPresentations atom).definition73RegularContactStateSet epsilon) ↔
    (∀ atom, state ∈ (sourcePresentations atom).definition73RegularContactStateSet epsilon) := by
  have same (atom : source.Atom) :
      iso.definition73RealStateMeasurableEquiv d state ∈
          (targetPresentations (iso.atomEquiv atom)).definition73RegularContactStateSet epsilon ↔
        state ∈ (sourcePresentations atom).definition73RegularContactStateSet epsilon := by
    rw [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
      (iso.linePathWellFormed hpath) (targetPresentations (iso.atomEquiv atom))
      (iso.definition73TransportAtomBranchPresentation (sourcePresentations atom)) epsilon]
    exact iso.mem_definition73RegularContactStateSet_transport_iff
      (sourcePresentations atom) epsilon state
  constructor
  · intro regular atom
    exact (same atom).mp (regular (iso.atomEquiv atom))
  · intro regular atom
    obtain ⟨original, rfl⟩ := iso.atomEquiv.surjective atom
    exact (same original).mpr (regular original)

end

end Boltzmann.Molecule.RawIncidenceIso
