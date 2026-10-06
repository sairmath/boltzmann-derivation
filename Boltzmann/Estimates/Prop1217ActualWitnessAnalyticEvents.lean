module

public import Boltzmann.Estimates.Prop1217ActualPhysicalWitnessEvent
public import Boltzmann.Estimates.Prop1217ActualComponentDegreeReaders
public import Boltzmann.Estimates.Prop1217ActualCThreeMeasurableGain
public import Boltzmann.Estimates.Prop1217ActualOThreeMeasurableGain

/-!
# The transported witness satisfies the actual C/O analytic events

Convert owned-port inequalities to the literal edge events consumed by
the genuine native kernel bounds. Acyclicity proves distinctness of the
incident edges. For O atoms both unordered serial pairs and both forbidden
external edges are excluded on either actual fixed side.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

private theorem incident_port {M : RawIncidence} {atom : M.Atom} (p : M.Port)
    (owner : M.portAtom p = atom) : M.portEdge p ∈ M.edgesAtAtom atom :=
  (M.mem_edgesAtAtom atom (M.portEdge p)).mpr ⟨p, owner, rfl⟩

private theorem equal_ports {M : RawIncidence} (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) {atom : M.Atom} {p q : M.Port}
    (hp : M.portAtom p = atom) (hq : M.portAtom q = atom)
    (edges : M.portEdge p = M.portEdge q) : p = q :=
  M.portEdge_injOn_portsAtAtom path acyclic atom
    ((M.mem_portsAtAtom atom p).mpr hp) ((M.mem_portsAtAtom atom q).mpr hq) edges

/-- This is precisely the four-event set used by the actual C gain,
including the actual retained fixed edge on either side. -/
theorem q1217_three_port_event_implies_C_event
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {d : ℕ} (atom : M.Atom) (fixed : M.Port) (fixedOwner : M.portAtom fixed = atom)
    (r radius tstar : ℝ) (center : Position d)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (event : q1217ThreePortEvent atom fixed r radius tstar center state) :
    |state.2 atom - tstar| ≤ r ∨
      state ∈ OriginalWeakVelocityEvent.event atom r ∨
      (∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧ edge ≠ M.portEdge fixed ∧
        ‖(state.1 edge).1 - center‖ ≤ radius) ∨
      (∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧ edge' ∈ M.edgesAtAtom atom ∧
        edge ≠ edge' ∧ ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ radius) := by
  rcases event with time | velocity | external | position
  · exact Or.inl time
  · rcases velocity with ⟨p, q, hp, hq, different, _serial, close⟩
    exact Or.inr (Or.inl ⟨M.portEdge p, M.portEdge q,
      incident_port p hp, incident_port q hq,
      fun same => different (equal_ports path acyclic hp hq same), close⟩)
  · rcases external with ⟨p, hp, different, _serial, close⟩
    exact Or.inr (Or.inr (Or.inl ⟨M.portEdge p, incident_port p hp,
      fun same => different (equal_ports path acyclic hp fixedOwner same), close⟩))
  · rcases position with ⟨p, q, hp, hq, different, _serial, close⟩
    exact Or.inr (Or.inr (Or.inr ⟨M.portEdge p, M.portEdge q,
      incident_port p hp, incident_port q hq,
      fun same => different (equal_ports path acyclic hp hq same), close⟩))

private theorem serial_of_branch {M : RawIncidence} {atom : M.Atom} {p q : M.Port}
    (pair : M.Definition73SerialPairAt atom p q) : M.SerialPortsAt p q := by
  have bottom := (M.mem_bottomPortsAt atom p).mp pair.1
  have top := (M.mem_topPortsAt atom q).mp pair.2.1
  exact ⟨bottom.1.trans top.1.symm, by rw [bottom.2, top.2]; decide, pair.2.2⟩

private theorem legal_pair {M : RawIncidence} (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) {p q : M.Port}
    (hp : M.portAtom p = atom) (hq : M.portAtom q = atom)
    (different : p ≠ q) (nonserial : ¬ M.SerialPortsAt p q) :
    ActualOCompositeWeakEvent.legalPair presentation (M.portEdge p) (M.portEdge q) := by
  have differentEdges : M.portEdge p ≠ M.portEdge q :=
    fun same => different (equal_ports path acyclic hp hq same)
  have exclude (b t : M.Port) (pair : M.Definition73SerialPairAt atom b t) :
      ({M.portEdge p, M.portEdge q} : Finset M.Edge) ≠ {M.portEdge b, M.portEdge t} := by
    intro same
    have first : M.portEdge p = M.portEdge b ∨ M.portEdge p = M.portEdge t := by
      have member : M.portEdge p ∈ ({M.portEdge b, M.portEdge t} : Finset M.Edge) := by
        rw [← same]
        simp
      simpa only [Finset.mem_insert, Finset.mem_singleton] using member
    have second : M.portEdge q = M.portEdge b ∨ M.portEdge q = M.portEdge t := by
      have member : M.portEdge q ∈ ({M.portEdge b, M.portEdge t} : Finset M.Edge) := by
        rw [← same]
        simp
      simpa only [Finset.mem_insert, Finset.mem_singleton] using member
    have bOwner := ((M.mem_bottomPortsAt atom b).mp pair.1).1
    have tOwner := ((M.mem_topPortsAt atom t).mp pair.2.1).1
    rcases first with first | first <;> rcases second with second | second
    · exact differentEdges (first.trans second.symm)
    · have pEq := equal_ports path acyclic hp bOwner first
      have qEq := equal_ports path acyclic hq tOwner second
      exact nonserial (pEq ▸ qEq ▸ serial_of_branch pair)
    · have pEq := equal_ports path acyclic hp tOwner first
      have qEq := equal_ports path acyclic hq bOwner second
      exact nonserial (pEq ▸ qEq ▸ M.serialPortsAt_symm (serial_of_branch pair))
    · exact differentEdges (first.trans second.symm)
  exact ⟨differentEdges,
    by simpa only [presentation.bottomEdgeAtSlot_zero, presentation.topEdgeAtSlot_zero] using
      exclude presentation.bottomFirst presentation.topFirst presentation.first_serial,
    by simpa only [presentation.bottomEdgeAtSlot_one, presentation.topEdgeAtSlot_one] using
      exclude presentation.bottomSecond presentation.topSecond presentation.second_serial⟩

/-- The actual O event retains both serial-pair exclusions and excludes
both members of the fixed port's serial pair, for a top or bottom fixed port. -/
theorem q1217_three_port_event_implies_O_event
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {d : ℕ} (atom : M.Atom) (kind : M.atomKind atom = .O)
    (fixed : M.Port) (presentation : M.Definition73AtomBranchPresentation atom)
    (fixedSide : presentation.bottomPortAtSlot 0 = fixed ∨ presentation.topPortAtSlot 0 = fixed)
    (r radius tstar : ℝ) (center : Position d)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (event : q1217ThreePortEvent atom fixed r radius tstar center state) :
    state ∈ ActualOCompositeWeakEvent.event presentation r radius tstar center := by
  rcases event with time | velocity | external | position
  · exact Or.inl time
  · rcases velocity with ⟨p, q, hp, hq, different, nonserial, close⟩
    exact Or.inr (Or.inl ⟨M.portEdge p, M.portEdge q,
      incident_port p hp, incident_port q hq,
      legal_pair path acyclic presentation hp hq different (nonserial kind), close⟩)
  · rcases external with ⟨p, hp, different, nonserial, close⟩
    have bottomOwner := ((M.mem_bottomPortsAt atom presentation.bottomFirst).mp presentation.bottomFirst_mem).1
    have topOwner := ((M.mem_topPortsAt atom presentation.topFirst).mp presentation.topFirst_mem).1
    have joined := serial_of_branch presentation.first_serial
    have distinctBottom : p ≠ presentation.bottomFirst := by
      intro same
      rcases fixedSide with bottom | top
      · exact different (same.trans (presentation.bottomPortAtSlot_zero.symm.trans bottom))
      · have fixedEq : presentation.topFirst = fixed := presentation.topPortAtSlot_zero.symm.trans top
        apply nonserial kind
        rw [same, ← fixedEq]
        exact joined
    have distinctTop : p ≠ presentation.topFirst := by
      intro same
      rcases fixedSide with bottom | top
      · have fixedEq : presentation.bottomFirst = fixed := presentation.bottomPortAtSlot_zero.symm.trans bottom
        apply nonserial kind
        rw [same, ← fixedEq]
        exact M.serialPortsAt_symm joined
      · exact different (same.trans (presentation.topPortAtSlot_zero.symm.trans top))
    refine Or.inr (Or.inr (Or.inl ⟨M.portEdge p, incident_port p hp, ?_, ?_, close⟩))
    · rw [presentation.bottomEdgeAtSlot_zero]
      exact fun same => distinctBottom (equal_ports path acyclic hp bottomOwner same)
    · rw [presentation.topEdgeAtSlot_zero]
      exact fun same => distinctTop (equal_ports path acyclic hp topOwner same)
  · rcases position with ⟨p, q, hp, hq, different, nonserial, close⟩
    exact Or.inr (Or.inr (Or.inr ⟨M.portEdge p, M.portEdge q,
      incident_port p hp, incident_port q hq,
      legal_pair path acyclic presentation hp hq different (nonserial kind), close⟩))

private theorem component_inverse_serial
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (p q : target.incidence.Port) (serial : target.incidence.SerialPortsAt p q) :
    source.incidence.SerialPortsAt (R.portEquiv.symm p).val (R.portEquiv.symm q).val := by
  have edge (p : target.incidence.Port) :
      source.incidence.portEdge (R.portEquiv.symm p).val =
        (R.edgeEquiv.symm (target.incidence.portEdge p)).val := by
    have same : (R.portEquiv.symm p).edge = R.edgeEquiv.symm (target.incidence.portEdge p) := by
      apply R.edgeEquiv.injective
      rw [← R.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val same
  have line (e : target.incidence.Edge) :
      source.incidence.lineOfEdge (R.edgeEquiv.symm e).val =
        (R.lineEquiv.symm (target.incidence.lineOfEdge e)).val := by
    have same : (R.edgeEquiv.symm e).line R.sourceWellFormed =
        R.lineEquiv.symm (target.incidence.lineOfEdge e) := by
      apply R.lineEquiv.injective
      rw [← R.lineOfEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val same
  obtain ⟨ownerP, sideP, _⟩ := q1217_actual_component_port_readers R p
  obtain ⟨ownerQ, sideQ, _⟩ := q1217_actual_component_port_readers R q
  refine ⟨?_, ?_, ?_⟩
  · rw [ownerP, ownerQ, serial.1]
  · rw [← sideP, ← sideQ]
    exact serial.2.1
  · rw [edge, edge, line, line, serial.2.2]

/-- The actual complete-component restriction carries the transported
port event to exactly the carrier of the native Three kernel. Every port
of the retained atom is produced; no target phase or event is assumed. -/
theorem q1217_three_port_event_component
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    {d : ℕ} (atom : target.incidence.Atom) (fixed : target.incidence.Port)
    (r radius tstar : ℝ) (center : Position d)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (event : q1217ThreePortEvent (R.atomEquiv.symm atom).val
      (R.portEquiv.symm fixed).val r radius tstar center state) :
    q1217ThreePortEvent atom fixed r radius tstar center
      (R.pullbackAllEdgeRealAssociatedState state) := by
  let a := R.atomEquiv.symm atom
  let lift (p : source.incidence.Port) (hp : source.incidence.portAtom p = a.val) :=
    R.portEquiv (ComponentRestrictionConstruction.portAtRetainedAtom components a p hp)
  have read (p : source.incidence.Port) (hp : source.incidence.portAtom p = a.val) :
      (R.portEquiv.symm (lift p hp)).val = p :=
    congrArg Subtype.val (R.portEquiv.symm_apply_apply _)
  have owner (p : source.incidence.Port) (hp : source.incidence.portAtom p = a.val) :
      target.incidence.portAtom (lift p hp) = atom := by
    apply R.atomEquiv.symm.injective
    apply Subtype.ext
    rw [← (q1217_actual_component_port_readers R (lift p hp)).1, read p hp]
    exact hp
  have phase (p : source.incidence.Port) (hp : source.incidence.portAtom p = a.val) :
      (R.pullbackAllEdgeRealAssociatedState state).1 (target.incidence.portEdge (lift p hp)) =
        state.1 (source.incidence.portEdge p) := by
    change state.1 (R.edgeEquiv.symm
      (target.incidence.portEdge (R.portEquiv
        (ComponentRestrictionConstruction.portAtRetainedAtom components a p hp)))).val = _
    rw [R.portEdge_map, Equiv.symm_apply_apply]
    rfl
  have nativeKind : target.incidence.atomKind atom = source.incidence.atomKind a.val := by
    simpa only [a, Equiv.apply_symm_apply] using R.atomKind_map a
  have nonserial (p q : target.incidence.Port)
      (apart : source.incidence.atomKind a.val = .O →
        ¬ source.incidence.SerialPortsAt (R.portEquiv.symm p).val (R.portEquiv.symm q).val) :
      target.incidence.atomKind atom = .O → ¬ target.incidence.SerialPortsAt p q := by
    intro kind joined
    exact apart (nativeKind.symm.trans kind) (component_inverse_serial R p q joined)
  have pair (p q : source.incidence.Port)
      (hp : source.incidence.portAtom p = a.val) (hq : source.incidence.portAtom q = a.val)
      (different : p ≠ q)
      (apart : source.incidence.atomKind a.val = .O → ¬ source.incidence.SerialPortsAt p q)
      (f : PhasePoint d → Position d) (bound : ℝ)
      (close : ‖f (state.1 (source.incidence.portEdge p)) - f (state.1 (source.incidence.portEdge q))‖ ≤ bound) :
      ∃ p q : target.incidence.Port, target.incidence.portAtom p = atom ∧
        target.incidence.portAtom q = atom ∧ p ≠ q ∧
        (target.incidence.atomKind atom = .O → ¬ target.incidence.SerialPortsAt p q) ∧
        ‖f ((R.pullbackAllEdgeRealAssociatedState state).1 (target.incidence.portEdge p)) -
          f ((R.pullbackAllEdgeRealAssociatedState state).1 (target.incidence.portEdge q))‖ ≤ bound := by
    refine ⟨lift p hp, lift q hq, owner p hp, owner q hq, ?_, ?_, ?_⟩
    · intro same
      exact different ((read p hp).symm.trans
        ((congrArg (fun port => (R.portEquiv.symm port).val) same).trans (read q hq)))
    · apply nonserial
      rwa [read p hp, read q hq]
    · rw [phase p hp, phase q hq]
      exact close
  rcases event with time | velocity | external | position
  · exact Or.inl time
  · rcases velocity with ⟨p, q, hp, hq, different, apart, close⟩
    exact Or.inr (Or.inl (pair p q hp hq different apart Prod.snd _ close))
  · rcases external with ⟨p, hp, different, apart, close⟩
    refine Or.inr (Or.inr (Or.inl ⟨lift p hp, owner p hp, ?_, ?_, ?_⟩))
    · intro same
      exact different ((read p hp).symm.trans (congrArg (fun port => (R.portEquiv.symm port).val) same))
    · apply nonserial
      rwa [read p hp]
    · rw [phase p hp]
      exact close
  · rcases position with ⟨p, q, hp, hq, different, apart, close⟩
    exact Or.inr (Or.inr (Or.inr (pair p q hp hq different apart Prod.fst _ close)))

end

end Boltzmann.HardSphere
