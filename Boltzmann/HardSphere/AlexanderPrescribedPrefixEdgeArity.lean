module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixIncidenceLaws
public import Boltzmann.HardSphere.AlexanderPrescribedPrefixCutBonds

/-!
# Proved edge arities of the actual raw prefix

The target port fiber of each retained edge is genuinely equivalent to the
literal source ports whose atoms are retained. Internal bonds keep both
ports; an inherited nonempty end keeps its unique original port; a cut bond
keeps precisely its child-side top port; and vacant particle edges have no
ports. The arity conclusions are derived from these carriers, never stored
as replacement prefix-validity assumptions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

variable {data : MoleculeData} {completed : AtomSubmolecule data}

/-- The target ports at a retained edge correspond exactly to its literal
source ports based at retained atoms. -/
def edgePortEquiv (edge : RetainedSubmoleculeEdge data completed) :
    ↥((data.incidence.portsOfEdge edge.1).filter
      (fun port => data.incidence.portAtom port ∈ completed)) ≃
      ↥((incidence data completed).portsOfEdge (edgeNaming data completed (.inl edge))) where
  toFun port :=
    let retained : RetainedSubmoleculePort data completed := ⟨port.1, (Finset.mem_filter.mp port.2).2⟩
    ⟨portNaming data completed retained,
      ((incidence data completed).mem_portsOfEdge _ _).mpr
        ((portEdge_eq_retained_iff retained edge).mpr
          ((data.incidence.mem_portsOfEdge _ _).mp (Finset.mem_filter.mp port.2).1))⟩
  invFun port :=
    let retained := (portNaming data completed).symm port.1
    ⟨retained.1, Finset.mem_filter.mpr ⟨(data.incidence.mem_portsOfEdge _ _).mpr
      ((portEdge_eq_retained_iff retained edge).mp
        (by simpa only [retained, Equiv.apply_symm_apply] using
          ((incidence data completed).mem_portsOfEdge _ _).mp port.2)), retained.2⟩⟩
  left_inv port := by
    apply Subtype.ext
    exact congrArg (fun retained : RetainedSubmoleculePort data completed => retained.1)
      ((portNaming data completed).symm_apply_apply _)
  right_inv port := by
    apply Subtype.ext
    exact (portNaming data completed).apply_symm_apply port.1

/-- The retained-edge port count is a consequence of its actual fiber map. -/
theorem card_portsOfEdge_retained (edge : RetainedSubmoleculeEdge data completed) :
    ((incidence data completed).portsOfEdge (edgeNaming data completed (.inl edge))).card =
      ((data.incidence.portsOfEdge edge.1).filter
        (fun port => data.incidence.portAtom port ∈ completed)).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (edgePortEquiv edge)).symm

/-- Restrict the literal retained-edge port map to one specified temporal
side. Both the edge identity and the side are preserved and reflected. -/
def edgeSidePortEquiv (edge : RetainedSubmoleculeEdge data completed) (side : Side) :
    ↥((data.incidence.portsOfEdgeOnSide edge.1 side).filter
      (fun port => data.incidence.portAtom port ∈ completed)) ≃
      ↥((incidence data completed).portsOfEdgeOnSide
        (edgeNaming data completed (.inl edge)) side) where
  toFun port := by
    let retained : RetainedSubmoleculePort data completed := ⟨port.1, (Finset.mem_filter.mp port.2).2⟩
    have source := (data.incidence.mem_portsOfEdgeOnSide _ _ _).mp (Finset.mem_filter.mp port.2).1
    exact ⟨portNaming data completed retained,
      ((incidence data completed).mem_portsOfEdgeOnSide _ _ _).mpr
        ⟨(portEdge_eq_retained_iff retained edge).mpr source.1,
          (portSide_naming retained).trans source.2⟩⟩
  invFun port := by
    let retained := (portNaming data completed).symm port.1
    have named : portNaming data completed retained = port.1 :=
      (portNaming data completed).apply_symm_apply port.1
    have target := ((incidence data completed).mem_portsOfEdgeOnSide _ _ _).mp port.2
    exact ⟨retained.1, Finset.mem_filter.mpr
      ⟨(data.incidence.mem_portsOfEdgeOnSide _ _ _).mpr
        ⟨(portEdge_eq_retained_iff retained edge).mp (by simpa only [named] using target.1),
          (portSide_naming retained).symm.trans (by simpa only [named] using target.2)⟩,
        retained.2⟩⟩
  left_inv port := by
    apply Subtype.ext
    exact congrArg (fun retained : RetainedSubmoleculePort data completed => retained.1)
      ((portNaming data completed).symm_apply_apply _)
  right_inv port := by
    apply Subtype.ext
    exact (portNaming data completed).apply_symm_apply port.1

/-- Side-specific port counts follow from the side-preserving fiber map. -/
theorem card_portsOfEdgeOnSide_retained (edge : RetainedSubmoleculeEdge data completed) (side : Side) :
    ((incidence data completed).portsOfEdgeOnSide (edgeNaming data completed (.inl edge)) side).card =
      ((data.incidence.portsOfEdgeOnSide edge.1 side).filter
        (fun port => data.incidence.portAtom port ∈ completed)).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (edgeSidePortEquiv edge side)).symm

/-- Vacant particle edges have a literally empty port fiber. -/
theorem portsOfEdge_vacant_eq_empty (line : VacantLine data completed) :
    (incidence data completed).portsOfEdge (edgeNaming data completed (.inr line)) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro port member
  exact portEdge_ne_vacant port line
    (((incidence data completed).mem_portsOfEdge _ _).mp member)

private theorem internal_of_induced_bond {edge : data.incidence.Edge} {form : EdgeForm}
    (induced : AtomSubmoleculeInducedEdgeForm data completed edge form) (bond : form = .bond) :
    BondInternalToAtomSubmolecule data completed edge := by
  cases induced with
  | internalBond internal => exact internal
  | crossingBond => cases bond
  | inheritedEnd different _ => exact False.elim (different bond)

private theorem source_empty_of_induced_empty {edge : data.incidence.Edge} {form : EdgeForm}
    (induced : AtomSubmoleculeInducedEdgeForm data completed edge form) (empty : form = .emptyEnd) :
    data.incidence.edgeForm edge = .emptyEnd := by
  cases induced with
  | internalBond => cases empty
  | crossingBond => cases empty
  | inheritedEnd => exact empty

/-- Every target bond keeps the source's two ports, since all of its
source incidences are internal to the retained subset. -/
theorem bondsHaveTwoPorts (source : data.incidence.BondsHaveTwoPorts) :
    (incidence data completed).BondsHaveTwoPorts := by
  intro edge bond
  obtain ⟨raw, rfl⟩ := (edgeNaming data completed).surjective edge
  cases raw with
  | inr vacant =>
      have impossible := (edgeForm_vacant vacant).symm.trans bond
      cases impossible
  | inl retained =>
      have internal := internal_of_induced_bond (edgeForm_retained retained) bond
      rw [card_portsOfEdge_retained, Finset.filter_eq_self.mpr internal.2]
      exact source retained.1 internal.1

private theorem bond_sidePort_card (source : data.incidence.BondOrientationWellFormed)
    (edge : (incidence data completed).Edge)
    (bond : (incidence data completed).edgeForm edge = .bond) (side : Side) :
    ((incidence data completed).portsOfEdgeOnSide edge side).card = 1 := by
  obtain ⟨raw, rfl⟩ := (edgeNaming data completed).surjective edge
  cases raw with
  | inr vacant =>
      have impossible := (edgeForm_vacant vacant).symm.trans bond
      cases impossible
  | inl retained =>
      have internal := internal_of_induced_bond (edgeForm_retained retained) bond
      rw [card_portsOfEdgeOnSide_retained, Finset.filter_eq_self.mpr (fun port member =>
        internal.2 port ((data.incidence.mem_portsOfEdge _ _).mpr
          ((data.incidence.mem_portsOfEdgeOnSide _ _ _).mp member).1))]
      cases side with
      | bottom => exact source.bottomPort_card retained.1 internal.1
      | top => exact source.topPort_card retained.1 internal.1

/-- The constructed bonds inherit exactly one port on each temporal side. -/
theorem bondOrientationWellFormed (source : data.incidence.BondOrientationWellFormed) :
    (incidence data completed).BondOrientationWellFormed :=
  ⟨fun edge bond => bond_sidePort_card source edge bond .bottom,
    fun edge bond => bond_sidePort_card source edge bond .top⟩

/-- No retained incident edge can turn into an empty end. All target
empty ends are therefore the explicit zero-port vacant-particle edges. -/
theorem emptyEndsHaveNoPorts (source : data.incidence.EmptyEndsHaveNoPorts) :
    (incidence data completed).EmptyEndsHaveNoPorts := by
  intro edge empty
  obtain ⟨raw, rfl⟩ := (edgeNaming data completed).surjective edge
  cases raw with
  | inr vacant => rw [portsOfEdge_vacant_eq_empty]; rfl
  | inl retained =>
      have original := source_empty_of_induced_empty (edgeForm_retained retained) empty
      obtain ⟨port, incident, _inside⟩ := retained.2
      have noPorts := Finset.card_eq_zero.mp (source retained.1 original)
      have member := (data.incidence.mem_portsOfEdge _ _).mpr incident
      rw [noPorts] at member
      exact False.elim (Finset.notMem_empty port member)

private theorem inherited_retainedPorts_eq (source : data.incidence.NonemptyEndsHaveOnePort)
    (edge : RetainedSubmoleculeEdge data completed) {status : EndStatus}
    (form : data.incidence.edgeForm edge.1 = .nonemptyEnd status) :
    (data.incidence.portsOfEdge edge.1).filter
        (fun port => data.incidence.portAtom port ∈ completed) = data.incidence.portsOfEdge edge.1 := by
  obtain ⟨retained, incident, inside⟩ := edge.2
  have unique := Finset.card_eq_one_iff_existsUnique.mp (source edge.1 status form)
  apply Finset.filter_eq_self.mpr
  intro port member
  have same := unique.unique member ((data.incidence.mem_portsOfEdge _ _).mpr incident)
  exact same.symm ▸ inside

private theorem retained_nonemptyEnd_port_card
    {labels : NormalizedLineLabeling data.incidence}
    {word : List (Boltzmann.HardSphere.AlexanderBackwardPair data.incidence.lineCount)}
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (orientation : data.incidence.BondOrientationWellFormed)
    (source : data.incidence.NonemptyEndsHaveOnePort)
    (retained : RetainedSubmoleculeEdge data completed) {form : EdgeForm} {status : EndStatus}
    (induced : AtomSubmoleculeInducedEdgeForm data completed retained.1 form)
    (endForm : form = .nonemptyEnd status) :
    ((data.incidence.portsOfEdge retained.1).filter
      (fun port => data.incidence.portAtom port ∈ completed)).card = 1 := by
  cases induced with
  | internalBond => cases endForm
  | crossingBond crossing =>
      rw [crossingBond_retainedPorts_eq_singleton parsed orientation
        ⟨retained.1, crossing.1⟩ crossing]
      exact Finset.card_singleton _
  | inheritedEnd _ _ =>
      rw [inherited_retainedPorts_eq source retained endForm]
      exact source retained.1 status endForm

/-- Every nonempty prefix end has one actual port: either the inherited
source end port or the canonical top-side port of a crossing bond. -/
theorem nonemptyEndsHaveOnePort
    {labels : NormalizedLineLabeling data.incidence}
    {word : List (Boltzmann.HardSphere.AlexanderBackwardPair data.incidence.lineCount)}
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (orientation : data.incidence.BondOrientationWellFormed)
    (source : data.incidence.NonemptyEndsHaveOnePort) :
    (incidence data completed).NonemptyEndsHaveOnePort := by
  intro edge status endForm
  obtain ⟨raw, rfl⟩ := (edgeNaming data completed).surjective edge
  cases raw with
  | inr vacant =>
      have impossible := (edgeForm_vacant vacant).symm.trans endForm
      cases impossible
  | inl retained =>
      rw [card_portsOfEdge_retained]
      exact retained_nonemptyEnd_port_card parsed orientation source retained
        (edgeForm_retained retained) endForm

/-- All five raw arity laws are proved for the constructed parsed prefix.
The ambient well-formedness is the only molecule certificate input. -/
theorem arityWellFormed
    {labels : NormalizedLineLabeling data.incidence}
    {word : List (Boltzmann.HardSphere.AlexanderBackwardPair data.incidence.lineCount)}
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (source : data.WellFormed) : (incidence data completed).ArityWellFormed :=
  ⟨bondsHaveTwoPorts source.bondsHaveTwoPorts,
    nonemptyEndsHaveOnePort parsed source.bondOrientation source.nonemptyEndsHaveOnePort,
    emptyEndsHaveNoPorts source.emptyEndsHaveNoPorts,
    atomsHaveTwoTopPorts source.atomsHaveTwoTopPorts,
    atomsHaveTwoBottomPorts source.atomsHaveTwoBottomPorts⟩

end Boltzmann.Molecule.AlexanderPrescribedPrefix
