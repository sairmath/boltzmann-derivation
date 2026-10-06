module

public import Boltzmann.Molecule.AllLineAtomPrefixRegularState
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite
public import Boltzmann.Molecule.Definition73EdgeOutputDecomposition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Literal local energy and boundary energy on a selected forest block

Locked arXiv:2408.07818v3, printed90--94, equations(9.83),(9.87),
(9.90),(9.96), and the alternating blocks of Figure17. The existing
all-line raw selected-atom constructor is used without changing its
atom, edge, port or particle-line naming. Its already constructed
ordered presentation supplies the exact original velocity pairs.

The velocity on a retained edge is its original velocity. A synthetic
empty edge keeps the original bottom-end velocity of its own original
line, as prescribed by the existing associated-state restriction.
Local energy and the relative input speed therefore transport exactly.

The final equality is an actual finite boundary ENERGY equality, on
either side. Its original-edge side includes BOTH inherited original
ends and actual crossing bonds. The latter have the constructor's
derived free-end form; they are not silently discarded. Synthetic empty
edges have no atomic incidence and hence do not contribute to this
incident-boundary sum, although they remain in the full raw carrier.

All statements hold for arbitrary selected atoms. In particular no
target LinePathWellFormed, global descendant closure, analytic product
bound, or original-end containment is assumed. For the Figure17 blocks,
C1682 and the finite partition's boundary invariant must subsequently
exclude the relevant crossing terms. Connected forest path convexity
must separately supply the target line-path certificate before invoking
an analytic theorem that needs it. No general alternating cover or
Gaussian/product estimate is proved here.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualForestBlockEnergyTransport

open Classical
open scoped BigOperators

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- The velocity coordinate of the existing literal associated-state
restriction; positions and clocks used to read this coordinate are zero. -/
def selectedVelocity {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (selected : AtomSubmolecule data) (velocity : data.incidence.Edge → Velocity d) :
    (data.allLineAtomPrefixRawIncidence selected).Edge → Velocity d :=
  fun edge => (data.allLineAtomPrefixRealAssociatedState wellFormed selected
    (fun original => (0, velocity original), fun _ => 0)).1 edge |>.2

private theorem selectedVelocity_retained {d : ℕ}
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selected : AtomSubmolecule data) (velocity : data.incidence.Edge → Velocity d)
    (edge : RetainedSubmoleculeEdge data selected) :
    selectedVelocity data wellFormed selected velocity
      (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge)) = velocity edge.1 := by
  exact congrArg Prod.snd (data.allLineAtomPrefixRealAssociatedState_retained
    wellFormed selected (fun original => (0, velocity original), fun _ => 0) edge)

private theorem ordered_velocity_readers {d : ℕ}
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selected : AtomSubmolecule data)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (atom : (data.allLineAtomPrefixRawIncidence selected).Atom) (slot : Fin 2) :
    let original := ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1
    let target := data.allLineAtomPrefixBranchPresentationFamily selected presentations atom
    selectedVelocity data wellFormed selected velocity (target.bottomEdgeAtSlot slot) =
        velocity ((presentations original).bottomEdgeAtSlot slot) ∧
      selectedVelocity data wellFormed selected velocity (target.topEdgeAtSlot slot) =
        velocity ((presentations original).topEdgeAtSlot slot) := by
  obtain ⟨_kind, bottomFirst, bottomSecond, topFirst, topSecond⟩ :=
    data.allLineAtomPrefixBranchPresentationFamily_readers selected presentations atom
  have portReader (port : (data.allLineAtomPrefixRawIncidence selected).Port) :
      selectedVelocity data wellFormed selected velocity
          ((data.allLineAtomPrefixRawIncidence selected).portEdge port) =
        velocity (data.incidence.portEdge
          ((data.allLineAtomPrefixPortEquivIdentity selected).symm port).1) := by
    exact selectedVelocity_retained data wellFormed selected velocity
      ((data.allLineAtomPrefixPortEquivIdentity selected).symm port).edge
  have bottomReader :
      ((data.allLineAtomPrefixPortEquivIdentity selected).symm
        ((data.allLineAtomPrefixBranchPresentationFamily selected presentations atom).bottomPortAtSlot
          slot)).1 =
      (presentations ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1).bottomPortAtSlot
        slot := by
    fin_cases slot
    · simpa [RawIncidence.Definition73AtomBranchPresentation.bottomPortAtSlot] using bottomFirst
    · simpa [RawIncidence.Definition73AtomBranchPresentation.bottomPortAtSlot] using bottomSecond
  have topReader :
      ((data.allLineAtomPrefixPortEquivIdentity selected).symm
        ((data.allLineAtomPrefixBranchPresentationFamily selected presentations atom).topPortAtSlot
          slot)).1 =
      (presentations ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1).topPortAtSlot
        slot := by
    fin_cases slot
    · simpa [RawIncidence.Definition73AtomBranchPresentation.topPortAtSlot] using topFirst
    · simpa [RawIncidence.Definition73AtomBranchPresentation.topPortAtSlot] using topSecond
  constructor
  · change selectedVelocity data wellFormed selected velocity
      ((data.allLineAtomPrefixRawIncidence selected).portEdge _) =
        velocity (data.incidence.portEdge _)
    rw [portReader, bottomReader]
  · change selectedVelocity data wellFormed selected velocity
      ((data.allLineAtomPrefixRawIncidence selected).portEdge _) =
        velocity (data.incidence.portEdge _)
    rw [portReader, topReader]

/-- Every selected atom keeps its literal local energy equality and the
same relative input speed. Thus an original pointwise pair estimate can
be used on this target without a new alignment or energy premise. -/
theorem local_energy_and_relative_speed {d : ℕ}
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selected : AtomSubmolecule data)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (localEnergy : ∀ atom ∈ selected,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    (atom : (data.allLineAtomPrefixRawIncidence selected).Atom) :
    let original := (data.allLineAtomPrefixAtomEquivIdentity selected).symm atom
    let target := data.allLineAtomPrefixBranchPresentationFamily selected presentations atom
    let v := selectedVelocity data wellFormed selected velocity
    (‖v (target.bottomEdgeAtSlot 0)‖ ^ 2 + ‖v (target.bottomEdgeAtSlot 1)‖ ^ 2 =
      ‖v (target.topEdgeAtSlot 0)‖ ^ 2 + ‖v (target.topEdgeAtSlot 1)‖ ^ 2) ∧
      ‖v (target.bottomEdgeAtSlot 0) - v (target.bottomEdgeAtSlot 1)‖ =
        ‖velocity ((presentations original.1).bottomEdgeAtSlot 0) -
          velocity ((presentations original.1).bottomEdgeAtSlot 1)‖ := by
  obtain ⟨bottomZero, topZero⟩ :=
    ordered_velocity_readers data wellFormed selected presentations velocity atom 0
  obtain ⟨bottomOne, topOne⟩ :=
    ordered_velocity_readers data wellFormed selected presentations velocity atom 1
  dsimp only
  rw [bottomZero, bottomOne, topZero, topOne]
  exact ⟨localEnergy _ ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).2, rfl⟩

private theorem endOnSide_iff_not_bond_of_incidence
    (M : RawIncidence) (side : Side) (edge : M.Edge)
    (incident : ∃ atom, M.EdgeAtAtomOnSide atom side edge) :
    M.IsEndOnSide side edge ↔ M.edgeForm edge ≠ .bond := by
  obtain ⟨atom, incident⟩ := incident
  obtain ⟨port, _atAtom, atSide, atEdge⟩ := (M.edgeAtAtomOnSide_iff atom side edge).mp incident
  constructor
  · intro member bond
    have endMember := ((M.isEndOnSide_iff side edge).mp member).1
    rcases (M.mem_endEdges edge).mp endMember with form | form | form <;>
      rw [bond] at form <;> cases form
  · intro notBond
    apply (M.isEndOnSide_iff side edge).mpr
    refine ⟨?_, Or.inr ⟨port, (M.mem_portsOfEdge edge port).mpr atEdge, atSide⟩⟩
    apply (M.mem_endEdges edge).mpr
    cases form : M.edgeForm edge with
    | bond => exact False.elim (notBond form)
    | nonemptyEnd status =>
        cases status with
        | free => exact Or.inl rfl
        | fixed => exact Or.inr (Or.inl rfl)
    | emptyEnd => exact Or.inr (Or.inr rfl)

private theorem induced_not_bond_iff
    {data : MoleculeData} {selected : AtomSubmolecule data}
    {edge : data.incidence.Edge} {form : EdgeForm}
    (induced : AtomSubmoleculeInducedEdgeForm data selected edge form) :
    form ≠ .bond ↔ data.incidence.edgeForm edge ≠ .bond ∨
      BondCrossesAtomSubmolecule data selected edge := by
  cases induced with
  | internalBond internal =>
      constructor
      · intro impossible
        exact False.elim (impossible rfl)
      · rintro (notBond | crossing)
        · exact False.elim (notBond internal.1)
        · obtain ⟨port, member, omitted⟩ := crossing.2.2
          exact False.elim (omitted (internal.2 port member))
  | crossingBond crossing =>
      exact ⟨fun _ => Or.inr crossing, fun _ => by decide⟩
  | inheritedEnd notBond _ =>
      exact ⟨fun _ => Or.inl notBond, fun _ => notBond⟩

/-- A retained target side-boundary edge is exactly an original end or
an actual crossing bond, with an original selected port on that side.
The crossing alternative is explicit and not replaced by original ends. -/
theorem retained_side_boundary_iff
    (data : MoleculeData) (selected : AtomSubmolecule data) (side : Side)
    (edge : RetainedSubmoleculeEdge data selected) :
    let target := data.allLineAtomPrefixRawIncidence selected
    let named := data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge)
    (target.IsEndOnSide side named ∧ ∃ atom, target.EdgeAtAtomOnSide atom side named) ↔
      (data.incidence.IsEndOnSide side edge.1 ∨ BondCrossesAtomSubmolecule data selected edge.1) ∧
        ∃ atom ∈ selected, data.incidence.EdgeAtAtomOnSide atom side edge.1 := by
  let target := data.allLineAtomPrefixRawIncidence selected
  let named := data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge)
  have incidence : (∃ atom, target.EdgeAtAtomOnSide atom side named) ↔
      ∃ atom ∈ selected, data.incidence.EdgeAtAtomOnSide atom side edge.1 := by
    constructor
    · rintro ⟨namedAtom, member⟩
      obtain ⟨atom, rfl⟩ := (data.allLineAtomPrefixAtomEquivIdentity selected).surjective namedAtom
      exact ⟨atom.1, atom.2,
        (data.allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff selected atom side edge).mp member⟩
    · rintro ⟨atom, member, atSide⟩
      exact ⟨data.allLineAtomPrefixAtomEquivIdentity selected ⟨atom, member⟩,
        (data.allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff selected ⟨atom, member⟩ side edge).mpr atSide⟩
  have form : target.edgeForm named ≠ .bond ↔ data.incidence.edgeForm edge.1 ≠ .bond ∨
      BondCrossesAtomSubmolecule data selected edge.1 := by
    rw [data.allLineAtomPrefixRawIncidence_edgeForm_naming]
    exact induced_not_bond_iff (data.allLineAtomPrefixEdgeForm_retained selected edge)
  constructor
  · rintro ⟨endMember, atSide⟩
    have original := incidence.mp atSide
    obtain ⟨atom, member, originalSide⟩ := original
    refine ⟨?_, atom, member, originalSide⟩
    rcases form.mp ((endOnSide_iff_not_bond_of_incidence target side named atSide).mp endMember)
      with notBond | crossing
    · exact Or.inl ((endOnSide_iff_not_bond_of_incidence data.incidence side edge.1
        ⟨atom, originalSide⟩).mpr notBond)
    · exact Or.inr crossing
  · rintro ⟨endOrCrossing, original⟩
    have atSide := incidence.mpr original
    obtain ⟨atom, _member, originalSide⟩ := original
    refine ⟨(endOnSide_iff_not_bond_of_incidence target side named atSide).mpr (form.mpr ?_), atSide⟩
    exact endOrCrossing.imp
      ((endOnSide_iff_not_bond_of_incidence data.incidence side edge.1 ⟨atom, originalSide⟩).mp) id

/-- Exact energy of the actual incident boundary on either side, summed
once per original retained edge. Synthetic empty-line coordinates remain
in the state but have no atomic port and cannot occur in this sum. -/
theorem incident_side_boundary_energy {d : ℕ}
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selected : AtomSubmolecule data) (side : Side)
    (velocity : data.incidence.Edge → Velocity d) :
    let target := data.allLineAtomPrefixRawIncidence selected
    let v := selectedVelocity data wellFormed selected velocity
    (∑ edge ∈ Finset.univ.filter (fun edge : target.Edge =>
      target.IsEndOnSide side edge ∧ ∃ atom, target.EdgeAtAtomOnSide atom side edge), ‖v edge‖ ^ 2) =
      ∑ edge ∈ Finset.univ.filter (fun edge : RetainedSubmoleculeEdge data selected =>
        (data.incidence.IsEndOnSide side edge.1 ∨ BondCrossesAtomSubmolecule data selected edge.1) ∧
          ∃ atom ∈ selected, data.incidence.EdgeAtAtomOnSide atom side edge.1), ‖velocity edge.1‖ ^ 2 := by
  let target := data.allLineAtomPrefixRawIncidence selected
  dsimp only
  symm
  apply Finset.sum_bij (fun edge _ => data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge))
  · intro edge member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (retained_side_boundary_iff data selected side edge).mpr (Finset.mem_filter.mp member).2⟩
  · intro first _ second _ equal
    exact Sum.inl.inj ((data.allLineAtomPrefixEdgeEquivIdentity selected).injective equal)
  · intro namedEdge member
    obtain ⟨edge, rfl⟩ := (data.allLineAtomPrefixEdgeEquivIdentity selected).surjective namedEdge
    cases edge with
    | inl retained =>
        exact ⟨retained, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (retained_side_boundary_iff data selected side retained).mp (Finset.mem_filter.mp member).2⟩, rfl⟩
    | inr empty =>
        obtain ⟨atom, atSide⟩ := (Finset.mem_filter.mp member).2.2
        obtain ⟨namedPort, _atAtom, _side, atEdge⟩ :=
          (target.edgeAtAtomOnSide_iff atom side _).mp atSide
        obtain ⟨port, rfl⟩ := (data.allLineAtomPrefixPortEquivIdentity selected).surjective namedPort
        rw [data.allLineAtomPrefixRawIncidence_portEdge_naming] at atEdge
        cases (data.allLineAtomPrefixEdgeEquivIdentity selected).injective atEdge
  · intro edge _
    rw [selectedVelocity_retained]

end

end Boltzmann.Molecule.ActualForestBlockEnergyTransport
