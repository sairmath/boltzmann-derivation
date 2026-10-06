module

public import Boltzmann.Molecule.Definition320
public import Boltzmann.Molecule.Cutting.FourCount

/-!
# Structural input discharged in the existing Section 12 consumers

Locked source: arXiv:2408.07818v3, Definition 12.1 and Proposition 12.2(1)--(2),
printed pages 127--128. These adapters invoke the existing UP proofs on the
original incidence of a bundled labeled molecule. Its actual well-formedness
supplies line paths, both port arities, and parent acyclicity. Fullness supplies
regularity and the absence of C-top fixed ends. Only the physical
`NoTwoOvSegments` premise needed for piece shapes remains explicit, and only
the actual connectedness and nonemptiness needed for counting remain explicit.

No exact-F membership premise is added: these elementary structural inputs
hold more generally. The proofs do not construct the physical no-two input,
change the algorithm, prove Proposition 12.2(3)--(4), or instantiate unavailable
refined-layer interfaces.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

variable (molecule : LabeledMolecule)

private theorem initial_invariant :
    molecule.data.incidence.UpInvariant molecule.data.incidence.initialUpState :=
  ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
    fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩

/-- Fullness proves Definition 12.1's initial C-top-end condition on the
original edges; it is not a second independent assumption. -/
theorem section12_noCTopFixedEnd_of_full (full : molecule.data.incidence.IsFull) :
    molecule.data.incidence.NoCTopFixedEnd := by
  intro port _ _
  exact molecule.data.incidence.isFull_iff_no_fixedEnd.mp full
    (molecule.data.incidence.portEdge port)

/-- Actual reachable UP states inherit both invariants from bundled molecule
well-formedness and fullness. No line-path, valence, acyclicity, regularity,
or initial monotonicity premise is repeated at the consumer interface. -/
theorem section12_upReach_invariants (full : molecule.data.incidence.IsFull)
    {state : RawIncidence.UpState molecule.data.incidence}
    (reach : molecule.data.incidence.UpReaches
      molecule.data.incidence.initialUpState state) :
    molecule.data.incidence.UpInvariant state ∧ molecule.data.incidence.MonoProperty state :=
  molecule.data.incidence.monoProperty_upReaches
    molecule.wellFormed.linePathWellFormed molecule.wellFormed.parentAcyclic
    (molecule.data.incidence.isRegular_of_isFull full)
    molecule.wellFormed.atomsHaveTwoTopPorts molecule.wellFormed.atomsHaveTwoBottomPorts
    reach (initial_invariant molecule)
    (molecule.data.incidence.monoProperty_initialUpState
      (molecule.section12_noCTopFixedEnd_of_full full))

/-- The existing Proposition 12.2(1) consumer on a real reachable cut, with
all bundled structural inputs discharged. The separate physical no-two
premise is retained exactly where its proof uses it. -/
theorem section12_upStep_elementary_and_exclusions
    (full : molecule.data.incidence.IsFull)
    (noTwo : molecule.data.incidence.NoTwoOvSegments)
    {state next : RawIncidence.UpState molecule.data.incidence}
    {cut : Finset molecule.data.incidence.Atom}
    (reach : molecule.data.incidence.UpReaches
      molecule.data.incidence.initialUpState state)
    (step : molecule.data.incidence.UpStep state cut next) (nonempty : cut.Nonempty) :
    molecule.data.incidence.MonoProperty state ∧
      molecule.data.incidence.PieceIsElementary state.remaining cut ∧
      ¬ molecule.data.incidence.PieceIsFortyFour state.remaining cut ∧
      ¬ molecule.data.incidence.PieceIsThirtyThreeB state.remaining cut := by
  obtain ⟨invariant, mono⟩ := molecule.section12_upReach_invariants full reach
  have regular := molecule.data.incidence.isRegular_of_isFull full
  exact ⟨mono,
    molecule.data.incidence.upStep_pieceIsElementary
      molecule.wellFormed.linePathWellFormed molecule.wellFormed.parentAcyclic regular
      molecule.wellFormed.atomsHaveTwoTopPorts molecule.wellFormed.atomsHaveTwoBottomPorts
      noTwo step invariant mono nonempty,
    molecule.data.incidence.upStep_not_pieceIsFortyFour
      molecule.wellFormed.linePathWellFormed molecule.wellFormed.parentAcyclic regular
      molecule.wellFormed.atomsHaveTwoTopPorts molecule.wellFormed.atomsHaveTwoBottomPorts
      noTwo step invariant mono nonempty,
    molecule.data.incidence.upStep_not_pieceIsThirtyThreeB
      molecule.wellFormed.linePathWellFormed molecule.wellFormed.parentAcyclic regular
      molecule.wellFormed.atomsHaveTwoTopPorts molecule.wellFormed.atomsHaveTwoBottomPorts
      noTwo step invariant mono nonempty⟩

/-- The existing Proposition 12.2(2) upper bound on the actual `UpTrace`
count, with all bundled structural assumptions discharged. The trace need
not yet have terminated, and an empty atom carrier remains allowed. -/
theorem section12_upTrace_four_count_le_one
    (full : molecule.data.incidence.IsFull)
    (connected : molecule.data.incidence.IsOvConnected Finset.univ)
    {final : RawIncidence.UpState molecule.data.incidence} {count : ℕ}
    (trace : molecule.data.incidence.UpTrace
      molecule.data.incidence.initialUpState final count) : count ≤ 1 :=
  molecule.data.incidence.upTrace_count_le_one
    molecule.wellFormed.linePathWellFormed molecule.wellFormed.parentAcyclic
    (molecule.data.incidence.isRegular_of_isFull full)
    molecule.wellFormed.atomsHaveTwoTopPorts molecule.wellFormed.atomsHaveTwoBottomPorts
    connected trace (initial_invariant molecule)
    (molecule.data.incidence.monoProperty_initialUpState
      (molecule.section12_noCTopFixedEnd_of_full full))

/-- The existing Proposition 12.2(2) complete-run conclusion for a full,
nonempty connected molecule. Nonemptiness is retained: an atomless full
molecule cannot produce a `{4}` atom piece. No physical no-two premise is
needed for this counting theorem. -/
theorem section12_upTrace_four_count_eq_one
    (full : molecule.data.incidence.IsFull)
    (connected : molecule.data.incidence.IsOvConnected Finset.univ)
    (nonempty : (Finset.univ : Finset molecule.data.incidence.Atom).Nonempty)
    {final : RawIncidence.UpState molecule.data.incidence} {count : ℕ}
    (trace : molecule.data.incidence.UpTrace
      molecule.data.incidence.initialUpState final count)
    (complete : final.remaining = ∅) : count = 1 :=
  molecule.data.incidence.upTrace_count_eq_one_of_isFull
    molecule.wellFormed.linePathWellFormed molecule.wellFormed.parentAcyclic
    (molecule.data.incidence.isRegular_of_isFull full)
    molecule.wellFormed.atomsHaveTwoTopPorts molecule.wellFormed.atomsHaveTwoBottomPorts
    connected full nonempty (molecule.section12_noCTopFixedEnd_of_full full) trace complete

end Boltzmann.Molecule.LabeledMolecule
