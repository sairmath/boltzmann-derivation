module

public import Boltzmann.Molecule.Cutting.Prop132ReverseCanonical

/-!
# Original source component and connection identities for 2CONNDN

Direction reversal fixes every atom in each corresponding undirected
component, and the general C/O degree theorem preserves its fullness.
Actual crossing bonds and the original source upper-two-connection set
are transported without replacing their identities or numerical counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Corresponding direction-reversed and original components contain
exactly the same original atom identities. -/
theorem p132_reverse_componentOfClass (A : Finset M.Atom) (c : M.toyReverse.BondComponent A) :
    M.toyReverse.componentOfClass A c = M.componentOfClass A (M.toyReverse_bondComponentEquiv A c) := by
  classical
  ext a
  rw [M.toyReverse.mem_componentOfClass, M.mem_componentOfClass]
  constructor
  · rintro ⟨member, same⟩
    exact ⟨member, congrArg (M.toyReverse_bondComponentEquiv A) same⟩
  · rintro ⟨member, same⟩
    exact ⟨member, (M.toyReverse_bondComponentEquiv A).injective same⟩

/-- The reversed upper full-component count is the original lower
full-component count, through the actual component equivalence. -/
theorem p132_reverse_upper_full_count
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (U : M.proposition1217UD) :
    M.toyReverse.proposition1217FullComponentNumber (proposition132ReverseUD U) =
      Nat.card {c : M.BondComponent U.lower // M.r106IsFullIn U.state (M.componentOfClass U.lower c)} := by
  change Nat.card {c : M.toyReverse.BondComponent U.lower //
    ∀ a ∈ M.toyReverse.componentOfClass U.lower c, M.toyReverse.degreeIn U.state a = 4} = _
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (M.toyReverse_bondComponentEquiv U.lower)
  intro c
  simp only [p132_reverse_componentOfClass (M := M), p132_reverse_degreeIn path acyclic, r106IsFullIn]

/-- Original intact crossing bond identities are independent of the
chosen direction, with their actual whole-state intactness unchanged. -/
theorem p132_reverse_intactBondsBetween
    (original : M.BondOrientationWellFormed) (reversed : M.toyReverse.BondOrientationWellFormed)
    (S X Y : Finset M.Atom) :
    M.toyReverse.udIntactBondsBetween reversed S X Y = M.udIntactBondsBetween original S X Y := by
  classical
  ext e
  have via := (M.toyReverse_parentVia e.1 _ _).mp (reversed.parentVia_endpoints e)
  have first : reversed.childAtom e = original.parentAtom e := original.eq_parentAtom_of_parentVia via
  have second : reversed.parentAtom e = original.childAtom e := original.eq_childAtom_of_parentVia via
  rw [M.toyReverse.ud_mem_udIntactBondsBetween, M.ud_mem_udIntactBondsBetween]
  simp only [first, second, M.toyReverse_segmentIntact]
  tauto

/-- The original upper full-component connecting condition is exactly
what the reversed original 2CONNUP needs for its final DOWN. -/
theorem p132_reverse_full_lower_connected
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {original : M.BondOrientationWellFormed} (reversed : M.toyReverse.BondOrientationWellFormed)
    {U : M.proposition1217UD}
    (connected : ∀ c : M.BondComponent U.upper,
      M.r106IsFullIn U.state (M.componentOfClass U.upper c) →
      (M.udIntactBondsBetween original U.state (M.componentOfClass U.upper c) U.lower).Nonempty) :
    ∀ c : M.toyReverse.BondComponent (proposition132ReverseUD U).lower,
      M.toyReverse.r106IsFullIn (proposition132ReverseUD U).state
        (M.toyReverse.componentOfClass (proposition132ReverseUD U).lower c) →
      (M.toyReverse.udIntactBondsBetween reversed (proposition132ReverseUD U).state
        (M.toyReverse.componentOfClass (proposition132ReverseUD U).lower c)
        (proposition132ReverseUD U).upper).Nonempty := by
  intro c full
  change M.toyReverse.r106IsFullIn U.state (M.toyReverse.componentOfClass U.upper c) at full
  have oldFull : M.r106IsFullIn U.state
      (M.componentOfClass U.upper (M.toyReverse_bondComponentEquiv U.upper c)) := by
    simpa only [r106IsFullIn, p132_reverse_componentOfClass (M := M),
      p132_reverse_degreeIn path acyclic] using full
  change (M.toyReverse.udIntactBondsBetween reversed U.state (M.toyReverse.componentOfClass U.upper c) U.lower).Nonempty
  rw [p132_reverse_componentOfClass (M := M), p132_reverse_intactBondsBetween original reversed]
  exact connected _ oldFull

/-- Reversed original M2 is the same upper two-connection atom family
used in the statement of Proposition 13.3, including O-atoms. -/
theorem p132_reverse_lowerTwo_eq_sourceUpper (U : M.proposition1217UD) :
    M.toyReverse.proposition132LowerTwoConnections (proposition132ReverseUD U) =
      M.proposition1218SourceUpperTwoConnections U := by
  classical
  ext a
  simp only [proposition132LowerTwoConnections, proposition1218SourceUpperTwoConnections,
    Finset.mem_filter, proposition132LowerTwoConnection, proposition1218SourceUpperTwoConnection,
    proposition132ReverseUD, M.toyReverse_segmentIntact, M.toyReverse_segmentAtoms]

end Boltzmann.Molecule.RawIncidence
