module

public import Boltzmann.Molecule.RecollisionMultigraph
public import Boltzmann.Combinatorics.FiniteMultigraphComponentRankBound

/-!
# A global recollision bound constrains every bond component

Locked source: arXiv:2408.07818v3, Definition 3.13, printed page 29, defines
`rho(A) = #bond - #atom + #component` for a finite atom set `A`; Remark 3.14
records its nonnegativity.

Definition 3.13's recollision number is the circuit rank of the induced bond
multigraph, and circuit rank is additive and nonnegative over connected
components.  Consequently a bound on `rho(A)` bounds the circuit rank of every
single bond component of `A`.

This is the form in which the truncation-error top-layer bound `rho(M_ell) <= 2
Gamma` of equation (3.7) has to be consumed: that clause caps the recollision
number of the complete top-layer atom set, while the collision-count bound of
Proposition 7.2, proof part 1, consumes a cap on each cluster separately.

This file proves the component half only.  It does not identify a bond
component with a Definition-3.11 cluster, does not transport any count along a
layer cut, and proves no atom, collision, or carrier bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

namespace RawIncidence

noncomputable section

/-- **One bond component carries at most the whole set's recollision
number.** -/
theorem circuitRank_componentSubgraph_inducedBondMultigraph_le_recollisionNumber
    (M : RawIncidence) (h : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (component : (M.inducedBondMultigraph h A).Component) :
    ((M.inducedBondMultigraph h A).componentSubgraph component).circuitRank ≤
      M.recollisionNumber h A := by
  refine (M.inducedBondMultigraph h A).circuitRank_componentSubgraph_le_of_le ?_ component
  exact le_of_eq (M.inducedBondMultigraph_circuitRank_eq_recollisionNumber h A)

/-- **Definition 3.13 bounds descend to components.**  A cap on the
recollision number of a finite atom set caps the circuit rank of each of its
bond components. -/
theorem circuitRank_componentSubgraph_inducedBondMultigraph_le_of_recollisionNumber_le
    (M : RawIncidence) (h : M.BondOrientationWellFormed) (A : Finset M.Atom)
    {bound : ℤ} (hbound : M.recollisionNumber h A ≤ bound)
    (component : (M.inducedBondMultigraph h A).Component) :
    ((M.inducedBondMultigraph h A).componentSubgraph component).circuitRank ≤ bound :=
  (M.circuitRank_componentSubgraph_inducedBondMultigraph_le_recollisionNumber h A
    component).trans hbound

/-- Every bond component of a finite atom set has nonnegative circuit rank, so
the recollision number of the whole set is at least that of any one of its
components. -/
theorem recollisionNumber_nonneg_of_componentSubgraph
    (M : RawIncidence) (h : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (component : (M.inducedBondMultigraph h A).Component) :
    0 ≤ ((M.inducedBondMultigraph h A).componentSubgraph component).circuitRank :=
  ((M.inducedBondMultigraph h A).componentSubgraph component).circuitRank_nonneg

end

end RawIncidence

end Boltzmann.Molecule
