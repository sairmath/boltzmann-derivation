module

public import Boltzmann.Molecule.Cutting.Prop132ReversePiecePorts
public import Boltzmann.Molecule.Cutting.ToyReverseComponents

/-!
# Original canonical UD geometry under general C/O reversal

Swap the two original layers and reverse only incidence direction.
Actual bond identities, undirected components, circuit ranks and degrees
are preserved. The two C fixed-end conditions exchange as required by
the original definition of canonical UD.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The original UD state with upper and lower exchanged under literal
incidence direction reversal. -/
def proposition132ReverseUD (U : M.proposition1217UD) : M.toyReverse.proposition1217UD where
  state := U.state
  upper := U.lower
  lower := U.upper
  union_eq := (Finset.union_comm _ _).trans U.union_eq
  disjoint_parts := U.disjoint_parts.symm

/-- Original undirected component counts agree under literal reversal. -/
theorem p132_reverse_bondComponentNumber (A : Finset M.Atom) :
    M.toyReverse.bondComponentNumber A = M.bondComponentNumber A := by
  classical
  exact Fintype.card_congr (M.toyReverse_bondComponentEquiv A)

/-- The same original bond identities lie in a selected atom set under
both orientations, with no simple-graph replacement. -/
theorem p132_reverse_bondsWithin
    (original : M.BondOrientationWellFormed) (reversed : M.toyReverse.BondOrientationWellFormed)
    (A : Finset M.Atom) : M.toyReverse.bondsWithin reversed A = M.bondsWithin original A := by
  classical
  ext e
  have via := (M.toyReverse_parentVia e.1 _ _).mp (reversed.parentVia_endpoints e)
  have first : reversed.childAtom e = original.parentAtom e := original.eq_parentAtom_of_parentVia via
  have second : reversed.parentAtom e = original.childAtom e := original.eq_childAtom_of_parentVia via
  rw [M.toyReverse.mem_bondsWithin, M.mem_bondsWithin, first, second, and_comm]

/-- Original multigraph forest status is unchanged by direction reversal. -/
theorem p132_reverse_forest
    (original : M.BondOrientationWellFormed) (reversed : M.toyReverse.BondOrientationWellFormed)
    (A : Finset M.Atom) : M.toyReverse.IsForestIn reversed A ↔ M.IsForestIn original A := by
  simp only [IsForestIn, recollisionNumber, bondNumberWithin,
    p132_reverse_bondsWithin original reversed A, p132_reverse_bondComponentNumber A]

private theorem c_form (S : Finset M.Atom) (p : M.Port)
    (kind : M.atomKind (M.portAtom p) = .C) :
    M.toyReverse.portForm S p = M.portForm S p := by
  classical
  unfold portForm
  rw [M.toyReverse_segmentIntact]
  change (if _ then M.edgeForm (M.portEdge p) else if M.atomKind (M.portAtom p) = AtomKind.C then _ else _) = _
  simp only [kind, ite_true]

/-- The original lower no-C-bottom condition becomes no-C-top on the
same atom carrier under direction reversal. -/
theorem p132_reverse_noCTop {S X : Finset M.Atom} (condition : M.NoCBottomFixedEndIn S X) :
    M.toyReverse.NoCTopFixedEndIn S X := by
  intro p member kind side
  rw [c_form S p kind]
  exact condition p member kind ((Molecule.Side.toyReverse_eq_top _).mp side)

/-- The original upper no-C-top condition becomes no-C-bottom on the
same atom carrier under direction reversal. -/
theorem p132_reverse_noCBottom {S X : Finset M.Atom} (condition : M.NoCTopFixedEndIn S X) :
    M.toyReverse.NoCBottomFixedEndIn S X := by
  intro p member kind side
  rw [c_form S p kind]
  exact condition p member kind ((Molecule.Side.toyReverse_eq_bottom _).mp side)

/-- Original canonical UD geometry survives the literal general C/O
reversal, with the original two layers exchanged. -/
theorem p132_reverse_canonical
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {original : M.BondOrientationWellFormed} (reversed : M.toyReverse.BondOrientationWellFormed)
    {U : M.proposition1217UD} (canonical : M.proposition1217IsCanonicalUD original U) :
    M.toyReverse.proposition1217IsCanonicalUD reversed (proposition132ReverseUD U) := by
  refine ⟨⟨(p132_reverse_forest original reversed U.lower).mpr canonical.1.2.1,
    (p132_reverse_forest original reversed U.upper).mpr canonical.1.1, ?_, ?_, ?_⟩,
    p132_reverse_noCTop canonical.2.2, p132_reverse_noCBottom canonical.2.1⟩
  · intro a member
    rw [p132_reverse_degreeIn path acyclic]
    exact canonical.1.2.2.2.1 a member
  · intro a member
    rw [p132_reverse_degreeIn path acyclic]
    exact canonical.1.2.2.1 a member
  · intro a lower b upper parent
    exact canonical.1.2.2.2.2 b upper a lower ((M.toyReverse_parent a b).mp parent)

end Boltzmann.Molecule.RawIncidence
