module

public import Boltzmann.Molecule.Cutting.Prop132ReverseSource

/-!
# Original upper one-connections in the dual 2CONNDN

The intermediate-atom clause is reversed on the same actual intact
maximal segment. Reciprocal port sight lines prove reversal of live
ov-parent relations. The upper one-connection and two-connection sets
are thus literal atom-identity readings of the reversed source sets.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Live ov-parent direction reverses on the same actual intact segment,
with the endpoint identities retained. -/
theorem p132_reverse_ovParentIn (S : Finset M.Atom) (a b : M.Atom) :
    M.toyReverse.OvParentIn S a b ↔ M.OvParentIn S b a := by
  constructor
  · rintro ⟨p, owner, side, intact, different, sees⟩
    have originalSide := (Molecule.Side.toyReverse_eq_bottom _).mp side
    have originalSees := (M.toyReverse_seesAtom p b).mp sees
    obtain ⟨q, qOwner, qSide, same, backwards⟩ := M.exists_bottom_port_of_seesAtom_top originalSide originalSees
    have originalIntact := (M.toyReverse_segmentIntact S _).mp intact
    exact ⟨q, qOwner, qSide, (M.segmentIntact_congr S same).mp originalIntact,
      different.symm, owner ▸ backwards⟩
  · rintro ⟨p, owner, side, intact, different, sees⟩
    obtain ⟨q, qOwner, qSide, same, backwards⟩ := M.exists_top_port_of_seesAtom_bottom side sees
    have qIntact := (M.segmentIntact_congr S same).mp intact
    exact ⟨q, qOwner, (Molecule.Side.toyReverse_eq_bottom _).mpr qSide,
      (M.toyReverse_segmentIntact S _).mpr qIntact, different.symm,
      (M.toyReverse_seesAtom q b).mpr (owner ▸ backwards)⟩

/-- Original upper M1 for 2CONNDN: the same intermediate-degree-three
exclusion with upper/lower and live parent direction exchanged. -/
def proposition132UpperOneConnection (M : RawIncidence)
    (U : M.proposition1217UD) (n : M.Atom) : Prop :=
  n ∈ U.upper ∧ M.degreeIn U.state n = 3 ∧
    ∃ e : M.Edge, M.SegmentIntact U.state e ∧ n ∈ M.segmentAtoms e ∧
      ∃ m ∈ U.lower, m ∈ M.segmentAtoms e ∧
        ∀ k ∈ U.upper, k ∈ M.segmentAtoms e →
          M.OvParentIn U.state k m → M.OvParentIn U.state n k → M.degreeIn U.state k ≠ 3

/-- Original atom identities selected by dual M1 before any crowded cuts. -/
noncomputable def proposition132UpperOneConnections (M : RawIncidence)
    (U : M.proposition1217UD) : Finset M.Atom := by
  classical
  exact U.upper.filter (M.proposition132UpperOneConnection U)

/-- The actual original upper M1 family agrees with reversed lower M1;
its degree and intermediate-segment tests are derived pointwise. -/
theorem p132_reverse_lowerOne_eq_upper
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (U : M.proposition1217UD) :
    M.toyReverse.proposition132LowerOneConnections (proposition132ReverseUD U) =
      M.proposition132UpperOneConnections U := by
  classical
  ext a
  simp only [proposition132LowerOneConnections, proposition132UpperOneConnections,
    Finset.mem_filter, proposition132LowerOneConnection, proposition132UpperOneConnection,
    proposition132ReverseUD, M.toyReverse_segmentIntact, M.toyReverse_segmentAtoms,
    p132_reverse_degreeIn path acyclic, p132_reverse_ovParentIn (M := M)]

/-- Both original dual connection families retain their original atom
identities under the literal source reversal. -/
theorem p132_reverse_connections_eq_upper
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (U : M.proposition1217UD) :
    M.toyReverse.proposition132Connections (proposition132ReverseUD U) =
      M.proposition132UpperOneConnections U ∪ M.proposition1218SourceUpperTwoConnections U := by
  unfold proposition132Connections
  rw [p132_reverse_lowerOne_eq_upper path acyclic, p132_reverse_lowerTwo_eq_sourceUpper]

end Boltzmann.Molecule.RawIncidence
