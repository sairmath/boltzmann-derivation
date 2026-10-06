module

public import Boltzmann.Molecule.Section15ComponentNormalization
public import Boltzmann.Molecule.Section15TransversalOriented
public import Boltzmann.Molecule.Section15TransversalExtension

/-!
# Proposition 15.4: the bond-preserving multigraph closure theorem

Locked source: arXiv:2408.07818v3, printed pages 180–181.
The theorem below assembles the four closure clauses for the raw
two-distinct-bond activation on unchanged original atom and bond carriers.
Connectedness is expressed as nonemptiness
plus preconnectedness of the existing induced bond graph. The standard
orientation, two-port valence, and acyclic parent-order hypotheses suffice;
the graph proof does not need additional full C-molecule assumptions.
This raw activation is not unconditionally the paper's two-distinct-target
activation. `Section15SourceTransversalClosure` proves the literal source
version using the explicit C/NoTwo endpoint correspondence.

No collision-dynamics input and no cutting-algorithm input is used here.
In particular this result does not by itself close Propositions 15.2, 15.6,
15.8, 15.10, or 15.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- The bond-preserving graph version of the four Proposition-15.4 clauses,
with distinct original bond identities in every activation and the literal
Definition 3.13 rank. Source distinct-target identification is separate.
The returned normalized witness is used consistently by both oriented
closure equalities. -/
theorem section15_proposition154 {M : RawIncidence}
    (h : M.BondOrientationWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hacyclic : M.ParentAcyclic)
    (hconn : (M.bondSimpleGraph Finset.univ).Preconnected)
    {A : Finset M.Atom} (hne : A.Nonempty)
    (hc : (M.bondSimpleGraph A).Preconnected) (htrans : M.Section15IsTransversal A) :
    ∃ w : M.Section15TransversalWitness A,
      (∀ a : M.AtomIn w.plus, ∃ b : M.AtomIn w.plus, ∃ c ∈ A,
        M.SameBondComponentWithin w.plus a b ∧ M.Parent b.1 c) ∧
      (∀ q, M.section15XPlusStage h A q = M.section15XStage h A q ∩ w.plus ∧
        M.section15XMinusStage h A q = M.section15XStage h A q ∩ w.minus) ∧
      (M.section15XPlus h A = M.section15X h A ∩ w.plus ∧
        M.section15XMinus h A = M.section15X h A ∩ w.minus) ∧
      (M.bondSimpleGraph (M.section15X h A ∪ A)).Preconnected ∧
      M.Section15IsTransversal (M.section15X h A ∪ A) ∧
      (∀ n, n ∉ M.section15X h A ∪ A → ∀ e f : M.BondEdge,
        M.Section15BondTo h (M.section15X h A ∪ A) n e →
        M.Section15BondTo h (M.section15X h A ∪ A) n f → e = f) ∧
      M.section15XZero h (M.section15X h A ∪ A) = ∅ ∧
      (∃ B : Finset M.Atom, A ⊆ B ∧ (M.bondSimpleGraph B).Preconnected ∧
        M.Section15IsTransversal B ∧ M.recollisionNumber h B = M.recollisionNumber h A ∧
        (B = Finset.univ ∨ M.section15XZero h B ≠ ∅)) := by
  obtain ⟨w, hw⟩ := M.section15_exists_normalized_transversal htrans
  exact ⟨w, hw, M.section15XStage_oriented_eq h htop hbottom w,
    M.section15X_oriented_eq h htop hbottom w,
    M.section15X_union_preconnected h hne hc,
    M.section15X_union_transversal h htop hbottom htrans,
    fun _ hn _ _ he hf => M.section15X_outside_at_most_one_bond h A hn he hf,
    M.section15XZero_closure_eq_empty h A,
    M.section15_exists_rank_preserving_transversal_extension h hacyclic hconn hne hc htrans⟩

end Boltzmann.Molecule.RawIncidence
