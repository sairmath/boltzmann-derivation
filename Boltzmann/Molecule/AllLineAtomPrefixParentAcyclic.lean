module

public import Boltzmann.Molecule.AllLineAtomPrefixRawIncidence

/-!
# Actual bond and parent reflection for the all-line raw prefix

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.6 and
Definition 8.1(3), printed pages 25--27 and 67--68. A bond of the actual
finite-named raw prefix must decode to an original INTERNAL bond.
The proved induced-form relation rules out crossing and inherited ends;
a synthetic empty edge cannot be a bond. Thus every original port of
the decoded bond is based at a selected atom.

The exact incidence readers then reflect every actual target parent step
to the original parent relation at the literal inverse-named atoms.
Mapping a nonempty transitive parent path through this decoder sends a
target cycle to an original cycle. Original parent acyclicity therefore
suffices, without a target order or well-formedness premise.

All original line and raw link identities, retained edge flags and
synthetic empty edges stay unchanged. No descendant-closure assumption
is needed for these reflection results, even though it is needed later
for the complete line-path construction. There is no layer assignment,
target molecule realization, history-oracle or prescribed-flow claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Every actual target bond is exactly an inverse-named retained original
internal bond. In particular, ALL original ports of that edge are retained. -/
theorem allLineAtomPrefixRawIncidence_bond_decode (data : MoleculeData)
    (selected : AtomSubmolecule data)
    (edge : (data.allLineAtomPrefixRawIncidence selected).Edge)
    (bond : (data.allLineAtomPrefixRawIncidence selected).edgeForm edge = .bond) :
    ∃ retained : RetainedSubmoleculeEdge data selected,
      (data.allLineAtomPrefixEdgeEquivIdentity selected).symm edge = Sum.inl retained ∧
        BondInternalToAtomSubmolecule data selected retained.1 := by
  obtain ⟨prefixEdge, rfl⟩ :=
    (data.allLineAtomPrefixEdgeEquivIdentity selected).surjective edge
  rw [data.allLineAtomPrefixRawIncidence_edgeForm_naming] at bond
  cases prefixEdge with
  | inl retained =>
      refine ⟨retained,
        (data.allLineAtomPrefixEdgeEquivIdentity selected).symm_apply_apply _, ?_⟩
      have internalOfSpec : ∀ form,
          AtomSubmoleculeInducedEdgeForm data selected retained.1 form →
          form = .bond → BondInternalToAtomSubmolecule data selected retained.1 := by
        intro form specified equal
        cases specified with
        | internalBond internal => exact internal
        | crossingBond _ => cases equal
        | inheritedEnd notBond _ => exact False.elim (notBond equal)
      exact internalOfSpec _ (data.allLineAtomPrefixEdgeForm_retained selected retained) bond
  | inr empty =>
      change EdgeForm.emptyEnd = EdgeForm.bond at bond
      cases bond

/-- Every actual target parent step reflects to an original step between
the exact inverse-named atoms. Its original edge is derived from the bond,
not selected independently or supplied as an alignment premise. -/
theorem allLineAtomPrefixRawIncidence_parent_decode (data : MoleculeData)
    (selected : AtomSubmolecule data)
    (parent child : (data.allLineAtomPrefixRawIncidence selected).Atom)
    (relation : (data.allLineAtomPrefixRawIncidence selected).Parent parent child) :
    data.incidence.Parent
      ((data.allLineAtomPrefixAtomEquivIdentity selected).symm parent).1
      ((data.allLineAtomPrefixAtomEquivIdentity selected).symm child).1 := by
  obtain ⟨edge, via⟩ := relation
  obtain ⟨retained, decode, internal⟩ :=
    data.allLineAtomPrefixRawIncidence_bond_decode selected edge via.1
  have edgeName : data.allLineAtomPrefixEdgeEquivIdentity selected (.inl retained) = edge :=
    (congrArg (data.allLineAtomPrefixEdgeEquivIdentity selected) decode).symm.trans
      ((data.allLineAtomPrefixEdgeEquivIdentity selected).apply_symm_apply edge)
  refine ⟨retained.1, internal.1, ?_, ?_⟩
  · apply (data.allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff selected
      ((data.allLineAtomPrefixAtomEquivIdentity selected).symm parent) .bottom retained).mp
    simpa only [Equiv.apply_symm_apply, edgeName] using via.2.1
  · apply (data.allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff selected
      ((data.allLineAtomPrefixAtomEquivIdentity selected).symm child) .top retained).mp
    simpa only [Equiv.apply_symm_apply, edgeName] using via.2.2

/-- The all-line raw prefix inherits the actual original parent acyclicity
by transporting each nonempty parent path, not by a chosen total order. -/
theorem allLineAtomPrefixRawIncidence_parentAcyclic (data : MoleculeData)
    (selected : AtomSubmolecule data) (acyclic : data.incidence.ParentAcyclic) :
    (data.allLineAtomPrefixRawIncidence selected).ParentAcyclic := by
  intro atom cycle
  apply acyclic ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1
  exact cycle.lift
    (fun targetAtom ↦ ((data.allLineAtomPrefixAtomEquivIdentity selected).symm targetAtom).1)
    (fun parent child relation ↦
      data.allLineAtomPrefixRawIncidence_parent_decode selected parent child relation)

end

end Boltzmann.Molecule.MoleculeData
