module

public import Boltzmann.Molecule.Definition812CutContactPresentation
public import Boltzmann.Molecule.Definition812CutOutputPartition
public import Boltzmann.Molecule.ComponentRestrictionContactCovariance

/-!
# Actual cut presentations and regular contact conditions

Locked source: arXiv:2408.07818v3, Definition 8.3(1), Definition 8.12(2)
and Proposition 8.14, printed pages 68--73. The paper interpretation is
the C-only cut. The existing whole-cut relining and standalone outputs
retain each original atom, port, edge phase and signed real clock.

This proves pointwise local residual/flux and regular-contact correspondence,
not equality of singular measures or ordered contact operators. It is not
the general O-segment surgery of Definition 8.3(2). No physical acceptance,
unrestricted Delta or full Proposition 8.14 closure is asserted.
See docs/CUT_CONTACT_CORRESPONDENCE_C541.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

/-- The EXISTING standalone output reader is exactly native component
restriction of the SAME actual whole-cut reader. No independently chosen
output state or equality of separate image supports replaces this map. -/
theorem toyCutOutputReader_eq_componentPullback (side : Bool) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (data.incidence.toyCutOutputRealization selection
      (data.toyCutLayers wellFormed selection) (data.toyCutLinks wellFormed selection)
      (data.toyCutData_wellFormed wellFormed selection) side).pullbackAllEdgeRealAssociatedState
        (data.incidence.toyCutAssociatedVariables selection d state) =
      data.toyCutOutputReader wellFormed selection side d state := rfl

set_option maxHeartbeats 800000 in
/-- An actual standalone output has precisely the original atom's regular
contact condition, including strict incoming time, radius and full serial
output. Both genuine presentations are arbitrary, with no matching premise. -/
theorem toyCutOutputReader_mem_regularContactStateSet_iff (side : Bool) {d : ℕ}
    {atom : (data.toyCutOutput wellFormed selection side).incidence.Atom}
    (target : (data.toyCutOutput wellFormed selection side).incidence.Definition73AtomBranchPresentation atom)
    (original : data.incidence.Definition73AtomBranchPresentation
      (data.toyCutOutputAtoms wellFormed selection side atom).val)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    data.toyCutOutputReader wellFormed selection side d state ∈
        target.definition73RegularContactStateSet epsilon ↔
      state ∈ original.definition73RegularContactStateSet epsilon := by
  let restriction := data.incidence.toyCutOutputRealization selection
    (data.toyCutLayers wellFormed selection) (data.toyCutLinks wellFormed selection)
    (data.toyCutData_wellFormed wellFormed selection) side
  have restricted := restriction.definition73RegularContactStateSet_pullback_iff target
    (data.incidence.toyCutAtomBranchPresentation selection original)
    (data.incidence.toyCutAssociatedVariables selection d state) epsilon
  rw [data.toyCutOutputReader_eq_componentPullback wellFormed selection side state] at restricted
  exact restricted.trans (data.incidence.toyCut_mem_regularContactStateSet_iff selection
    original epsilon state)

/-- Simultaneous regularity of the ACTUAL free output and ACTUAL fixed
remainder is equivalent to all original contacts. Every original atom is
covered through its actual side-partition equivalence. -/
theorem toyCutOutputReaders_all_regularContact_iff {d : ℕ}
    (original : data.incidence.Definition73AtomBranchPresentationFamily)
    (free : (data.toyCutOutput wellFormed selection true).incidence.Definition73AtomBranchPresentationFamily)
    (fixed : (data.toyCutOutput wellFormed selection false).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    ((∀ atom, data.toyCutOutputReader wellFormed selection true d state ∈
      (free atom).definition73RegularContactStateSet epsilon) ∧
      (∀ atom, data.toyCutOutputReader wellFormed selection false d state ∈
        (fixed atom).definition73RegularContactStateSet epsilon)) ↔
      (∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon) := by
  have first (atom : (data.toyCutOutput wellFormed selection true).incidence.Atom) :=
    data.toyCutOutputReader_mem_regularContactStateSet_iff wellFormed selection true
      (free atom) (original (data.toyCutOutputAtoms wellFormed selection true atom).val) epsilon state
  have second (atom : (data.toyCutOutput wellFormed selection false).incidence.Atom) :=
    data.toyCutOutputReader_mem_regularContactStateSet_iff wellFormed selection false
      (fixed atom) (original (data.toyCutOutputAtoms wellFormed selection false atom).val) epsilon state
  constructor
  · rintro ⟨freeRegular, fixedRegular⟩ atom
    obtain ⟨output, rfl⟩ := (data.toyCutOutputAtomSumEquiv wellFormed selection).surjective atom
    cases output with
    | inl actual => exact (first actual).mp (freeRegular actual)
    | inr actual => exact (second actual).mp (fixedRegular actual)
  · intro regular
    exact ⟨fun atom => (first atom).mpr (regular _),
      fun atom => (second atom).mpr (regular _)⟩

end
end Boltzmann.Molecule.MoleculeData
