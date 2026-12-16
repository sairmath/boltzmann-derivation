module

public import Boltzmann.Molecule.Cutting.Section15MaintrCoreInvariant

/-!
# Section 15: upper-to-base uniqueness after actual preprocessing

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(1)--(3),
page 184. Every upper atom with two distinct base neighbors belongs to
the original removed set `X₀⁺(A)`. Thus a surviving upper atom has at most
one original base neighbor, even before SELECT2 removes further atoms.
This argument retains the two original witnessing bond identities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Original upper closure is disjoint from the original base. -/
theorem section15MaintrSelectedState_disjoint (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    Disjoint A (M.section15XPlus orientation A) := by
  apply Finset.disjoint_left.mpr
  intro n inA upper
  obtain ⟨q, stage⟩ := (Finset.mem_filter.mp upper).2
  exact M.section15XPlusStage_not_mem orientation A q stage inA

/-- Two distinct surviving base neighbors would have forced the original
upper atom into `X₀⁺(A)`, which actual preprocessing already removed. -/
theorem section15MaintrSelectedState_unique_base (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    {S : Finset M.Atom} (subset : S ⊆ (M.section15MaintrPreprocess orientation A).2)
    {u : M.Atom} (upper : u ∈ S ∩ M.section15XPlus orientation A)
    {a b : M.Atom} (inA : a ∈ A) (inB : b ∈ A)
    (first : M.BondAdjacent u a) (second : M.BondAdjacent u b) : a = b := by
  have plus : u ∈ w.plus := by
    have member := (Finset.mem_inter.mp upper).2
    rw [(M.section15X_oriented_eq orientation top bottom w).1] at member
    exact (Finset.mem_inter.mp member).2
  have firstParent : M.Parent u a := by
    rcases first with parent | reverse
    · exact parent
    · exact False.elim (w.base_not_parent a inA u plus reverse)
  have secondParent : M.Parent u b := by
    rcases second with parent | reverse
    · exact parent
    · exact False.elim (w.base_not_parent b inB u plus reverse)
  by_contra distinct
  obtain ⟨e, eu, ea⟩ := (orientation.parent_iff_exists_bondEdge u a).mp firstParent
  obtain ⟨f, fu, fb⟩ := (orientation.parent_iff_exists_bondEdge u b).mp secondParent
  have edgesDistinct : e ≠ f := by
    intro same
    exact distinct (ea.trans (same ▸ fb.symm))
  have removed : u ∈ M.section15XPlusZero orientation A :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.plus_not_mem plus,
      e, f, edgesDistinct, ⟨eu.symm, ea ▸ inA⟩, ⟨fu.symm, fb ▸ inB⟩⟩
  have initial := (M.section15MaintrPreprocess_spec orientation A).1.remaining_subset
    (subset (Finset.mem_inter.mp upper).1)
  exact (Finset.mem_sdiff.mp initial).2 removed

end
end Boltzmann.Molecule.RawIncidence
