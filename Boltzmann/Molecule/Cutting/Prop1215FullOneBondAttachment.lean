module

public import Boltzmann.Molecule.Cutting.Prop1218FullComponents
public import Boltzmann.Molecule.Cutting.Option1Run

/-!
# Full one-bond components have unique forest attachment

For the actual added part of Option 1, the full-component clause makes
every incident original segment intact. Two crossing bonds in the same
added component therefore belong to the same original component's intact
boundary set, whose cardinality is exactly one by the definition of the
added part. This proves the structural forest attachment condition from
the actual definition, without assuming a merge count or uniqueness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence}

private theorem crossing_in_full_boundary
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (hbond : M.BondOrientationWellFormed) (S A W K : Finset M.Atom)
    (disjoint : Disjoint A (S ∩ W)) (full : M.r106IsFullIn S K)
    (e : M.BondEdge) (crossing : e ∈ M.forestUnionCrossing hbond A (S ∩ W))
    (inside : M.forestUnionSideAtom hbond A e ∈ K) :
    e ∈ M.udIntactBondsBetween hbond S K W := by
  have ends := M.r106_mem_segmentAtoms_of_parentVia (hbond.parentVia_endpoints e)
  rw [M.ud_mem_udIntactBondsBetween]
  rcases (M.forestUnion_mem_crossing_iff hbond disjoint e).mp crossing with
    ⟨parent, child⟩ | ⟨parent, child⟩
  · rw [M.forestUnion_sideAtom_of_mem hbond A parent] at inside
    exact ⟨Or.inl ⟨inside, (Finset.mem_inter.mp child).2⟩,
      M.r106_segmentIntact_of_isFullIn path top bottom full inside ends.1⟩
  · rw [M.forestUnion_sideAtom_of_not_mem hbond A (Finset.disjoint_right.mp disjoint parent)] at inside
    exact ⟨Or.inr ⟨(Finset.mem_inter.mp parent).2, inside⟩,
      M.r106_segmentIntact_of_isFullIn path top bottom full inside ends.2⟩

/-- Full one-bond components have at most one original crossing bond per
attached component, derived from their exact intact-boundary definition. -/
theorem q1215_full_one_bond_unique_attachment
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (hbond : M.BondOrientationWellFormed) (S D W : Finset M.Atom) (disjoint : Disjoint D W) :
    M.ForestUnionUniqueAttachment hbond (M.udFullOneBondPart hbond D W S) (S ∩ W) := by
  let A := M.udFullOneBondPart hbond D W S
  have subset : A ⊆ D := M.ud_udFullOneBondPart_subset hbond D W S
  have apart : Disjoint A (S ∩ W) := disjoint.mono subset Finset.inter_subset_right
  intro e₁ member₁ e₂ member₂ h₁ h₂ connected
  let a₁ := M.forestUnionSideAtom hbond A e₁
  let a₂ := M.forestUnionSideAtom hbond A e₂
  obtain ⟨a₁D, full, one⟩ := (M.opt1_mem_udFullOneBondPart hbond D W S a₁).mp h₁
  let K := M.componentOfAtomIn D ⟨a₁, a₁D⟩
  have first : a₁ ∈ K := M.mem_componentOfAtomIn_self D ⟨a₁, a₁D⟩
  have same := M.forestUnion_sameBondComponentWithin_mono subset connected
  have second : a₂ ∈ K := by
    have equal := (M.bondComponentMk_eq_iff D ⟨a₁, a₁D⟩ ⟨a₂, subset h₂⟩).mpr same
    change a₂ ∈ M.componentOfClass D (M.atomBondComponent D ⟨a₁, a₁D⟩)
    exact (M.mem_componentOfClass D _ a₂).mpr ⟨subset h₂, equal.symm⟩
  have in₁ := crossing_in_full_boundary path top bottom hbond S A W K apart full e₁ member₁ first
  have in₂ := crossing_in_full_boundary path top bottom hbond S A W K apart full e₂ member₂ second
  change (M.udIntactBondsBetween hbond S K W).card = 1 at one
  exact (Finset.card_le_one.mp one.le) e₁ in₁ e₂ in₂

/-- The second attachment in the actual Option 1 upper set needs no
extra uniqueness hypothesis: it follows from the definition of addedPart. -/
theorem q1215_option1_added_part_unique_attachment
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (C : M.Opt1Setup) (geometry : M.Opt1Geometry C) (S : Finset M.Atom) :
    M.ForestUnionUniqueAttachment C.hbond (C.addedPart S)
      (S ∩ C.refinement.atomsAtThin C.zetaU ∪ S ∩ C.Ycomp) := by
  have disjoint : Disjoint (C.downPart S) C.upTarget := by
    apply Finset.disjoint_left.mpr
    intro a member target
    exact opt1_downPart_not_mem_upTarget C geometry member target
  have unique := q1215_full_one_bond_unique_attachment path top bottom C.hbond S (C.downPart S) C.upTarget disjoint
  simpa only [Opt1Setup.addedPart, Opt1Setup.upTarget, Finset.inter_union_distrib_left] using unique

end Boltzmann.Molecule.RawIncidence
