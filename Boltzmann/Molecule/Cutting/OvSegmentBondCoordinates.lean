module

public import Boltzmann.Molecule.Cutting.SegmentCount
public import Boltzmann.Basic.PhaseSpace
public import Mathlib.Data.List.NodupEquivFin

/-!
# Original high-to-low bond coordinates on an oriented ov-segment

The committed `OvSegment.edges` run from low to high. This module reverses
that SAME list and retains exactly its original bond identities. Ends are
excluded by their actual `edgeForm`; no endpoint or child bond is invented.
The finite coordinate equivalence retains the original bond subtype, and
its phase-space reindexing preserves ordinary product Lebesgue volume.

The empty bond carrier is permitted throughout the enumeration and volume
statements. For a maximal acyclic segment, two distinct actual incident atoms
force a nonempty bond carrier by the existing exact path count. This does
not define the general O-cut or the assignments of Definition 8.12(3).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment

open Classical MeasureTheory

noncomputable section

variable {M : RawIncidence}

/-- The exact original high-to-low edge list, restricted to bonds. -/
def bondEdgesHighToLow (segment : M.OvSegment) : List M.Edge := by
  classical
  exact segment.edges.reverse.filter fun edge => M.edgeForm edge = .bond

/-- Filtering and reversal neither repeat nor identify original edges. -/
theorem nodup_bondEdgesHighToLow (segment : M.OvSegment) :
    (bondEdgesHighToLow segment).Nodup := by
  classical
  exact (List.nodup_reverse.mpr segment.nodup).filter _

/-- Membership retains exactly the original edge and the bond condition. -/
theorem mem_bondEdgesHighToLow (segment : M.OvSegment) (edge : M.Edge) :
    edge ∈ bondEdgesHighToLow segment ↔
      edge ∈ segment.edges ∧ M.edgeForm edge = .bond := by
  classical
  simp [bondEdgesHighToLow]

/-- The ordered bond-only list and the existing bond finset have identical
original bond membership. -/
theorem bond_mem_bondEdgesHighToLow (segment : M.OvSegment) (bond : M.BondEdge) :
    bond.val ∈ bondEdgesHighToLow segment ↔ bond ∈ segment.bondsInSegment := by
  rw [mem_bondEdgesHighToLow, mem_bondsInSegment]
  simp only [bond.property, and_true]

/-- Ends are never silently incorporated into the bond coordinates. -/
theorem not_mem_bondEdgesHighToLow_of_not_bond (segment : M.OvSegment)
    (edge : M.Edge) (notBond : M.edgeForm edge ≠ .bond) :
    edge ∉ bondEdgesHighToLow segment := by
  intro member
  exact notBond ((mem_bondEdgesHighToLow segment edge).mp member).2

/-- The native carrier is the SAME original bond subtype used by
`bondsInSegment`, not a surrogate edge set. -/
abbrev OriginalBond (segment : M.OvSegment) :=
  {bond : M.BondEdge // bond ∈ segment.bondsInSegment}

private def membershipEquiv (segment : M.OvSegment) :
    {edge : M.Edge // edge ∈ bondEdgesHighToLow segment} ≃ OriginalBond segment where
  toFun edge :=
    ⟨⟨edge.val, ((mem_bondEdgesHighToLow segment edge.val).mp edge.property).2⟩,
      (mem_bondsInSegment segment _).mpr
        ((mem_bondEdgesHighToLow segment edge.val).mp edge.property).1⟩
  invFun bond :=
    ⟨bond.val.val, (bond_mem_bondEdgesHighToLow segment bond.val).mpr bond.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact high-to-low enumeration by positions in the filtered original list. -/
def bondIndexEquiv (segment : M.OvSegment) :
    Fin (bondEdgesHighToLow segment).length ≃ OriginalBond segment := by
  classical
  exact ((nodup_bondEdgesHighToLow segment).getEquiv
    (bondEdgesHighToLow segment)).trans (membershipEquiv segment)

/-- Coordinate `i` still names precisely the original list's edge `i`. -/
theorem bondIndexEquiv_val (segment : M.OvSegment)
    (index : Fin (bondEdgesHighToLow segment).length) :
    (bondIndexEquiv segment index).val.val = (bondEdgesHighToLow segment).get index :=
  rfl

/-- The length agrees with the existing original-bond count, including zero. -/
theorem length_bondEdgesHighToLow (segment : M.OvSegment) :
    (bondEdgesHighToLow segment).length = segment.bondsInSegment.card := by
  classical
  simpa only [Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_congr (bondIndexEquiv segment)

/-- Native original-bond phases are reindexed by actual high-to-low positions. -/
def bondPhaseMeasurableEquiv (segment : M.OvSegment) (d : ℕ) :
    (OriginalBond segment → Boltzmann.PhasePoint d) ≃ᵐ
      (Fin (bondEdgesHighToLow segment).length → Boltzmann.PhasePoint d) := by
  classical
  exact MeasurableEquiv.piCongrLeft
    (fun _ : Fin (bondEdgesHighToLow segment).length => Boltzmann.PhasePoint d)
    (bondIndexEquiv segment).symm

/-- No phase is replaced or copied by the coordinate chart. -/
theorem bondPhaseMeasurableEquiv_apply (segment : M.OvSegment) (d : ℕ)
    (phase : OriginalBond segment → Boltzmann.PhasePoint d)
    (index : Fin (bondEdgesHighToLow segment).length) :
    bondPhaseMeasurableEquiv segment d phase index = phase (bondIndexEquiv segment index) := by
  simpa only [bondPhaseMeasurableEquiv, Equiv.symm_apply_apply] using
    MeasurableEquiv.piCongrLeft_apply_apply (bondIndexEquiv segment).symm
      (β := fun _ => Boltzmann.PhasePoint d) phase (bondIndexEquiv segment index)

/-- Exact ordinary product phase volume, with no additional normalization
or alignment premise. This is not a singular contact-measure identity. -/
theorem measurePreserving_bondPhaseMeasurableEquiv (segment : M.OvSegment) (d : ℕ) :
    MeasurePreserving (bondPhaseMeasurableEquiv segment d)
      (volume : Measure (OriginalBond segment → Boltzmann.PhasePoint d))
      (volume : Measure (Fin (bondEdgesHighToLow segment).length → Boltzmann.PhasePoint d)) := by
  classical
  exact @volume_measurePreserving_piCongrLeft _ _ _ _
    (fun _ : Fin (bondEdgesHighToLow segment).length => Boltzmann.PhasePoint d)
    (bondIndexEquiv segment).symm (fun _ => inferInstance) (fun _ => inferInstance)

/-- The ordinary coordinate pushforward is the native product volume. -/
theorem map_volume_bondPhaseMeasurableEquiv (segment : M.OvSegment) (d : ℕ) :
    Measure.map (bondPhaseMeasurableEquiv segment d)
      (volume : Measure (OriginalBond segment → Boltzmann.PhasePoint d)) =
      (volume : Measure (Fin (bondEdgesHighToLow segment).length → Boltzmann.PhasePoint d)) :=
  (measurePreserving_bondPhaseMeasurableEquiv segment d).map_eq

/-- Two distinct actual incident atoms force an actual bond on a maximal
acyclic segment. Neither atom is assumed to have a child bond individually. -/
theorem bondsInSegment_nonempty_of_distinct_atoms
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (first second : M.Atom)
    (firstMember : first ∈ M.segmentAtoms segment.firstEdge)
    (secondMember : second ∈ M.segmentAtoms segment.firstEdge)
    (distinct : first ≠ second) : segment.bondsInSegment.Nonempty := by
  classical
  have pairSubset : ({first, second} : Finset M.Atom) ⊆
      M.segmentAtoms segment.firstEdge := by
    intro atom member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · exact firstMember
    · exact secondMember
  have atLeastTwo : 2 ≤ (M.segmentAtoms segment.firstEdge).card := by
    simpa only [Finset.card_pair distinct] using Finset.card_le_card pairSubset
  have pathCount := card_bondsInSegment_add_one hpath hacyclic segment hmax
    ⟨first, firstMember⟩
  apply Finset.card_pos.mp
  omega

/-- A segment meeting both sides of an atom selection has nonzero bond
coordinates, derived from the actual selected and unselected witnesses. -/
theorem bondEdgesHighToLow_length_pos_of_mixed_selection
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (selection : Finset M.Atom) (selected unselected : M.Atom)
    (selectedMember : selected ∈ M.segmentAtoms segment.firstEdge)
    (unselectedMember : unselected ∈ M.segmentAtoms segment.firstEdge)
    (isSelected : selected ∈ selection) (notSelected : unselected ∉ selection) :
    0 < (bondEdgesHighToLow segment).length := by
  have distinct : selected ≠ unselected := by
    intro same
    exact notSelected (same ▸ isSelected)
  rw [length_bondEdgesHighToLow]
  exact Finset.card_pos.mpr (bondsInSegment_nonempty_of_distinct_atoms
    hpath hacyclic segment hmax selected unselected selectedMember unselectedMember distinct)

end
end Boltzmann.Molecule.RawIncidence.OvSegment
