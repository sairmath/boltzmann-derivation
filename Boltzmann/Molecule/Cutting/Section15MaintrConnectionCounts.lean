module

public import Boltzmann.Molecule.Cutting.Section15MaintrComponentCounts
public import Boltzmann.Molecule.Cutting.ToyCrossBounds
public import Boltzmann.Molecule.Section15UpperClosureBoundary

/-!
# Original connection identities remaining after MAINTR preprocessing

Locked source: arXiv:2408.07818v3, Proposition 15.10 proof, page 185.
Connections are the original edge identities, not adjacent-atom pairs.
A removed upper atom consumes at most two bottom ports; a removed base
atom consumes at most two top ports. The disjoint transversal regions
therefore lose at most twice the number of removed atoms. The source
`10^4` relaxation uses the already proved literal componentwise SELECT2
size and preprocessing cleanup bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Distinct original bond identities occupy distinct ports on either
specified side. The bound uses the actual valence-two port fiber. -/
theorem section15Maintr_bond_side_capacity
    (orientation : M.BondOrientationWellFormed) (side : Side)
    (valence : ∀ n : M.Atom, (M.portsAtAtomOnSide n side).card = 2)
    (F : Finset M.BondEdge) (B : Finset M.Atom)
    (inside : ∀ e ∈ F, M.portAtom (orientation.portOnSide e side) ∈ B) :
    F.card ≤ 2 * B.card := by
  have injective : Function.Injective (fun e : M.BondEdge => orientation.portOnSide e side) := by
    intro e f equal
    apply Subtype.ext
    simpa only [orientation.portEdge_portOnSide] using congrArg M.portEdge equal
  have included : F.image (fun e => orientation.portOnSide e side) ⊆
      B.biUnion (fun n => M.portsAtAtomOnSide n side) := by
    intro p member
    obtain ⟨e, inF, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_biUnion.mpr ⟨_, inside e inF,
      (M.mem_portsAtAtomOnSide _ _ _).mpr ⟨rfl, orientation.portSide_portOnSide e side⟩⟩
  calc
    F.card = (F.image (fun e => orientation.portOnSide e side)).card :=
      (Finset.card_image_of_injective _ injective).symm
    _ ≤ (B.biUnion (fun n => M.portsAtAtomOnSide n side)).card := Finset.card_le_card included
    _ ≤ ∑ n ∈ B, (M.portsAtAtomOnSide n side).card := Finset.card_biUnion_le
    _ = 2 * B.card := by simp [valence, Nat.mul_comm]

/-- The original cross-bond loss under an arbitrary actual removed set.
The two endpoint classes are disjoint, so the factor is two, not four. -/
theorem section15Maintr_broken_cross_le_two
    (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {U D : Finset M.Atom} (disjoint : Disjoint U D) (S C : Finset M.Atom) :
    (M.toyBrokenCrossBonds orientation U D S C).card ≤ 2 * C.card := by
  let F := M.toyBrokenCrossBonds orientation U D S C
  let P := F.filter (fun e => orientation.parentAtom e ∈ C)
  let Q := F.filter (fun e => orientation.childAtom e ∈ C)
  have cover : F ⊆ P ∪ Q := by
    intro e member
    rcases ((M.mem_toyBrokenCrossBonds orientation U D S C e).mp member).2 with parent | child
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨member, parent⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨member, child⟩)
  have parentBound := M.section15Maintr_bond_side_capacity orientation .bottom bottom P (C ∩ U) (by
    intro e member
    obtain ⟨broken, cut⟩ := Finset.mem_filter.mp member
    have cross := ((M.mem_toyLiveCrossBonds orientation U D S e).mp
      ((M.mem_toyBrokenCrossBonds orientation U D S C e).mp broken).1).1
    exact Finset.mem_inter.mpr ⟨cut, ((M.mem_toyCrossBonds orientation U D e).mp cross).1⟩)
  have childBound := M.section15Maintr_bond_side_capacity orientation .top top Q (C ∩ D) (by
    intro e member
    obtain ⟨broken, cut⟩ := Finset.mem_filter.mp member
    have cross := ((M.mem_toyLiveCrossBonds orientation U D S e).mp
      ((M.mem_toyBrokenCrossBonds orientation U D S C e).mp broken).1).1
    exact Finset.mem_inter.mpr ⟨cut, ((M.mem_toyCrossBonds orientation U D e).mp cross).2⟩)
  have regionBound : (C ∩ U).card + (C ∩ D).card ≤ C.card := by
    rw [← Finset.card_union_of_disjoint (disjoint.mono Finset.inter_subset_right Finset.inter_subset_right)]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have lossBound := (Finset.card_le_card cover).trans (Finset.card_union_le P Q)
  change F.card ≤ _
  omega

/-- The surviving original edge identities joining the fixed original
upper closure and base in the genuine current state. -/
def section15MaintrLiveUpperConnections (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A S : Finset M.Atom) : Finset M.Edge :=
  (M.toyLiveCrossBonds orientation (M.section15XPlus orientation A) A S).image Subtype.val

/-- Passing between certified bonds and their underlying original edges
loses no multiplicity, including parallel bonds. -/
theorem section15MaintrLiveUpperConnections_card
    (orientation : M.BondOrientationWellFormed) (A S : Finset M.Atom) :
    (M.section15MaintrLiveUpperConnections orientation A S).card =
      (M.toyLiveCrossBonds orientation (M.section15XPlus orientation A) A S).card :=
  Finset.card_image_of_injective _ Subtype.val_injective

/-- The initial carrier is exactly the original source connection set. -/
theorem section15MaintrLiveUpperConnections_univ
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.section15MaintrLiveUpperConnections orientation A Finset.univ =
      M.section15UpperConnections orientation A := by
  ext edge
  simp only [section15MaintrLiveUpperConnections, M.toyLiveCrossBonds_univ, Finset.mem_image,
    M.mem_section15UpperConnections]
  constructor
  · rintro ⟨e, cross, rfl⟩
    obtain ⟨parent, child⟩ := (M.mem_toyCrossBonds orientation _ _ e).mp cross
    exact ⟨orientation.parentAtom e, parent, orientation.childAtom e, child,
      orientation.parentVia_endpoints e⟩
  · rintro ⟨n, upper, a, base, via⟩
    refine ⟨⟨edge, via.1⟩, ?_, rfl⟩
    apply (M.mem_toyCrossBonds orientation _ _ _).mpr
    exact ⟨(orientation.eq_parentAtom_of_parentVia via) ▸ upper,
      (orientation.eq_childAtom_of_parentVia via) ▸ base⟩

/-- The first displayed page-185 loss bound on the unchanged edge carrier. -/
theorem section15Maintr_upper_connection_loss
    (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (A C : Finset M.Atom) :
    (M.section15UpperConnections orientation A).card ≤
      (M.section15MaintrLiveUpperConnections orientation A (Finset.univ \ C)).card + 2 * C.card := by
  have partition := M.toyBrokenCrossBonds_card orientation (M.section15XPlus orientation A) A Finset.univ C
  have bound := M.section15Maintr_broken_cross_le_two orientation top bottom
    (M.section15MaintrSelectedState_disjoint orientation A).symm Finset.univ C
  rw [← M.section15MaintrLiveUpperConnections_card orientation A Finset.univ,
    M.section15MaintrLiveUpperConnections_univ orientation A] at partition
  rw [M.section15MaintrLiveUpperConnections_card]
  omega

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  (A : Finset data.incidence.Atom) (noTwo : data.incidence.NoTwoOvSegments)
  (extraMarks : Finset data.incidence.Atom)

/-- The actual componentwise saved state has lost at most the displayed
twice-cardinality budget of original seed, cleanup and selected atoms. -/
theorem section15MaintrConnectionCounts_remaining :
    let chosen := section15MaintrComponentSelectedUnion wf.linePathWellFormed allC
      (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).entries
    ((data.incidence.section15UpperConnections orientation A).card : ℤ) -
      2 * (((data.incidence.section15XPlusZero orientation A).card : ℤ) +
        (data.incidence.section15MaintrPreprocessZ0 orientation A).card + chosen.card) ≤
      (data.incidence.section15MaintrLiveUpperConnections orientation A
        (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining).card := by
  dsimp only
  let M := data.incidence
  let chosen := section15MaintrComponentSelectedUnion wf.linePathWellFormed allC
    (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).entries
  let removed := (M.section15XPlusZero orientation A ∪ M.section15MaintrPreprocessZ0 orientation A) ∪ chosen
  have state : (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining =
      Finset.univ \ removed := by
    rw [data.section15MaintrComponentStage_remaining, M.section15MaintrPreprocess_remaining]
    ext n
    simp only [removed, Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [state]
  have count := M.section15Maintr_upper_connection_loss orientation wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts A removed
  have first := Finset.card_union_le
    (M.section15XPlusZero orientation A ∪ M.section15MaintrPreprocessZ0 orientation A) chosen
  have second := Finset.card_union_le (M.section15XPlusZero orientation A) (M.section15MaintrPreprocessZ0 orientation A)
  dsimp only [removed, chosen, M] at count first second ⊢
  omega

/-- The original relaxed `10^4` remaining-connection estimate. Every
input bound concerns the same executed preprocessing/componentwise prefix. -/
theorem section15MaintrConnectionCounts_remaining_ten_thousand
    (full : data.incidence.IsFull) (w : data.incidence.Section15TransversalWitness A) :
    ((data.incidence.section15UpperConnections orientation A).card : ℤ) -
      10 ^ 4 * (data.incidence.recollisionNumber orientation A + (extraMarks.card : ℤ) +
        (data.incidence.section15XPlusZero orientation A).card) ≤
      (data.incidence.section15MaintrLiveUpperConnections orientation A
        (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining).card := by
  have exactBound := data.section15MaintrConnectionCounts_remaining wf allC orientation A noTwo extraMarks
  have selected := data.section15MaintrComponentCounts_selected_le_two_hundred wf allC orientation A noTwo extraMarks full w
  have cleanup := data.incidence.section15MaintrPreprocessZ0_card_le wf.linePathWellFormed
    wf.parentAcyclic allC full wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation w
  have rank := data.incidence.recollisionNumber_nonneg orientation A
  norm_num at selected ⊢
  omega

end
end Boltzmann.Molecule.MoleculeData
