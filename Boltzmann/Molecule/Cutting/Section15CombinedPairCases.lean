module

public import Boltzmann.Molecule.Cutting.Section15CombinedProfiles
public import Boltzmann.Molecule.Cutting.Section15StrongCurrentCases
public import Boltzmann.Molecule.Cutting.Section15NonprimitiveNativeGoodness

/-!
# Good A-pairs or genuine near-time repair on one combined cell

Source: Proposition 15.1 and Lemma 12.6. The same original finite weak
profile already decides the time comparison for every original bond.
There is no additional independently chosen support for a later A-pair.
The only remaining pair case has a real alternative parent chain and the
uniform near-time bound needed by the actual three/two refinement.
Chronological realization and support-wide physical time order are not
manufactured by this finite case analysis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- The bond in a genuine current A shape has a literal original bond
identity and orientation. The atom pair is not replaced by an arbitrary
enumeration, including when the original graph has parallel bonds. -/
theorem section15_current_A_original_bond (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    {S A : Finset data.incidence.Atom} (shape : data.incidence.PieceIsThirtyThreeA S A) :
    ∃ edge : data.incidence.BondEdge,
      A = {orientation.parentAtom edge, orientation.childAtom edge} := by
  let M := data.incidence
  obtain ⟨m, n, _, carrier, bond, _, _⟩ := shape.1
  have adjacent : M.OvAdjacent m n := by
    obtain ⟨p, _, atM, _, _, _, sees, _⟩ := bond
    change M.portAtom p = m at atM
    cases side : M.portSide p with
    | bottom => exact Or.inl (by simpa only [atM] using M.ovParent_of_seesAtom_bottom side sees)
    | top => exact Or.inr (by simpa only [atM] using M.ovParent_of_seesAtom_top side sees)
  have original : M.BondAdjacent m n := by
    simpa only [OvAdjacent, BondAdjacent, M.toy_ovParent_iff_parent wf.linePathWellFormed allC]
      using adjacent
  rcases original with parent | parent
  · obtain ⟨edge, atParent, atChild⟩ := (orientation.parent_iff_exists_bondEdge m n).mp parent
    exact ⟨edge, by simpa only [atParent, atChild] using carrier⟩
  · obtain ⟨edge, atParent, atChild⟩ := (orientation.parent_iff_exists_bondEdge n m).mp parent
    refine ⟨edge, ?_⟩
    rw [← atParent, ← atChild, Finset.pair_comm]
    exact carrier

/-- A single original profile decides every later oriented A-pair. -/
theorem section15CombinedCell_current_pair (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (orientation : data.incidence.BondOrientationWellFormed)
    (profile : data.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ data.Section15StrongProfileHasPrimitive wf orientation profile.1)
    (d : ℕ) (epsilon : ℝ) (edge : data.incidence.BondEdge)
    (S : Finset data.incidence.Atom)
    (inside : ({orientation.parentAtom edge, orientation.childAtom edge} :
      Finset data.incidence.Atom) ⊆ S)
    (shape : data.incidence.PieceIsThirtyThreeA S
      {orientation.parentAtom edge, orientation.childAtom edge}) :
    data.incidence.ToyGoodThirtyThreeA data.layers d epsilon
      (data.incidence.section15CombinedCell orientation d epsilon profile) S
      {orientation.parentAtom edge, orientation.childAtom edge} ∨
    ((∃ c, data.incidence.Parent (orientation.parentAtom edge) c ∧
      Relation.TransGen data.incidence.Parent c (orientation.childAtom edge)) ∧
      ∀ z ∈ data.incidence.section15CombinedCell orientation d epsilon profile,
        |z.2 (orientation.parentAtom edge) - z.2 (orientation.childAtom edge)| ≤
          initialLinkFarFactor d epsilon) := by
  let M := data.incidence
  let a := orientation.parentAtom edge
  let b := orientation.childAtom edge
  rcases data.section15StrongProfile_current_pair wf allC full orientation profile.1
    notPrimitive d epsilon edge S inside shape with good | ⟨alternative, _⟩
  · exact Or.inl (good.restrict (fun _ member => member.1))
  · by_cases near : profile.2 (M.section15WeakFullBondTest orientation edge) = true
    · exact Or.inr ⟨alternative, fun z member =>
        (M.section15WeakCell_bond_time orientation d epsilon profile.2 edge).1 near z member.2⟩
    · obtain ⟨p, q, pMember, qMember, _⟩ := M.section15_pair_fixed_original_edges
        wf.linePathWellFormed allC wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts shape.1
      have parent : M.Parent a b := (orientation.parent_iff_exists_bondEdge _ _).mpr ⟨edge, rfl, rfl⟩
      refine Or.inl ⟨shape, a, b, wf.parentAcyclic.parent_ne parent, rfl,
        p, q, pMember, qMember, Or.inr (Or.inr (Or.inl ?_))⟩
      intro z member
      exact (M.section15WeakCell_bond_time orientation d epsilon profile.2 edge).2
        (Bool.eq_false_iff.mpr near) z member.2

/-- The alternative holds for every genuine later A-piece, with no
externally supplied pair orientation or phase witnesses. -/
theorem section15CombinedCell_every_current_A (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (orientation : data.incidence.BondOrientationWellFormed)
    (profile : data.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ data.Section15StrongProfileHasPrimitive wf orientation profile.1)
    (d : ℕ) (epsilon : ℝ) {S A : Finset data.incidence.Atom}
    (inside : A ⊆ S) (shape : data.incidence.PieceIsThirtyThreeA S A) :
    data.incidence.ToyGoodThirtyThreeA data.layers d epsilon
      (data.incidence.section15CombinedCell orientation d epsilon profile) S A ∨
    ∃ edge : data.incidence.BondEdge,
      A = {orientation.parentAtom edge, orientation.childAtom edge} ∧
      (∃ c, data.incidence.Parent (orientation.parentAtom edge) c ∧
        Relation.TransGen data.incidence.Parent c (orientation.childAtom edge)) ∧
      ∀ z ∈ data.incidence.section15CombinedCell orientation d epsilon profile,
        |z.2 (orientation.parentAtom edge) - z.2 (orientation.childAtom edge)| ≤
          initialLinkFarFactor d epsilon := by
  obtain ⟨edge, carrier⟩ := data.section15_current_A_original_bond wf allC orientation shape
  subst A
  rcases data.section15CombinedCell_current_pair wf allC full orientation profile notPrimitive
    d epsilon edge S inside shape with good | repair
  · exact Or.inl good
  · exact Or.inr ⟨edge, rfl, repair⟩

end
end Boltzmann.Molecule.MoleculeData
