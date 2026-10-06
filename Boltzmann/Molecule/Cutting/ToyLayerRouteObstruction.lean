module

public import Boltzmann.Molecule.Definition320
public import Boltzmann.Molecule.Cutting.ToyLayerBonds
public import Boltzmann.Molecule.LinePathFromTraversalAlternatives

/-!
# A checked boundary of the current layer-route interfaces

This diagnostic is a single full C atom in layer 1, with two certified particle
lines and four free ends. Both line lifespans finish at the root sentinel of
the physical interval `[1,2]`. It has no bonds or initial links. Both lines
are counted by `v*_1`, because they meet at the lower atom, while the upper
atom carrier and its cross-bond carrier are empty.

The fixture checks ordinary incidence, four ports, full C-molecule structure,
`NoTwoOvSegments`, layer well-formedness, forests, and zero exceptions. It does not carry phase-space labels, the Definition-3.20 membership predicate,
or an initial cumulant set `H0`. It also
DOES NOT satisfy the large crossing/small top-root numerical separation of
Definition 11.23, and is not asserted to be a counterexample to the complete
paper Proposition 11.24. It isolates why the local interfaces alone do not
yield the entry-route obligation in `toyPairedCrossBonds_count_of_entry_routes`.
No extra requirement that every occurring line has an atom in every layer is
added: that requirement is absent from Proposition 10.4(5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

noncomputable section

private abbrev toyLowerOnlyRaw : RawIncidence where
  atomCount := 1
  edgeCount := 4
  portCount := 4
  lineCount := 2
  linkCount := 0
  atomKind := fun _ => .C
  edgeForm := fun _ => .nonemptyEnd .free
  portEdge := fun p => ⟨p.val⟩
  portAtom := fun _ => ⟨0⟩
  portSide := fun p => if p.val.val < 2 then .top else .bottom
  lineOfEdge := fun edge => ⟨⟨edge.val.val % 2, Nat.mod_lt _ (by omega)⟩⟩

private def toyLowerOnlyBounds : LayerBounds := ⟨1, 2, by omega⟩

private def toyLowerOnlyLayers : LayerData toyLowerOnlyRaw where
  bounds := toyLowerOnlyBounds
  atomLayer := fun _ => toyLowerOnlyBounds.bottom
  startLayer := fun _ => toyLowerOnlyBounds.bottom
  finishLayer := fun _ => .rootSentinel

private theorem toyLowerOnly_no_bond (bond : toyLowerOnlyRaw.BondEdge) : False := by
  have := bond.2
  simp at this

private theorem toyLowerOnly_orientation : toyLowerOnlyRaw.BondOrientationWellFormed := by
  constructor <;> intro edge hbond <;> simp at hbond

private theorem toyLowerOnly_layer_wellFormed : toyLowerOnlyLayers.WellFormed := by
  constructor
  · intro parent child _
    exact le_rfl
  · intro atom line _
    exact ⟨le_rfl, trivial⟩

private theorem toyLowerOnly_atom_on_line (line : toyLowerOnlyRaw.Line) :
    toyLowerOnlyRaw.AtomOnLine ⟨0⟩ line := by
  refine ⟨⟨⟨line.val.val, by change line.val.val < 4; have hline : line.val.val < 2 := line.val.isLt; omega⟩⟩, rfl, ?_⟩
  apply Identity.equivFin.injective
  apply Fin.ext
  exact Nat.mod_eq_of_lt line.val.isLt

private theorem toyLowerOnly_full : toyLowerOnlyRaw.IsFull := by
  apply toyLowerOnlyRaw.isFull_iff_no_fixedEnd.mpr
  intro edge
  simp

private theorem toyLowerOnly_C : toyLowerOnlyRaw.IsCMolecule := fun _ => rfl

private theorem toyLowerOnly_noTwo : toyLowerOnlyRaw.NoTwoOvSegments := by
  intro first second hne
  have heq : first = second := by
    apply Identity.equivFin.injective
    apply Fin.ext
    change first.val.val = second.val.val
    have hf : first.val.val < 1 := first.val.isLt
    have hs : second.val.val < 1 := second.val.isLt
    omega
  exact False.elim (hne heq)

private theorem toyLowerOnly_twoTop : toyLowerOnlyRaw.AtomsHaveTwoTopPorts := by
  unfold RawIncidence.AtomsHaveTwoTopPorts
  decide

private theorem toyLowerOnly_twoBottom : toyLowerOnlyRaw.AtomsHaveTwoBottomPorts := by
  unfold RawIncidence.AtomsHaveTwoBottomPorts
  decide

private theorem toyLowerOnly_linePath : toyLowerOnlyRaw.LinePathWellFormed := by
  apply toyLowerOnlyRaw.linePathWellFormed_of_traversalAlternatives toyLowerOnly_orientation
  · intro edge _status _hform
    rcases edge with ⟨edge⟩
    fin_cases edge <;> decide
  · intro edge hempty
    simp at hempty
  · intro line
    rcases line with ⟨line⟩
    fin_cases line
    · right
      have hserial : toyLowerOnlyRaw.SerialAt ⟨0⟩ ⟨2⟩ ⟨0⟩ := by
        exact ⟨⟨⟨2⟩, by decide, rfl⟩, ⟨⟨0⟩, by decide, rfl⟩, rfl⟩
      refine ⟨⟨2⟩, ⟨0⟩, ⟨0⟩, .finish hserial, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold RawIncidence.IsBottomEnd
        decide
      · unfold RawIncidence.IsTopEnd
        decide
      · simp
      · simp
      · simp only [RawIncidence.LineTraversal.edges]
        decide
      · simp only [RawIncidence.LineTraversal.atoms]
        decide
      · simp only [RawIncidence.LineTraversal.edges]
        decide
    · right
      have hserial : toyLowerOnlyRaw.SerialAt ⟨0⟩ ⟨3⟩ ⟨1⟩ := by
        exact ⟨⟨⟨3⟩, by decide, rfl⟩, ⟨⟨1⟩, by decide, rfl⟩, rfl⟩
      refine ⟨⟨3⟩, ⟨1⟩, ⟨0⟩, .finish hserial, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold RawIncidence.IsBottomEnd
        decide
      · unfold RawIncidence.IsTopEnd
        decide
      · simp
      · simp
      · simp only [RawIncidence.LineTraversal.edges]
        decide
      · simp only [RawIncidence.LineTraversal.atoms]
        decide
      · simp only [RawIncidence.LineTraversal.edges]
        decide

private theorem toyLowerOnly_parentAcyclic : toyLowerOnlyRaw.ParentAcyclic := by
  have hno : ∀ first second, ¬ toyLowerOnlyRaw.Parent first second := by
    intro first second hparent
    obtain ⟨edge, hform, _, _⟩ := hparent
    simp at hform
  have hfalse : ∀ first second, Relation.TransGen toyLowerOnlyRaw.Parent first second → False := by
    intro first second hchain
    induction hchain with
    | single hparent => exact hno _ _ hparent
    | tail _ hparent _ => exact hno _ _ hparent
  exact fun atom => hfalse atom atom

private theorem toyLowerOnly_forest (atoms : Finset toyLowerOnlyRaw.Atom) :
    (toyLowerOnlyRaw.inducedBondMultigraph toyLowerOnly_orientation atoms).IsForest := by
  apply (toyLowerOnlyRaw.inducedBondMultigraph toyLowerOnly_orientation atoms).isForest_of_rankedCertificate
  exact {
    rank := fun _ => 0
    edgeParent := fun edge => False.elim (toyLowerOnly_no_bond edge.1)
    edgeChild := fun edge => False.elim (toyLowerOnly_no_bond edge.1)
    connects := fun edge => False.elim (toyLowerOnly_no_bond edge.1)
    rank_decreases := fun edge => False.elim (toyLowerOnly_no_bond edge.1)
    edgeChild_injective := fun edge => False.elim (toyLowerOnly_no_bond edge.1) }

private theorem toyLowerOnly_crossings (layer : AtomLayer toyLowerOnlyBounds) :
    toyLowerOnlyLayers.linesCrossingAt layer = Finset.univ := by
  ext line
  simp only [LayerData.mem_linesCrossingAt, Finset.mem_univ, iff_true]
  exact ⟨layer.lower_le, trivial⟩

private theorem toyLowerOnly_crossingCount (layer : AtomLayer toyLowerOnlyBounds) :
    toyLowerOnlyLayers.toyCrossingCount layer = 2 := by
  rw [LayerData.toyCrossingCount, toyLowerOnly_crossings, Finset.card_univ]
  exact Identity.card

private theorem toyLowerOnly_middle_empty :
    toyLowerOnlyLayers.toyMiddleAtoms toyLowerOnlyBounds.bottom toyLowerOnlyBounds.top = ∅ := by
  ext atom
  simp [LayerData.mem_toyMiddleAtoms, toyLowerOnlyLayers]

private theorem toyLowerOnly_upper_empty :
    toyLowerOnlyLayers.toyUpperAtoms toyLowerOnlyBounds.bottom toyLowerOnlyBounds.top = ∅ := by
  ext atom
  simp [LayerData.mem_toyUpperAtoms, toyLowerOnlyLayers]

private theorem toyLowerOnly_no_exceptional :
    toyLowerOnlyLayers.toyExceptionalComponents toyLowerOnly_orientation
      (toyLowerOnlyLayers.toyMiddleAtoms toyLowerOnlyBounds.bottom toyLowerOnlyBounds.top)
      (toyLowerOnlyLayers.linesCrossingAt toyLowerOnlyBounds.bottom) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro component
  refine Quotient.inductionOn component ?_
  intro atom _
  have hmem := atom.2
  simp only [toyLowerOnly_middle_empty, Finset.notMem_empty] at hmem

private theorem toyLowerOnly_connection_atoms :
    toyLowerOnlyLayers.toyConnectionAtoms toyLowerOnlyBounds.bottom toyLowerOnlyBounds.top = Finset.univ := by
  ext atom
  simp [LayerData.mem_toyConnectionAtoms, toyLowerOnlyLayers, toyLowerOnlyBounds,
    LayerBounds.bottom, LayerBounds.top]

private theorem toyLowerOnly_counted (line : toyLowerOnlyRaw.Line) :
    line ∈ toyLowerOnlyLayers.toyConnectedCrossings toyLowerOnly_orientation
      (toyLowerOnlyLayers.toyConnectionAtoms toyLowerOnlyBounds.bottom toyLowerOnlyBounds.top)
      (toyLowerOnlyLayers.linesCrossingAt toyLowerOnlyBounds.bottom) := by
  classical
  apply (toyLowerOnlyLayers.mem_toyConnectedCrossings _ _ _ _).mpr
  refine ⟨by rw [toyLowerOnly_crossings]; exact Finset.mem_univ _, ?_⟩
  let atom : toyLowerOnlyRaw.AtomIn
      (toyLowerOnlyLayers.toyConnectionAtoms toyLowerOnlyBounds.bottom toyLowerOnlyBounds.top) :=
    ⟨⟨0⟩, by rw [toyLowerOnly_connection_atoms]; exact Finset.mem_univ _⟩
  let graph := toyLowerOnlyRaw.inducedBondMultigraph toyLowerOnly_orientation
    (toyLowerOnlyLayers.toyConnectionAtoms toyLowerOnlyBounds.bottom toyLowerOnlyBounds.top)
  refine ⟨graph.componentOf atom, ⟨atom, rfl, toyLowerOnly_atom_on_line line⟩, Or.inl ?_⟩
  let other : toyLowerOnlyRaw.Line := ⟨⟨1 - line.val.val, by change 1 - line.val.val < 2; have hline : line.val.val < 2 := line.val.isLt; omega⟩⟩
  refine ⟨other, by rw [toyLowerOnly_crossings]; exact Finset.mem_univ _, ?_,
    atom, rfl, toyLowerOnly_atom_on_line other⟩
  intro heq
  have hval := congrArg (fun l : toyLowerOnlyRaw.Line => l.val.val) heq
  have hline : line.val.val < 2 := line.val.isLt
  dsimp [other] at hval
  omega

private theorem toyLowerOnly_count_eq_two :
    toyLowerOnlyLayers.toyConnectionCount toyLowerOnly_orientation
      toyLowerOnlyBounds.bottom toyLowerOnlyBounds.top toyLowerOnlyBounds.bottom = 2 := by
  have hset : toyLowerOnlyLayers.toyConnectedCrossings toyLowerOnly_orientation
      (toyLowerOnlyLayers.toyConnectionAtoms toyLowerOnlyBounds.bottom toyLowerOnlyBounds.top)
      (toyLowerOnlyLayers.linesCrossingAt toyLowerOnlyBounds.bottom) = Finset.univ := by
    exact Finset.eq_univ_of_forall toyLowerOnly_counted
  rw [LayerData.toyConnectionCount, hset, Finset.card_univ]
  exact Identity.card

private theorem toyLowerOnly_no_cross :
    toyLowerOnlyRaw.toyCrossBonds toyLowerOnly_orientation
      (toyLowerOnlyLayers.toyUpperAtoms toyLowerOnlyBounds.bottom toyLowerOnlyBounds.top)
      (toyLowerOnlyLayers.atomsAt toyLowerOnlyBounds.bottom) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro bond _
  exact toyLowerOnly_no_bond bond

/-- Kernel-checked interface obstruction: a full C molecule with two top and
two bottom ports, explicit `NoTwoOvSegments`, well-formed layers and forest
layers can have zero exceptions and `v*=2`, yet zero upper/lower bonds.
The numerical upper-selection hypotheses are intentionally not claimed. -/
theorem toy_layer_route_interface_obstruction :
    ∃ (M : RawIncidence) (data : LayerData M)
      (orientation : M.BondOrientationWellFormed),
      data.bounds.ellLo = 1 ∧ data.bounds.ellHi = 2 ∧ M.linkCount = 0 ∧
      M.IsFull ∧ M.IsCMolecule ∧ M.NoTwoOvSegments ∧ M.LinePathWellFormed ∧ M.ParentAcyclic ∧
      M.AtomsHaveTwoTopPorts ∧ M.AtomsHaveTwoBottomPorts ∧ data.WellFormed ∧
      data.toyCrossingCount data.bounds.bottom = 2 ∧ data.toyCrossingCount data.bounds.top = 2 ∧
      (∀ layer : AtomLayer data.bounds, (M.inducedBondMultigraph orientation (data.atomsAt layer)).IsForest) ∧
      data.toyExceptionalComponents orientation (data.toyMiddleAtoms data.bounds.bottom data.bounds.top)
        (data.linesCrossingAt data.bounds.bottom) = ∅ ∧
      data.toyConnectionCount orientation data.bounds.bottom data.bounds.top data.bounds.bottom = 2 ∧
      M.toyCrossBonds orientation (data.toyUpperAtoms data.bounds.bottom data.bounds.top)
        (data.atomsAt data.bounds.bottom) = ∅ := by
  exact ⟨toyLowerOnlyRaw, toyLowerOnlyLayers, toyLowerOnly_orientation,
    rfl, rfl, rfl, toyLowerOnly_full, toyLowerOnly_C, toyLowerOnly_noTwo,
    toyLowerOnly_linePath, toyLowerOnly_parentAcyclic,
    toyLowerOnly_twoTop, toyLowerOnly_twoBottom, toyLowerOnly_layer_wellFormed,
    toyLowerOnly_crossingCount _, toyLowerOnly_crossingCount _,
    fun layer => toyLowerOnly_forest _, toyLowerOnly_no_exceptional,
    toyLowerOnly_count_eq_two, toyLowerOnly_no_cross⟩

private abbrev toyLowerOnlyData : MoleculeData where
  incidence := toyLowerOnlyRaw
  layers := toyLowerOnlyLayers
  links := ⟨fun link => Fin.elim0 link.val⟩

private theorem toyLowerOnlyData_wellFormed : toyLowerOnlyData.WellFormed :=
  ⟨toyLowerOnly_linePath, toyLowerOnly_twoTop, toyLowerOnly_twoBottom,
    toyLowerOnly_parentAcyclic, toyLowerOnly_layer_wellFormed,
    ⟨fun first => Fin.elim0 first.val, fun link => Fin.elim0 link.val,
      fun link => Fin.elim0 link.val⟩⟩

private theorem toyLowerOnlyData_clauseB (layer : AtomLayer toyLowerOnlyBounds) :
    toyLowerOnlyData.Definition320ClauseBAt toyLowerOnlyData_wellFormed layer := by
  constructor
  · intro line _
    right
    exact (toyLowerOnly_crossings layer).symm ▸ Finset.mem_univ line
  · intro component
    let atom := Quotient.out component
    have hatom : atom.1 = (⟨0⟩ : toyLowerOnlyRaw.Atom) := by
      apply Identity.equivFin.injective
      apply Fin.ext
      have hbound := atom.1.val.isLt
      change atom.1.val.val = 0
      change atom.1.val.val < 1 at hbound
      omega
    exact ⟨⟨0⟩, (toyLowerOnly_crossings layer).symm ▸ Finset.mem_univ _,
      atom.1, ⟨atom.2, Quotient.out_eq component⟩, hatom.symm ▸ toyLowerOnly_atom_on_line ⟨0⟩⟩

private theorem toyLowerOnlyData_clauseD (layer : AtomLayer toyLowerOnlyBounds) :
    toyLowerOnlyData.Definition320ClauseDAt toyLowerOnlyData_wellFormed layer := by
  unfold MoleculeData.Definition320ClauseDAt
  split_ifs with hbottom
  · intro line _
    left
    let other : toyLowerOnlyRaw.Line :=
      ⟨⟨1 - line.val.val, by change 1 - line.val.val < 2; have hline : line.val.val < 2 := line.val.isLt; omega⟩⟩
    have hne : other ≠ line := by
      intro heq
      have hval := congrArg (fun l : toyLowerOnlyRaw.Line => l.val.val) heq
      have hline : line.val.val < 2 := line.val.isLt
      dsimp [other] at hval
      omega
    have hatom : (⟨0⟩ : toyLowerOnlyRaw.Atom) ∈ toyLowerOnlyLayers.atomsAt toyLowerOnlyBounds.bottom := by
      simp [LayerData.atomsAt, toyLowerOnlyLayers, RawIncidence.atomFinset]
    exact ⟨other, (toyLowerOnly_crossings _).symm ▸ Finset.mem_univ _, hne,
      ⟨0⟩, ⟨0⟩, hatom, hatom, toyLowerOnly_atom_on_line line,
      toyLowerOnly_atom_on_line other, Relation.EqvGen.refl _⟩
  · refine ⟨toyLowerOnlyBounds.bottom, ?_, ?_⟩
    · have hlo := layer.lower_le
      have hhi := layer.le_upper
      have hne : layer.1 ≠ 1 := by
        intro heq
        apply hbottom
        exact Subtype.ext heq
      change 1 ≤ layer.1 at hlo
      change layer.1 ≤ 2 at hhi
      change 1 + 1 = layer.1
      omega
    · intro line _
      exact Or.inr (Or.inr ((toyLowerOnly_crossings _).symm ▸ Finset.mem_univ _))

/-- Strengthened local interface diagnostic: even the exact original
Definition 3.20(1b) and (1d) root clauses permit counted lines with no upper
atom. This remains an interface obstruction: it does not assert the numerical
selection inequalities, all of F-membership, or phase-space goodness. -/
theorem toy_layer_route_rooted_interface_obstruction :
    ∃ (data : MoleculeData) (hdata : data.WellFormed)
      (orientation : data.incidence.BondOrientationWellFormed),
      data.incidence.IsFull ∧ data.incidence.IsCMolecule ∧ data.incidence.NoTwoOvSegments ∧
      data.incidence.linkCount = 0 ∧
      (∀ layer, data.Definition320ClauseBAt hdata layer) ∧
      (∀ layer, data.Definition320ClauseDAt hdata layer) ∧
      data.layers.toyCrossingCount data.layers.bounds.top = 2 ∧
      data.layers.toyExceptionalComponents orientation
        (data.layers.toyMiddleAtoms data.layers.bounds.bottom data.layers.bounds.top)
        (data.layers.linesCrossingAt data.layers.bounds.bottom) = ∅ ∧
      data.layers.toyConnectionCount orientation data.layers.bounds.bottom
        data.layers.bounds.top data.layers.bounds.bottom = 2 ∧
      data.incidence.toyCrossBonds orientation
        (data.layers.toyUpperAtoms data.layers.bounds.bottom data.layers.bounds.top)
        (data.layers.atomsAt data.layers.bounds.bottom) = ∅ :=
  ⟨toyLowerOnlyData, toyLowerOnlyData_wellFormed, toyLowerOnly_orientation,
    toyLowerOnly_full, toyLowerOnly_C, toyLowerOnly_noTwo, rfl,
    toyLowerOnlyData_clauseB, toyLowerOnlyData_clauseD, toyLowerOnly_crossingCount _,
    toyLowerOnly_no_exceptional, toyLowerOnly_count_eq_two, toyLowerOnly_no_cross⟩

end
end Boltzmann.Molecule
