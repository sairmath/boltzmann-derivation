module

public import Boltzmann.Molecule.Cutting.ToyCutThreeCompShapes
public import Boltzmann.Molecule.Cutting.ToyCutUpCountTransfer
public import Boltzmann.Molecule.Cutting.ToyModelIIEmptyTerminal

/-!
# The supplied Model II upper run on its saved fixed molecule

The initial raw carrier is U, while the actual molecule is the fixed output
saved when the whole lower layer was cut. Its explicit original-state map
carries each supplied 3COMPUP record to the corresponding real output.
Original elementarity and the component-potential estimate are reused for
that same trace, including arbitrary empty-survivor terminal phases.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

private theorem exists_related {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (paired : List.Forall₂ R xs ys) :
    ∀ x ∈ xs, ∃ y ∈ ys, R x y := by
  induction paired with
  | nil => simp
  | @cons x y xs ys h _ ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y, List.mem_cons_self .., h⟩
      · obtain ⟨b, hb, hab⟩ := ih a ha
        exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

/-- On the actual saved upper molecule, the supplied complete 3COMPUP
run emits elementary outputs, no Four, and at least the original
`#comp(X)/10` ThirtyThree outputs. The exact original ThirtyThree count
is retained, before the numerical potential bound is applied. -/
theorem toyCutModelII_upper_actual (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : M.ToyModelII orientation U D rho c)
    {fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    {ops : List (ToyMainAction M)}
    (run : M.ToyThreeCompRun (M.toyThreeCompInitial U) steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (hfin : fin.up.remaining = ∅)
    (data : MoleculeData) (hdata : data.WellFormed)
    (stateMap : (M.toyRefinementPiece U U).ToyCutIncidenceMap data.incidence) :
    let actual := M.toyCutMainActions hmodel.1.cMolecule U data hdata stateMap ops
    (∀ output ∈ actual.outputs, output.WellFormed ∧
      output.incidence.PieceIsElementary Finset.univ Finset.univ) ∧
    (actual.outputs.filter fun output => decide
      (output.incidence.PieceIsFour Finset.univ Finset.univ)).length = 0 ∧
    (actual.outputs.filter fun output => decide
      (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length =
        M.toyUpCount M.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) ∧
    (M.bondComponentNumber (M.toyX orientation U D) : ℚ) / 10 ≤
      ((actual.outputs.filter fun output => decide
        (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length : ℚ) := by
  let actual := M.toyCutMainActions hmodel.1.cMolecule U data hdata stateMap ops
  have shapes := run.toyCut_outputs_shapes hpath hmodel.1.cMolecule paired
    (Finset.empty_subset _) data hdata stateMap
  have hcross : (M.toyCrossBonds orientation U D).Nonempty := by
    have hc := M.toy_cross_card_eq_X_card orientation U D hmodel.2.1
    have hx := hmodel.2.2.1
    apply Finset.card_pos.mp
    omega
  have hconn := M.toy_isOvConnected_of_bond_preconnected hpath hmodel.1.cMolecule
    (hmodel.1.preconnected hcross)
  obtain ⟨hnoTop, hforest, hdegree, hcomponents, _, hpotential⟩ :=
    toyModelII_upper_initial hpath hacyclic htop hbottom hmodel
  obtain ⟨original, originalFour, originalGain⟩ :=
    run.complete_spec_of_remaining_empty M hpath hacyclic hmodel.1.cMolecule
      htop hbottom hmodel.1.noTwoOvSegments hconn hfin hnoTop hforest hdegree hcomponents
  have four := M.toyCutOutput_count_eq_of_nonempty_entries M.PieceIsFour
    (fun output => output.incidence.PieceIsFour Finset.univ Finset.univ)
    (fun S h => by
      have hc := M.card_eq_one_of_pieceIsFour (S := S) h
      simp only [Finset.card_empty] at hc
      omega)
    (List.Forall₂.imp (fun _ _ hp => hp.2.1) shapes)
  have thirtyThree := M.toyCutOutput_count_eq_of_nonempty_entries M.PieceIsThirtyThree
    (fun output => output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)
    (fun S h => by
      have hc := M.card_eq_two_of_pieceIsThirtyThree (S := S) h
      simp only [Finset.card_empty] at hc
      omega)
    (List.Forall₂.imp (fun _ _ hp => hp.2.2) shapes)
  refine ⟨?_, four.trans originalFour, thirtyThree, ?_⟩
  · intro output member
    obtain ⟨entry, he, hp⟩ := exists_related shapes output member
    obtain ⟨hentry, hne⟩ := List.mem_filter.mp he
    have hnonempty : entry.2.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (of_decide_eq_true hne)
    obtain ⟨source, hsource, hprojection⟩ := List.mem_map.mp hentry
    have helem := original source hsource (by simpa only [← hprojection] using hnonempty)
    exact ⟨actual.outputsWellFormed output member,
      hp.1.mpr (by simpa only [← hprojection] using helem)⟩
  · exact (hpotential.trans originalGain).trans_eq
      (congrArg (fun n : ℕ => (n : ℚ)) thirtyThree).symm

end Boltzmann.Molecule.RawIncidence
