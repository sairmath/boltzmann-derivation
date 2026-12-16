module

public import Boltzmann.Molecule.Cutting.ToyCutDownShapes
public import Boltzmann.Molecule.Cutting.ToyCutUpCountTransfer
public import Boltzmann.Molecule.Cutting.ToyModelIIAllDown

/-!
# The supplied Model II lower run on its actual free molecule

Proposition 11.19 first cuts the whole lower layer as free, then runs DOWN
on that free branch. The original free-piece incidence and the actual
complete molecule are related by an explicit state map. Every actual
output has the original entry's shape before counters are transferred.
The lower branch has no ThirtyThree output pointwise; this is not inferred
from a total-count identity. No new DOWN run or executor is selected here.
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

/-- The same complete lower DOWN trace has well-formed elementary actual
outputs, exactly one Four, and no ThirtyThree output. The supplied state
map identifies its real initial atoms and ports, rather than just counts. -/
theorem toyCutModelII_lower_actual (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {fin : (M.toyFreePiece D).toyReverse.UpState}
    {steps : List ((M.toyFreePiece D).toyReverse.UpState × Finset (M.toyFreePiece D).Atom)}
    {ops : List (ToyMainAction (M.toyFreePiece D))}
    (run : (M.toyFreePiece D).ToyDownRun
      (M.toyFreePiece D).toyReverse.initialUpState steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (hfin : fin.remaining = ∅)
    (data : MoleculeData) (hdata : data.WellFormed)
    (stateMap : ((M.toyFreePiece D).toyRefinementPiece Finset.univ Finset.univ).ToyCutIncidenceMap data.incidence) :
    let F := M.toyFreePiece D
    let actual := F.toyCutMainActions (M.toyFreePiece_isCMolecule hmodel.cMolecule D)
      Finset.univ data hdata stateMap ops
    (∀ output ∈ actual.outputs, output.WellFormed ∧
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThree Finset.univ Finset.univ) ∧
    (actual.outputs.filter fun output => decide
      (output.incidence.PieceIsFour Finset.univ Finset.univ)).length = 1 ∧
    (actual.outputs.filter fun output => decide
      (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length = 0 := by
  let F := M.toyFreePiece D
  have fc : F.IsCMolecule := M.toyFreePiece_isCMolecule hmodel.cMolecule D
  have fp : F.LinePathWellFormed :=
    M.toyFreePiece_linePath hpath hmodel.cMolecule hmodel.lower_noBottom
  let actual := F.toyCutMainActions fc Finset.univ data hdata stateMap ops
  have shapes := ToyDownRun.toyCut_outputs_shapes F fp fc run paired
    F.toyReverse.toyUp_initial_invariant data hdata stateMap
  obtain ⟨original, originalFour, originalThirtyThree, _⟩ :=
    M.toyModelII_lower_down_all hpath hacyclic htop hbottom hmodel run hfin
  have four := F.toyReverse.toyCutOutput_count_eq_of_nonempty_entries F.PieceIsFour
    (fun output => output.incidence.PieceIsFour Finset.univ Finset.univ)
    (fun S h => by
      have hc := F.card_eq_one_of_pieceIsFour (S := S) h
      simp only [Finset.card_empty] at hc
      omega)
    (List.Forall₂.imp (fun _ _ hp => hp.2.1) shapes)
  have thirtyThree := F.toyReverse.toyCutOutput_count_eq_of_nonempty_entries F.PieceIsThirtyThree
    (fun output => output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)
    (fun S h => by
      have hc := F.card_eq_two_of_pieceIsThirtyThree (S := S) h
      simp only [Finset.card_empty] at hc
      omega)
    (List.Forall₂.imp (fun _ _ hp => hp.2.2) shapes)
  refine ⟨?_, four.trans originalFour, thirtyThree.trans originalThirtyThree⟩
  intro output member
  obtain ⟨entry, he, hp⟩ := exists_related shapes output member
  obtain ⟨hentry, hne⟩ := List.mem_filter.mp he
  have hnonempty : entry.2.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (of_decide_eq_true hne)
  have horiginal := original entry hentry hnonempty
  have helem : F.PieceIsElementary entry.1.remaining entry.2 := by
    rcases horiginal with hthree | hfour
    · exact F.pieceIsElementary_of_pieceIsThree hthree
    · exact F.pieceIsElementary_of_pieceIsFour hfour
  refine ⟨actual.outputsWellFormed output member, hp.1.mpr helem, ?_⟩
  intro h33
  have htwo := F.card_eq_two_of_pieceIsThirtyThree (hp.2.2.mp h33)
  rcases horiginal with hthree | hfour
  · have hone := F.card_eq_one_of_pieceIsThree hthree
    omega
  · have hone := F.card_eq_one_of_pieceIsFour hfour
    omega

end Boltzmann.Molecule.RawIncidence
