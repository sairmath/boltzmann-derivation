module

public import Boltzmann.Molecule.Cutting.ToyCutMainRunShapes
public import Boltzmann.Molecule.Cutting.ToyCutOutputCountTransfer
public import Boltzmann.Molecule.Cutting.ToyCutExecutionC
public import Boltzmann.Molecule.Cutting.ToyCutMainEmptyLinks
public import Boltzmann.Molecule.Cutting.ToyCutWholeComponent
public import Boltzmann.Molecule.Cutting.ToyPlusGain

/-!
# Proposition 11.14 counts on the actual macro-first output list

Locked source: arXiv:2408.07818v3, printed pages 112--113, equation (11.6).
The same legal original run is replayed on complete well-formed molecules.
Its pointwise output-shape correspondence transfers the original counts.
The rational coefficient, original X, and its induced component penalty are
unchanged. Positive rho is explicit. The delta ratio and NoTwo hypotheses remain
inside the original Model I plus input. This file counts atomic shapes of
actual outputs; the separate no-empty-end and
whole-component statements identify each such output with one complete
component. Definition 9.4 goodness uses its own actual reader proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

private theorem exists_related {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (paired : List.Forall₂ R xs ys) :
    ∀ x ∈ xs, ∃ y ∈ ys, R x y := by
  induction paired with
  | nil => simp only [List.not_mem_nil, false_implies, implies_true]
  | @cons x y xs ys h _ ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y, List.mem_cons_self .., h⟩
      · obtain ⟨b, hb, hab⟩ := ih a ha
        exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

/-- The actual complete macro-first execution has elementary atomic
outputs, at most comp(X) four outputs, and the original rational thirty-three
lower bound. The same original run and fixed X are used in every conclusion. -/
theorem toyCutModelIPlus_actual_outputs (data : MoleculeData) (hdata : data.WellFormed)
    (htop : data.incidence.AtomsHaveTwoTopPorts)
    (hbottom : data.incidence.AtomsHaveTwoBottomPorts)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ} {delta : ℚ}
    (h : data.incidence.ToyModelIPlus orientation U D rho delta) (hpos : 0 < rho)
    {fin : RawIncidence.ToyMainState data.incidence}
    {steps : List (RawIncidence.ToyMainState data.incidence ×
      RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyMainRun .modelIPlus U D
      (data.incidence.toyX orientation U D) data.incidence.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    let actual := data.incidence.toyCutMainActions h.1.cMolecule Finset.univ data hdata
      data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
    (∀ output ∈ actual.outputs, output.WellFormed ∧
      output.incidence.PieceIsElementary Finset.univ Finset.univ) ∧
    (actual.outputs.filter fun output =>
      decide (output.incidence.PieceIsFour Finset.univ Finset.univ)).length ≤
      data.incidence.bondComponentNumber (data.incidence.toyX orientation U D) ∧
    (((data.incidence.toyX orientation U D).card : ℚ) - 1) / 5 -
      data.incidence.bondComponentNumber (data.incidence.toyX orientation U D) ≤
      ((actual.outputs.filter fun output =>
        decide (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length : ℚ) := by
  let M := data.incidence
  let actual := M.toyCutMainActions h.1.cMolecule Finset.univ data hdata
    M.toyCutInitialStateMap (steps.map Prod.snd)
  have paired := run.toyCut_outputs_shapes hdata.linePathWellFormed h.1.cMolecule
    h.1.disjoint (by simp [RawIncidence.toyMainInitial, RawIncidence.initialUpState])
    data hdata M.toyCutInitialStateMap
  have original := M.toy_proposition1114 hdata.linePathWellFormed hdata.parentAcyclic
    htop hbottom h hpos run hfin
  have four := M.toyCutOutput_count_eq M.PieceIsFour
    (fun output => output.incidence.PieceIsFour Finset.univ Finset.univ)
    (List.Forall₂.imp (fun _ _ hp => hp.2.1) paired)
  have thirtyThree := M.toyCutOutput_count_eq M.PieceIsThirtyThree
    (fun output => output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)
    (List.Forall₂.imp (fun _ _ hp => hp.2.2) paired)
  refine ⟨?_, four.trans_le original.2.1, ?_⟩
  · intro output hm
    obtain ⟨entry, he, hp⟩ := exists_related paired output hm
    exact ⟨actual.outputsWellFormed output hm, hp.1.mpr (original.1 entry he)⟩
  · exact original.2.2.trans_eq (congrArg (fun n : ℕ => (n : ℚ)) thirtyThree.symm)

/-- With the source no-empty-end condition, each emitted elementary
molecule has exactly one actual complete edge component. Empty ends are
excluded by actual execution, rather than ignored by an atom-only count. -/
theorem toyCutModelIPlus_actual_components (data : MoleculeData) (hdata : data.WellFormed)
    (htop : data.incidence.AtomsHaveTwoTopPorts)
    (hbottom : data.incidence.AtomsHaveTwoBottomPorts)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ} {delta : ℚ}
    (h : data.incidence.ToyModelIPlus orientation U D rho delta) (hpos : 0 < rho)
    (hempty : data.incidence.emptyEndEdges = ∅)
    {fin : RawIncidence.ToyMainState data.incidence}
    {steps : List (RawIncidence.ToyMainState data.incidence ×
      RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyMainRun .modelIPlus U D
      (data.incidence.toyX orientation U D) data.incidence.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    let actual := data.incidence.toyCutMainActions h.1.cMolecule Finset.univ data hdata
      data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
    ∀ output ∈ actual.outputs, Nat.card output.incidence.MoleculeComponent = 1 := by
  have shapes := data.toyCutModelIPlus_actual_outputs hdata htop hbottom h hpos run hfin
  have allC := data.incidence.toyCutMainActions_isCMolecule h.1.cMolecule
    Finset.univ data hdata data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
  have noEmpty := data.incidence.toyCutMainActions_emptyEndEdges h.1.cMolecule
    Finset.univ data hdata data.incidence.toyCutInitialStateMap (steps.map Prod.snd) hempty
  dsimp only
  intro output member
  exact output.toy_wholeElementary_moleculeComponent_card (shapes.1 output member).1
    (allC.1 output member) (noEmpty.1 output member) (shapes.1 output member).2

end Boltzmann.Molecule.MoleculeData
