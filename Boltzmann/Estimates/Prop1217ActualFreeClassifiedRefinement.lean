module

public import Boltzmann.Estimates.Prop1217ActualFreeFiniteOvRefinement
public import Boltzmann.Estimates.Prop1217ActualFreePrimitiveReflection

/-!
# Actual finite refinement leaves only original primitive strong pairs

Use the original physical point, actual free-cut reader and the finite
full-Ov refinement. A remaining bad 33A is strongly degenerate on the
immediate source, and must be primitive in one of its two orientations:
otherwise the actual finite refinement already made it good. Neither
classification nor an exception count is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The original point produces a legal finite refinement whose remaining
bad33A pairs are primitive and strongly degenerate on the immediate source.
The old corrected-good credits, elementary inventory and Four count remain. -/
theorem q1217_actual_free_classified_refinement
    (source : MoleculeData) (wf : source.WellFormed)
    (regular : source.incidence.IsRegular) (full : source.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset source.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen source.incidence.Parent a c →
      Relation.TransGen source.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : source.incidence.SplittingData d) :
    let F := generalCutOutputData source wf A true
    let atoms := generalCutOutputAtomEquiv source wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData source wf A true D
    let point : Definition94Variables d F.incidence :=
      ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, {point}, F.links, F.layers⟩
    ∀ (gain : InitialGainSet F)
      (_phase : ∀ z ∈ ({point} : Set _), ∀ e f,
        F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
      (_monotone : TimeMonotone F.incidence {point})
      (T : F.incidence.proposition1217Tally) (_whole : T.start = Finset.univ),
    ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
      tree.subCases ≤ 2 ^ Fintype.card F.incidence.Atom ∧
      ∀ branch : tree.Branch,
        branch.Legal ⟨q1217TallyComponents T, {point}⟩ ∧
        (branch.run ⟨q1217TallyComponents T, {point}⟩).molecule.Sound ∧
        (branch.run ⟨q1217TallyComponents T, {point}⟩).restriction ⊆ {point} ∧
        (∀ Y ∈ (branch.run ⟨q1217TallyComponents T, {point}⟩).molecule, Y.IsElementary) ∧
        GoodnessContext.fourCount (branch.run ⟨q1217TallyComponents T, {point}⟩).molecule = T.fourCount ∧
        (let output := branch.run ⟨q1217TallyComponents T, {point}⟩
         let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
         (∀ i X, output.molecule[i]? = some X → X.IsThirtyThreeA →
           ¬ InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take i) X →
           ∃ n n', n ≠ n' ∧ X.atoms = {n, n'} ∧
             source.incidence.definition124IsStronglyDegenerate source.layers D (decode n) (decode n') ∧
             (source.incidence.PrimitivePair source.layers (decode n) (decode n') ∨
               source.incidence.PrimitivePair source.layers (decode n') (decode n))) ∧
         ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Y,
           (q1217TallyComponents T)[j]? = some Y →
           InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
             ∃ Z, output.molecule[index j]? = some Z ∧
               InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (index j)) Z) := by
  intro F atoms decode nativeD point ctx gain phase monotone T whole
  obtain ⟨tree, bound, outputs⟩ := q1217_actual_free_finite_ov_refinement source wf regular full
    forest A nativeD nativeD.eps {point} gain phase monotone T whole
  refine ⟨tree, bound, ?_⟩
  intro branch
  obtain ⟨legal, sound, subset, elementary, four, finished, kept⟩ := outputs branch
  refine ⟨legal, sound, subset, elementary, four, ?_, kept⟩
  intro i X atX shape bad
  obtain ⟨n, n', different, pair, strong⟩ :=
    q1217_actual_free_bad33A_original_strongly_degenerate source wf regular full noTwo A convex D
      gain T tree branch i X shape bad
  have bond : X.BondBetween n n' := by
    obtain ⟨a, b, distinct, carrier, bond, _, _⟩ := shape.1
    rcases pair_eq_cases distinct (carrier.symm.trans pair) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact bond
    · obtain ⟨p, q, hp, hq, bp, bq, seesP, seesQ⟩ := bond
      exact ⟨q, p, hq, hp, bq, bp, seesQ, seesP⟩
  have adjacent : F.incidence.OvAdjacent n n' := by
    obtain ⟨p, _q, atN, _atN', _bp, _bq, sees, _⟩ := bond
    cases side : F.incidence.portSide p with
    | bottom => exact Or.inl (atN ▸ F.incidence.ovParent_of_seesAtom_bottom side sees)
    | top => exact Or.inr (atN ▸ F.incidence.ovParent_of_seesAtom_top side sees)
  refine ⟨n, n', different, pair, strong, ?_⟩
  rcases adjacent with forward | backward
  · apply Or.inl
    apply q1217_actual_free_primitive_to_source source wf A convex n n'
    by_contra nonprimitive
    exact bad (finished i X atX shape n n' pair forward nonprimitive)
  · apply Or.inr
    apply q1217_actual_free_primitive_to_source source wf A convex n' n
    by_contra nonprimitive
    exact bad (finished i X atX shape n' n (pair.trans (Finset.pair_comm n n')) backward nonprimitive)

end Boltzmann.HardSphere
