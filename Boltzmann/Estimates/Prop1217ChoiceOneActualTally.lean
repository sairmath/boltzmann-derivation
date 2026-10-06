module

public import Boltzmann.Estimates.Prop1217ActualFreeChoiceOneDescent
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpRun
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpShapes
public import Boltzmann.Estimates.Prop1217ActualFreeStrongClassification

/-!
# Choice1 produces an actual original-Definition9.4 tally

Keep the physical SplittingData strong predicate used by the real bad
family, rather than replacing it by a stronger GoodnessContext record.
The first literal free pair is good44; the produced UP continuation has
no Four on this actual connected component. All tally counters refer to
one original input and one real cut history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem original_pair_bond {M : RawIncidence}
    (path : M.LinePathWellFormed) (_acyclic : M.ParentAcyclic)
    {n n' : M.Atom} (different : n ≠ n') (parent : M.OvParent n n') :
    M.PieceBondBetween Finset.univ {n, n'} n n' := by
  obtain ⟨upper, lower, upperAt, lowerAt, chain⟩ := parent
  obtain ⟨p, ownerP, sideP, edgeP⟩ := M.exists_port_of_edgeAtAtomOnSide upperAt
  obtain ⟨q, ownerQ, sideQ, edgeQ⟩ := M.exists_port_of_edgeAtAtomOnSide lowerAt
  have seesP : M.SeesAtom p n' := Or.inl ⟨sideP, lower, lowerAt, edgeP ▸ chain⟩
  have seesQ : M.SeesAtom q n := Or.inr ⟨sideQ, upper, upperAt, edgeQ ▸ chain⟩
  refine ⟨p, q, ownerP, ownerQ, ?_, ?_, seesP, seesQ⟩
  · exact M.piecePortForm_eq_bond_of_seesAtom path (by simp [SegmentIntact])
      (by simp) (by simpa only [ownerP] using different.symm) seesP
  · exact M.piecePortForm_eq_bond_of_seesAtom path (by simp [SegmentIntact])
      (by simp) (by simpa only [ownerQ] using different) seesQ

private theorem original_pair_shape {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {layers : LayerData M} {n n' : M.Atom} (primitive : M.PrimitivePair layers n n') :
    M.PieceIsFortyFour Finset.univ {n, n'} := by
  have different : n ≠ n' := by
    intro same
    have reach := M.precedes_of_ovParent path primitive.2.1
    subst n'
    exact acyclic n reach
  have degree (a : M.Atom) (member : a ∈ ({n, n'} : Finset M.Atom)) :
      M.pieceDegree Finset.univ {n, n'} a = 4 := by
    rw [M.pieceDegree_eq_degreeIn path regular member, M.degreeIn_univ_eq_degree path acyclic]
    exact (M.forall_degree_eq_four_iff_isFull path acyclic top bottom).mpr full a
  exact ⟨n, n', different, rfl, original_pair_bond path acyclic different primitive.2.1,
    degree n (by simp), degree n' (by simp)⟩

private theorem choice_one_tally
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (full : M.IsFull) (connected : M.IsOvConnected Finset.univ)
    (layers : LayerData M) (descent : M.DescendantOvParentChain layers)
    {d : ℕ} (D : M.SplittingData d) {n n' : M.Atom}
    (primitive : M.PrimitivePair layers n n')
    (strong : M.definition124IsStronglyDegenerate layers D n n') :
    ∃ T : M.proposition1217Tally,
      T.start = Finset.univ ∧ 1 ≤ T.goodCount D ∧ T.fourCount = 0 ∧
      T.fortyFourCount = 1 ∧ T.thirtyThreeBCount = 0 ∧
      T.steps.head? = some (Finset.univ, {n, n'}) := by
  have shape := original_pair_shape path acyclic regular top bottom full primitive
  have different : n ≠ n' := by
    intro same
    have reach := M.precedes_of_ovParent path primitive.2.1
    subst n'
    exact acyclic n reach
  have good : M.GoodFortyFour Finset.univ {n, n'} D :=
    M.definition124_goodFortyFour_wholeMolecule different shape strong
  let first : M.proposition1217Run := {
    start := Finset.univ
    steps := [(Finset.univ, {n, n'})]
    piece_subset := by intro sa member; simp only [List.mem_singleton] at member; subst sa; exact Finset.subset_univ _
    elementary := by intro sa member; simp only [List.mem_singleton] at member; subst sa; exact Or.inr (Or.inr (Or.inr (Or.inr shape)))
    chain := by simp
    head := by intro sa member; simpa using congrArg Prod.fst (Option.mem_some_iff.mp member).symm }
  let st := M.pairState n n'
  have invariant : M.UpInvariant st := M.pairState_upInvariant n n'
  have mono : M.MonoProperty st := M.pairState_monoProperty path acyclic full layers descent primitive
  obtain ⟨fin, reach, terminal⟩ := M.exists_terminal_upRun acyclic st invariant
  obtain ⟨steps, trace⟩ := M.toyUpRun_of_upReaches reach
  obtain ⟨tail, start, recorded, four, _counts⟩ := proposition1218_upRun_exists_tally
    path acyclic regular top bottom noTwo trace invariant mono terminal
  obtain ⟨no33B, no44⟩ := proposition1218_upRun_tally_exceptionalCounts_eq_zero
    path acyclic regular top bottom noTwo trace invariant mono recorded
  have mid : tail.start = first.remaining := by
    rw [start]
    rfl
  let T := first.appendTally tail mid
  have upFour : M.toyUpCount M.PieceIsFour steps = 0 := by
    have bound := M.upTrace_count_le_untouchedComponents path acyclic regular top bottom
      trace.upTrace invariant mono
    rw [M.untouchedComponents_pairState_eq_empty connected n n', Finset.card_empty] at bound
    omega
  have notFour : ¬ M.PieceIsFour Finset.univ {n, n'} := by
    rintro ⟨a, equal, _⟩
    have := congrArg Finset.card equal
    rw [Finset.card_pair different, Finset.card_singleton] at this
    omega
  have not33B : ¬ M.PieceIsThirtyThreeB Finset.univ {n, n'} := by
    rintro ⟨⟨a, b, _, carrier, _, degreeA, _⟩, _⟩
    have aIn : a ∈ ({n, n'} : Finset M.Atom) := by rw [carrier]; simp
    have originalDegree := M.pieceDegree_eq_degreeIn path regular (S := Finset.univ) aIn
    rw [M.degreeIn_univ_eq_degree path acyclic,
      (M.forall_degree_eq_four_iff_isFull path acyclic top bottom).mpr full a] at originalDegree
    omega
  refine ⟨T, rfl, ?_, ?_, ?_, ?_, rfl⟩
  · dsimp only [T]
    rw [proposition1217_appendTally_goodCount]
    have firstGood : first.goodCount D = 1 := by
      simp [proposition1217Run.goodCount, first, show M.IsGoodPiece Finset.univ {n, n'} D from
        Or.inr (Or.inr (Or.inr (Or.inl good)))]
    rw [firstGood]
    omega
  · dsimp only [T]
    rw [proposition1217_appendTally_fourCount, four, upFour]
    simp [proposition1217Run.fourCount, first, notFour]
  · change (first.steps ++ tail.steps).countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 1
    rw [List.countP_append]
    change _ + tail.fortyFourCount = 1
    rw [no44]
    simp [first, shape]
  · change (first.steps ++ tail.steps).countP (fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) = 0
    rw [List.countP_append]
    change _ + tail.thirtyThreeBCount = 0
    rw [no33B]
    simp [first, not33B]

/-- On the actual connected free component, a primitive strongly-degenerate
physical pair produces Choice1's complete original tally and exact counters.
The original source forest discharges the native descent/MONO input. -/
theorem q1217_actual_free_choice_one_original_tally
    (data : MoleculeData) (wf : data.WellFormed)
    (forest : ∀ layer, data.ExactLayerClusterGraphIsForest wf layer)
    (regular : data.incidence.IsRegular) (full : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A) :
    let F := generalCutOutputData data wf A true
    ∀ (_connected : F.incidence.IsOvConnected Finset.univ) (d : ℕ)
      (D : F.incidence.SplittingData d) (n n' : F.incidence.Atom),
      F.incidence.PrimitivePair F.layers n n' →
      F.incidence.definition124IsStronglyDegenerate F.layers D n n' →
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧ 1 ≤ T.goodCount D ∧ T.fourCount = 0 ∧
        T.fortyFourCount = 1 ∧ T.thirtyThreeBCount = 0 ∧
        T.steps.head? = some (Finset.univ, {n, n'}) := by
  intro F connected d D n n' primitive strong
  let wfF := generalCutOutputData_wellFormed data wf A true
  exact choice_one_tally wfF.linePathWellFormed wfF.parentAcyclic
    (generalCutOutputData_isRegular data wf A regular true)
    wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts
    (p1218_actual_output_noTwoOvSegments data wf noTwo A true)
    (ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf A full)
    connected F.layers (q1217_actual_free_choice_one_descent data wf forest A convex) D primitive strong

end Boltzmann.HardSphere
