module

public import Boltzmann.Molecule.Cutting.Section15MaintrCoreTerminal
public import Boltzmann.Molecule.Cutting.Section15TransInvariantFour
public import Boltzmann.Molecule.Cutting.Section15MaintrSeedHit

/-!
# Structural initial conditions imply actual MAINTR core exhaustion

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(3)--(4),
printed page 184, and the referenced Definition 13.12. The existing
Section 11 near-proper lemmas apply to the literal central core steps:
upper singletons, UNSPLIT upper pairs, greedy repair and final singletons.
The degree-three/four condition is derived at every resulting state from
a retained proper reference, not assumed at termination.

The initial structural interface records the actual surviving base forest,
initial properness and degrees, and upper atoms' unique surviving base
neighbor. It does not assert that the source preprocessing and SELECT2
have produced these conditions. Given a connected original base with at
least one atom already removed, the actual maximal run exhausts the base
and upper region. No final completion or final degree premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Structural input at the actual preprocessed state, not a final-state
certificate or a declaration that the original Option 2 bridge is closed. -/
structure Section15MaintrCorePreprocessed (M : RawIncidence)
    (A U S₀ : Finset M.Atom) : Prop where
  disjoint : Disjoint A U
  proper : M.ToyProper S₀ (S₀ ∩ A)
  degrees : ∀ n ∈ S₀ ∩ A, M.degreeIn S₀ n = 3 ∨ M.degreeIn S₀ n = 4
  forest : (M.bondSimpleGraph (S₀ ∩ A)).IsAcyclic
  uniqueBaseNeighbor : ∀ u ∈ S₀ ∩ U, ∀ a ∈ S₀ ∩ A, ∀ b ∈ S₀ ∩ A,
    M.BondAdjacent u a → M.BondAdjacent u b → a = b

/-- Each literal core step preserves a genuine near-proper reference on
the actual surviving base. Initial neighbor uniqueness and forestness
restrict along the proved surviving-set inclusion. -/
theorem Section15MaintrCoreStep.nearProper {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    {A U S₀ S T : Finset M.Atom} {op : ToyMainAction M}
    (initial : M.Section15MaintrCorePreprocessed A U S₀)
    (step : M.Section15MaintrCoreStep A U S op T) (subset : S ⊆ S₀)
    (near : ∃ R, M.ToyNearProper R S (S ∩ A)) :
    ∃ R, M.ToyNearProper R T (T ∩ A) := by
  obtain ⟨R, near⟩ := near
  have degrees := fun n member => near.degree_three_or_four (n := n) member
  have forest := M.toy_forest_subset (show S ∩ A ⊆ S₀ ∩ A from
    fun _ member => Finset.mem_inter.mpr
      ⟨subset (Finset.mem_inter.mp member).1, (Finset.mem_inter.mp member).2⟩) initial.forest
  have outside {n : M.Atom} (member : n ∈ S ∩ U) : n ∉ A :=
    fun inA => (Finset.disjoint_left.mp initial.disjoint) inA (Finset.mem_inter.mp member).2
  have unique {n : M.Atom} (member : n ∈ S ∩ U) :
      ∀ a ∈ S ∩ A, ∀ b ∈ S ∩ A,
        M.BondAdjacent n a → M.BondAdjacent n b → a = b := by
    intro a ha b hb first second
    exact initial.uniqueBaseNeighbor n
      (Finset.mem_inter.mpr ⟨subset (Finset.mem_inter.mp member).1,
        (Finset.mem_inter.mp member).2⟩) a
      (Finset.mem_inter.mpr ⟨subset (Finset.mem_inter.mp ha).1,
        (Finset.mem_inter.mp ha).2⟩) b
      (Finset.mem_inter.mpr ⟨subset (Finset.mem_inter.mp hb).1,
        (Finset.mem_inter.mp hb).2⟩) first second
  have eraseBase {n : M.Atom} (notBase : n ∉ A) : S.erase n ∩ A = S ∩ A := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · tauto
    · rintro ⟨inS, inA⟩
      exact ⟨⟨fun equal => notBase (equal ▸ inA), inS⟩, inA⟩
  have pairBase {n p : M.Atom} (notBase : n ∉ A) :
      (S \ {n, p}) ∩ A = (S ∩ A).erase p := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_erase, not_or]
    constructor
    · tauto
    · rintro ⟨different, inS, inA⟩
      exact ⟨⟨inS, fun equal => notBase (equal ▸ inA), different⟩, inA⟩
  cases step with
  | upperSingle proper lowest noThree =>
      refine ⟨S, ?_⟩
      rw [Finset.sdiff_singleton_eq_erase, eraseBase (outside lowest.1)]
      apply M.toy_upper_single_lower_nearProper path acyclic allC noTwo
        proper Finset.inter_subset_left degrees (Finset.mem_inter.mp lowest.1).1
        (fun member => outside lowest.1 (Finset.mem_inter.mp member).2) (unique lowest.1)
      intro q member adjacent three
      exact noThree ⟨q, member, adjacent, three⟩
  | upperPair proper lowest member adjacent three =>
      refine ⟨S, ?_⟩
      rw [pairBase (outside lowest.1)]
      exact proper.cut_cross_pair path acyclic allC noTwo
        Finset.inter_subset_left degrees forest
        (fun inBase => outside lowest.1 (Finset.mem_inter.mp inBase).2) member three
        (fun q inBase edge => unique lowest.1 q inBase _ member edge adjacent)
  | @repair action _ legal =>
      refine ⟨R, ?_⟩
      have base : (S \ action.atoms) ∩ A = (S ∩ A) \ action.atoms := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      rw [base]
      exact legal.inter.nearProper path acyclic allC noTwo near Finset.inter_subset_left forest
  | @finalSingle n proper _ member three =>
      refine ⟨S, ?_⟩
      rw [Finset.sdiff_singleton_eq_erase]
      have base : S.erase n ∩ A = (S ∩ A).erase n := by
        ext q
        simp only [Finset.mem_erase, Finset.mem_inter]
        tauto
      rw [base]
      exact proper.erase_three path acyclic allC noTwo
        Finset.inter_subset_left degrees forest member three

/-- The retained reference exists at the end of every actual finite
prefix, even while greedy repair is in progress. -/
theorem Section15MaintrCoreRun.nearProper_final {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    {A U S₀ S T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (initial : M.Section15MaintrCorePreprocessed A U S₀)
    (run : M.Section15MaintrCoreRun A U S steps T) (subset : S ⊆ S₀)
    (near : ∃ R, M.ToyNearProper R S (S ∩ A)) :
    ∃ R, M.ToyNearProper R T (T ∩ A) := by
  induction run with
  | nil => exact near
  | cons step _ ih =>
      apply ih
      · rw [step.remaining_eq]
        exact Finset.sdiff_subset.trans subset
      · exact step.nearProper path acyclic allC noTwo initial subset near

/-- The same invariant holds at every recorded actual pre-state. -/
theorem Section15MaintrCoreRun.nearProper_entries {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    {A U S₀ S T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (initial : M.Section15MaintrCorePreprocessed A U S₀)
    (run : M.Section15MaintrCoreRun A U S steps T) (subset : S ⊆ S₀)
    (near : ∃ R, M.ToyNearProper R S (S ∩ A)) :
    ∀ entry ∈ steps, ∃ R, M.ToyNearProper R entry.1 (entry.1 ∩ A) := by
  induction run with
  | nil => simp
  | cons step _ ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | member
      · exact near
      · apply ih _ (step.nearProper path acyclic allC noTwo initial subset near) entry member
        rw [step.remaining_eq]
        exact Finset.sdiff_subset.trans subset

/-- The final degree range follows solely from the structural initial
proper state and the actual core run, not from a final degree hypothesis. -/
theorem Section15MaintrCoreRun.degrees_final {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    {A U S₀ T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (initial : M.Section15MaintrCorePreprocessed A U S₀)
    (run : M.Section15MaintrCoreRun A U S₀ steps T) :
    ∀ n ∈ T ∩ A, M.degreeIn T n = 3 ∨ M.degreeIn T n = 4 := by
  obtain ⟨R, near⟩ := run.nearProper_final path acyclic allC noTwo initial
    (Finset.Subset.refl _) ⟨S₀, initial.proper.nearProper_refl initial.degrees⟩
  exact fun _ member => near.degree_three_or_four member

/-- A terminal actual run has no central atoms left when the connected
original base had already lost an atom. The initial structural conditions
derive the final degrees; connectedness rules out an all-four residual. -/
theorem Section15MaintrCoreRun.central_empty_of_terminal {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A U S₀ T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (initial : M.Section15MaintrCorePreprocessed A U S₀)
    (connected : (M.bondSimpleGraph A).Preconnected)
    (removed : ∃ a ∈ A, a ∉ S₀)
    (run : M.Section15MaintrCoreRun A U S₀ steps T)
    (terminal : M.Section15MaintrCoreTerminal A U T) :
    T ∩ A = ∅ ∧ T ∩ U = ∅ := by
  obtain ⟨upperEmpty, _, four⟩ :=
    (M.section15MaintrCore_terminal_iff acyclic
      (run.degrees_final path acyclic allC noTwo initial)).mp terminal
  refine ⟨?_, upperEmpty⟩
  by_contra nonempty
  have survives : (A ∩ T).Nonempty := by
    simpa only [Finset.inter_comm] using Finset.nonempty_iff_ne_empty.mpr nonempty
  have intact := M.section15Trans_all_four_base_intact path acyclic allC top bottom
    connected survives (by simpa only [Finset.inter_comm] using four)
  obtain ⟨a, inBase, absent⟩ := removed
  exact absent (run.remaining_subset (intact inBase))

/-- Exact final original carrier of the maximal source procedure. -/
theorem Section15MaintrCoreRun.final_eq_of_preprocessed {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A U S₀ T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (initial : M.Section15MaintrCorePreprocessed A U S₀)
    (connected : (M.bondSimpleGraph A).Preconnected)
    (removed : ∃ a ∈ A, a ∉ S₀)
    (run : M.Section15MaintrCoreRun A U S₀ steps T)
    (terminal : M.Section15MaintrCoreTerminal A U T) : T = S₀ \ (A ∪ U) := by
  obtain ⟨baseEmpty, upperEmpty⟩ := run.central_empty_of_terminal
    path acyclic allC noTwo top bottom initial connected removed terminal
  apply Finset.Subset.antisymm _ run.outside_survives
  intro a member
  refine Finset.mem_sdiff.mpr ⟨run.remaining_subset member, ?_⟩
  intro central
  rcases Finset.mem_union.mp central with inBase | inUpper
  · exact Finset.notMem_empty _ (baseEmpty ▸ Finset.mem_inter.mpr ⟨member, inBase⟩)
  · exact Finset.notMem_empty _ (upperEmpty ▸ Finset.mem_inter.mpr ⟨member, inUpper⟩)

/-- The actual chosen maximal execution, not a freely supplied endpoint,
exhausts exactly the central regions under the initial structural inputs. -/
theorem section15MaintrCoreExecution_remaining {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A U S₀ : Finset M.Atom}
    (initial : M.Section15MaintrCorePreprocessed A U S₀)
    (connected : (M.bondSimpleGraph A).Preconnected)
    (removed : ∃ a ∈ A, a ∉ S₀) :
    (M.section15MaintrCoreExecution A U S₀).2 = S₀ \ (A ∪ U) :=
  (M.section15MaintrCoreExecution_spec A U S₀).1.final_eq_of_preprocessed
    path acyclic allC noTwo top bottom initial connected removed
    (M.section15MaintrCoreExecution_spec A U S₀).2

/-- Replay that same chosen run through the existing complete-molecule
executor, with its proved exact final original carrier. -/
def section15MaintrCore_complete_actual_replay {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A U S₀ : Finset M.Atom}
    (initial : M.Section15MaintrCorePreprocessed A U S₀)
    (connected : (M.bondSimpleGraph A).Preconnected)
    (removed : ∃ a ∈ A, a ∉ S₀)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S₀ S₀).ToyCutIncidenceMap data.incidence) :
    M.ToyCutMainResult (S₀ \ (A ∪ U)) :=
  section15MaintrCoreExecution_remaining path acyclic allC noTwo top bottom
    initial connected removed ▸
      M.section15MaintrCore_actual_replay allC
        (M.section15MaintrCoreExecution_spec A U S₀).1 data wf stateMap

/-- On the actual preprocessing remainder followed by a seed-containing
cut, nonempty original upper closure supplies the missing-base witness.
The structural preprocessed-state interface still has to be obtained from
the actual SELECT2 transport; it is not silently inferred here. -/
theorem section15MaintrUpCoreExecution_after_preprocess_seed_cut (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (connected : (M.bondSimpleGraph A).Preconnected)
    (upper : (M.section15XPlus orientation A).Nonempty)
    {selected : Finset M.Atom}
    (seed : M.section15MaintrPreprocessZ orientation A ⊆ selected)
    (initial : M.Section15MaintrCorePreprocessed A (M.section15XPlus orientation A)
      ((M.section15MaintrPreprocess orientation A).2 \ selected)) :
    (M.section15MaintrCoreExecution A (M.section15XPlus orientation A)
      ((M.section15MaintrPreprocess orientation A).2 \ selected)).2 =
      ((M.section15MaintrPreprocess orientation A).2 \ selected) \
        (A ∪ M.section15XPlus orientation A) := by
  exact section15MaintrCoreExecution_remaining path acyclic allC noTwo top bottom
    initial connected
    (M.section15MaintrPreprocess_seed_cut_hits_base path acyclic allC full top bottom
      orientation w upper seed)

end
end Boltzmann.Molecule.RawIncidence
