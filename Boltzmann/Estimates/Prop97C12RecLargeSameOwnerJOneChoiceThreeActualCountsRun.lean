module

public import Boltzmann.Estimates.Prop97C12RecLargeFrameWord
public import Boltzmann.Estimates.Prop97C12RecLargeSameOwnerJOnePositiveClusterRank
public import Boltzmann.Estimates.Prop1217ActualUniformChoiceThreeRun
public import Boltzmann.Estimates.Prop1217OriginalComponentRankBudget
public import Boltzmann.Estimates.Prop1217OriginalLayerSelectedFamily
public import Boltzmann.Estimates.Prop1217SelectedOriginalChoiceThreeAssembly
public import Boltzmann.Estimates.Prop97ActualLeafFreeRefinementInputs
public import Boltzmann.Estimates.Prop97ActualLeafFreeRefinementInputsSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Molecule.ActualODeletionNoTwo

/-!
# Choice3 on the same owner J1 fibers and physical cell

The supplied pair ledger fixes J1, its selected original components and fibers.
Their actual uniform Choice3 tallies are replayed on the original incidence,
then assembled by the existing SELECT algorithm. The localized original
positive-cluster rank supplies the loss, with selected-component count and
positive-cluster count kept separate. The output is the same legal one-case
program, with the literal physical restriction and optional remainder.

This module supplies counts and Runs, not fees, a gain comparison or Output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open scoped BigOperators

private theorem jOne_up_components {M : RawIncidence} (T : M.proposition1217Tally)
    (steps : List (UpState M × Finset M.Atom))
    (recorded : T.steps = M.proposition1218UpCutSteps steps) :
    q1217TallyComponents T = M.upRunPieces steps := by
  rw [q1217TallyComponents, recorded]
  clear recorded T
  induction steps with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨st, A⟩ := entry
      by_cases empty : A = ∅
      · subst A
        rw [p1218_upCutSteps_cons_empty, upRunPieces, ite_eq_left rfl]
        exact ih
      · rw [p1218_upCutSteps_cons_nonempty st empty rest, List.map_cons,
          upRunPieces, ite_eq_right empty, ih]

private theorem jOne_native_choice_three
    (N : LabeledMolecule) (regular : N.data.incidence.IsRegular)
    (full : N.data.IsFull) (noTwo : N.data.incidence.NoTwoOvSegments)
    (layer : AtomLayer N.data.layers.bounds)
    (component : N.data.incidence.BondComponent (N.data.layers.atomsAt layer))
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (support : Set (Definition94Variables d N.data.incidence)) (bound : ℕ) :
    let A := N.data.incidence.componentOfClass (N.data.layers.atomsAt layer) component
    let F := generalCutOutputData N.data N.wellFormed A true
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let nativeR := (q1217ActualOutputState N.data N.wellFormed A true d) '' support
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, nativeR, F.links, F.layers⟩
    F.incidence.SegmentConstant nativeR →
    (F.incidence.bondCount : ℤ) - ((Finset.univ : Finset F.incidence.Atom).card : ℤ) + 1 ≤
      (bound : ℤ) →
    ∀ family : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
      (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A) →
      (∀ pr ∈ family,
        N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2) →
      (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) →
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
        T.fourCount ≤ 1 ∧
        family.card ≤ ctx.goodCount (q1217TallyComponents T) + 2 * (1 + bound) := by
  intro A F nativeD nativeR ctx phase cap family inside evidence apart
  let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  obtain ⟨nativeFamily, cardinal, exactImage, nativeApart⟩ :=
    q1217_original_pair_family_actual_free N.data N.wellFormed A family inside apart
  obtain ⟨nonempty, convex, connected⟩ :=
    q1217_original_layer_component_geometry N.data N.wellFormed layer component
  let wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have regF := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  have fullF := ActualGeneralFreeFullness.generalCutOutput_free_isFull N.data N.wellFormed A full
  have noTwoF := p1218_actual_output_noTwoOvSegments N.data N.wellFormed noTwo A true
  have noTop : F.incidence.NoCTopFixedEnd := fun p _ _ =>
    (F.incidence.isFull_iff_no_fixedEnd).mp fullF (F.incidence.portEdge p)
  have wholeNonempty : (Finset.univ : Finset F.incidence.Atom).Nonempty := by
    obtain ⟨a, member⟩ := nonempty
    exact ⟨atoms.symm ⟨a, by simpa using member⟩, Finset.mem_univ _⟩
  have certificates : ∀ pr ∈ nativeFamily, ctx.ChoiceThreePortPair pr.1 pr.2 := by
    intro pr member
    have originalMember : (decode pr.1, decode pr.2) ∈ family := by
      rw [← exactImage]
      exact Finset.mem_image_of_mem _ member
    have originalPorts := q1217_actual_uniform_strong_pair_ports_choice_three N.data D support
      (evidence _ originalMember).1
    exact q1217_source_uniform_choice_three_actual_free N.data N.wellFormed regular full
      A convex D support pr.1 pr.2 originalPorts
  obtain ⟨steps, _fin, run, terminal, _legal, _output, _elementary, count, fourBound,
      _contextFourBound, rank⟩ := F.incidence.prop125_choice3_ports wfF.linePathWellFormed
        wfF.parentAcyclic regF wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts noTwoF
        fullF noTop connected wholeNonempty nativeD.eps nativeR phase
        F.links F.layers nativeFamily certificates nativeApart
  have invariant := F.incidence.toyUp_initial_invariant
  have mono := F.incidence.monoProperty_initialUpState noTop
  obtain ⟨T, start, recorded, four, _good⟩ := proposition1218_upRun_exists_tally
    wfF.linePathWellFormed wfF.parentAcyclic regF wfF.atomsHaveTwoTopPorts
    wfF.atomsHaveTwoBottomPorts noTwoF run invariant mono terminal
  have components := jOne_up_components T steps recorded
  have exclusions := proposition1218_upRun_tally_noExceptional wfF.linePathWellFormed
    wfF.parentAcyclic regF wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts
    noTwoF run invariant mono recorded
  have shapes : ∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
      F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
      F.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases T.elementary sa member with two | three | fourShape | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl fourShape))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      by_contra notA
      exact (exclusions sa member).1 ⟨pair, notA⟩
    · exact ((exclusions sa member).2 bad).elim
  obtain ⟨noB, no44⟩ := q1217_actual_tally_allowed_shape_counts T shapes
  have familyCount : family.card ≤ ctx.goodCount (q1217TallyComponents T) +
      2 * (F.incidence.toyUpCount F.incidence.PieceIsTwo steps +
        F.incidence.toyUpCount F.incidence.PieceIsThirtyThree steps + T.fourCount) := by
    rw [← cardinal, components, four]
    exact count
  have rankInt : (T.fourCount : ℤ) -
      ((F.incidence.toyUpCount F.incidence.PieceIsTwo steps : ℤ) +
        (F.incidence.toyUpCount F.incidence.PieceIsThirtyThree steps : ℤ)) =
      ((Finset.univ : Finset F.incidence.Atom).card : ℤ) - (F.incidence.bondCount : ℤ) := by
    rw [four]
    exact rank
  have countInt : (family.card : ℤ) ≤ (ctx.goodCount (q1217TallyComponents T) : ℤ) +
      2 * ((F.incidence.toyUpCount F.incidence.PieceIsTwo steps : ℤ) +
        (F.incidence.toyUpCount F.incidence.PieceIsThirtyThree steps : ℤ) + (T.fourCount : ℤ)) := by
    exact_mod_cast familyCount
  have fourInt : (T.fourCount : ℤ) ≤ 1 := by exact_mod_cast four.trans_le fourBound
  have numeric : family.card ≤ ctx.goodCount (q1217TallyComponents T) + 2 * (1 + bound) := by
    omega
  exact ⟨T, start, noB, no44, four.trans_le fourBound, numeric⟩

private theorem jOne_replay_normal
    (N : LabeledMolecule) (regular : N.data.incidence.IsRegular)
    (A : Finset N.data.incidence.Atom) :
    let F := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ (T : F.incidence.proposition1217Tally),
      T.start = Finset.univ → T.thirtyThreeBCount = 0 → T.fortyFourCount = 0 →
      ∃ R : N.data.incidence.proposition1217Run,
        R.start = Finset.univ ∧ R.remaining = Finset.univ \ A ∧
        R.steps = T.steps.map
          (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ∧
        R.fourCount = T.fourCount ∧
        (∀ sa ∈ R.steps, sa.2 ⊆ A) ∧
        (∀ sa ∈ R.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
          N.data.incidence.PieceIsThree sa.1 sa.2 ∨
          N.data.incidence.PieceIsFour sa.1 sa.2 ∨
          N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ sa ∈ R.steps,
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsTwo ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThree ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsFour ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThirtyThreeA) := by
  classical
  intro F atoms decode T start noB no44
  let wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have regF := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  have nativeShapes : ∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
      F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
      F.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases T.elementary sa member with two | three | four | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      by_contra notA
      exact (List.countP_eq_zero.mp noB sa member) (decide_eq_true ⟨pair, notA⟩)
    · exact ((List.countP_eq_zero.mp no44 sa member) (decide_eq_true bad)).elim
  have coarseShapes : ∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
      F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
      F.incidence.PieceIsThirtyThree sa.1 sa.2 := by
    intro sa member
    rcases nativeShapes sa member with two | three | four | pairA
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · exact Or.inr (Or.inr (Or.inr pairA.1))
  obtain ⟨R, rStart, rEnd, recorded, rFour, _coarseOriginalShapes, cuts⟩ :=
    p1218_actual_free_tally_original_run N.data N.wellFormed regular A T start coarseShapes
  let original := N.data.incidence
  let sourceState := fun V : Finset F.incidence.Atom => Finset.univ \ (A \ V.image decode)
  have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
  have nativeState (V : Finset F.incidence.Atom) :
      (Finset.univ.filter (fun a : F.incidence.Atom => decode a ∉ A \ V.image decode)) = V := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected,
      true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have degree (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (a : F.incidence.Atom) (member : a ∈ sa.2) :
      original.pieceDegree (sourceState sa.1) (sa.2.image decode) (decode a) =
        F.incidence.pieceDegree sa.1 sa.2 a := by
    rw [original.pieceDegree_eq_degreeIn N.wellFormed.linePathWellFormed regular
        (Finset.mem_image.mpr ⟨a, member, rfl⟩),
      F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF member]
    have read := p1218_actual_free_output_degree_sdiff N.data N.wellFormed A
      (A \ sa.1.image decode) Finset.sdiff_subset a
    rw [nativeState sa.1] at read
    exact read.symm
  have originalShapes : ∀ sa ∈ R.steps, original.PieceIsTwo sa.1 sa.2 ∨
      original.PieceIsThree sa.1 sa.2 ∨ original.PieceIsFour sa.1 sa.2 ∨
      original.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rw [recorded] at member
    obtain ⟨old, nativeMember, rfl⟩ := List.mem_map.mp member
    rcases nativeShapes old nativeMember with two | three | four | pairA
    · obtain ⟨a, singleton, atTwo⟩ := two
      have member : a ∈ old.2 := by rw [singleton]; simp
      have survives : decode a ∉ A \ old.1.image decode := by
        intro removed
        exact (Finset.mem_sdiff.mp removed).2
          (Finset.mem_image.mpr ⟨a, T.piece_subset old nativeMember member, rfl⟩)
      have nativeAt : F.incidence.PieceIsTwoAt old.1 {a} a := by
        simpa only [singleton] using atTwo
      have read := p1218_actual_free_twoAt N.data N.wellFormed regular A
        (A \ old.1.image decode) Finset.sdiff_subset a survives
      rw [nativeState old.1] at read
      apply Or.inl
      refine ⟨decode a, ?_, ?_⟩
      · change old.2.image decode = {decode a}
        rw [singleton, Finset.image_singleton]
      · simpa only [singleton, Finset.image_singleton] using read nativeAt
    · obtain ⟨a, singleton, value⟩ := three
      have member : a ∈ old.2 := by rw [singleton]; simp
      apply Or.inr ∘ Or.inl
      refine ⟨decode a, ?_, (degree old a member).trans value⟩
      change old.2.image decode = {decode a}
      rw [singleton, Finset.image_singleton]
    · obtain ⟨a, singleton, value⟩ := four
      have member : a ∈ old.2 := by rw [singleton]; simp
      apply Or.inr ∘ Or.inr ∘ Or.inl
      refine ⟨decode a, ?_, (degree old a member).trans value⟩
      change old.2.image decode = {decode a}
      rw [singleton, Finset.image_singleton]
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      have read := p1218_actual_free_thirtyThreeA N.data N.wellFormed regular A
        (A \ old.1.image decode) Finset.sdiff_subset old.2
      rw [nativeState old.1] at read
      exact read (T.piece_subset old nativeMember) pairA
  have componentShapes : ∀ sa ∈ R.steps,
      ((CutComponent.remainderOf original sa.1).piece sa.2).IsTwo ∨
      ((CutComponent.remainderOf original sa.1).piece sa.2).IsThree ∨
      ((CutComponent.remainderOf original sa.1).piece sa.2).IsFour ∨
      ((CutComponent.remainderOf original sa.1).piece sa.2).IsThirtyThreeA := by
    intro sa member
    rcases originalShapes sa member with two | three | four | pairA
    · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff original
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr two)
    · exact Or.inr (Or.inl ((CutComponent.piece_remainderOf_isThree_iff original
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr three))
    · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff original
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr four)))
    · exact Or.inr (Or.inr (Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff original
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr pairA)))
  exact ⟨R, rStart, rEnd, recorded, rFour, cuts, originalShapes, componentShapes⟩

-- The following registered head-only record is retained verbatim; its proof follows.
/-
PROPOSED HEAD ONLY; UNCOMPILED; no declaration body or implementation.
Namespace: Boltzmann.HardSphere.Proposition97Qualified.
Open: Classical, Boltzmann.Molecule, Boltzmann.Molecule.RawIncidence,
      MoleculeData.GeneralCutComponents; open scoped BigOperators.
Consume the SAME supplied ledger selected/fiber, never call its selector again.
The NATIVE localized-rank node is a registered dependency, not a claimed PASS.
-/
/-- The same counts and run from the source facts they read, with no family membership. -/
theorem c12_recLarge_same_owner_jOne_choiceThree_actual_counts_run_of_facts
    {parameters : MoleculeData.Definition320Parameters}
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (forests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed layer)
    (input : QualifiedSourceInput source family d epsilon)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (caps : ∀ cluster : source.molecule.data.ExactLayerCluster one,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed one cluster ≤
        (parameters.recollisionCap : ℤ))
    (Y : Finset N.data.incidence.Atom)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (epsilonRead : originalD.eps = epsilon) :
    let F := generalCutOutputData N.data N.wellFormed Y true
    let frame := c12RecLargeFrameWord source d N trace
    let old : Leaf frame := ⟨OperationTree.Branch.leaf, OperationTree.Branch.leaf⟩
    let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input frame old)
    let nativeSupport : Set (Definition94Variables d F.incidence) :=
      (q1217ActualOutputState N.data N.wellFormed Y true d ∘ trace.stateTransport) ''
        originalBase
    let currentD := q1218_actual_prefix_splittingData trace originalD
    ∀ (actualT : F.incidence.proposition1217Tally)
      (tree : OperationTree F.incidence (Definition94Variables d F.incidence))
      (refined : tree.Branch),
    let output := refined.run ⟨q1217TallyComponents actualT, nativeSupport⟩
    let originalCell := (q1217ActualOutputState N.data N.wellFormed Y true d) ⁻¹'
      output.restriction
    let physicalCell := (trace.stateTransport '' originalBase) ∩ originalCell
    let originalCtx : GoodnessContext d N.data.incidence :=
      ⟨epsilon, physicalCell, N.data.links, N.data.layers⟩
    ∀ J : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
      (∀ pr ∈ J, pr.1 ∈ Y ∧ pr.2 ∈ Y ∧
        N.data.layers.atomLayer pr.1 = N.data.layers.atomLayer pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
        N.data.incidence.ActualUniformStrongPairPorts currentD originalCell pr.1 pr.2) →
      (∀ pr ∈ J, ∀ pr' ∈ J, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) →
    let J1 := J.filter (fun pr => (N.data.layers.atomLayer pr.1).val = one.val)
    let targetOne := AtomLayer.cast trace.bounds_eq one
    let Component := N.data.incidence.BondComponent (N.data.layers.atomsAt targetOne)
    let carrier := fun c : Component =>
      N.data.incidence.componentOfClass (N.data.layers.atomsAt targetOne) c
    ∀ (selected : Finset Component)
      (fiber : Component → Finset (N.data.incidence.Atom × N.data.incidence.Atom)),
      J1.card = ∑ c ∈ selected, (fiber c).card →
      (∀ c ∈ selected, (fiber c).Nonempty ∧ fiber c ⊆ J1 ∧
        ∀ pr ∈ fiber c, pr.1 ∈ carrier c ∧ pr.2 ∈ carrier c) →
    ∃ owner : Component → N.data.ExactLayerComponent targetOne,
      Set.InjOn owner selected ∧
      (∀ c ∈ selected, ∀ a ∈ carrier c,
        ∀ line : N.data.ExactLayerLine targetOne,
          N.data.incidence.AtomOnLine a line.val →
          N.data.exactLayerComponentOfLine targetOne line = owner c) ∧
      let positive := fun c : Component =>
        (C12ChoiceTwo.positiveClusters source.molecule one).filter
          (fun cluster => C12ChoiceTwo.clusterOwner source.molecule N trace one cluster = owner c)
      let native := fun c : Component => generalCutOutputData N.data N.wellFormed (carrier c) true
      let decode := fun (c : Component) (a : (native c).incidence.Atom) =>
        (generalCutOutputAtomEquiv N.data N.wellFormed (carrier c) true a).val
      let partSupport := fun c : Component =>
        (q1217ActualOutputState N.data N.wellFormed (carrier c) true d) '' physicalCell
      let partCtx := fun c : Component =>
        (⟨epsilon, partSupport c, (native c).links, (native c).layers⟩ :
          GoodnessContext d (native c).incidence)
      ∃ (T : (c : {c : Component // c ∈ selected}) →
          (native c.val).incidence.proposition1217Tally)
        (part : {c : Component // c ∈ selected} → N.data.incidence.proposition1217Run)
        (run : N.data.incidence.proposition1217Run),
        (∀ c : {c : Component // c ∈ selected},
          (T c).start = Finset.univ ∧ (T c).thirtyThreeBCount = 0 ∧
          (T c).fortyFourCount = 0 ∧ (T c).fourCount ≤ 1 ∧
          (part c).start = Finset.univ ∧
          (part c).remaining = Finset.univ \ carrier c.val ∧
          (part c).steps = (T c).steps.map
            (fun sa => (Finset.univ \ (carrier c.val \ sa.1.image (decode c.val)),
              sa.2.image (decode c.val))) ∧
          (part c).fourCount = (T c).fourCount ∧
          (partCtx c.val).goodCount (q1217TallyComponents (T c)) ≤
            originalCtx.goodCount ((part c).steps.map
              (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) ∧
          (fiber c.val).card ≤ (partCtx c.val).goodCount (q1217TallyComponents (T c)) +
            2 * (1 + parameters.recollisionCap * (positive c.val).card)) ∧
        run.start = Finset.univ ∧
        run.remaining = Finset.univ \ selected.biUnion carrier ∧
        run.fourCount = ∑ c : {c : Component // c ∈ selected}, (part c).fourCount ∧
        run.fourCount ≤ selected.card ∧
        (∀ sa ∈ run.steps, sa.2 ⊆ selected.biUnion carrier) ∧
        (∀ sa ∈ run.steps,
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsTwo ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThree ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsFour ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThirtyThreeA) ∧
        (let program := OperationTree.ofCuts N.data.incidence
           (Definition94Variables d N.data.incidence) (run.steps.map Prod.snd) 0
         let branch := OperationTree.branchOfCuts N.data.incidence
           (Definition94Variables d N.data.incidence) (run.steps.map Prod.snd) 0
         let state : OperationTree.State N.data.incidence
             (Definition94Variables d N.data.incidence) :=
           ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ),
             physicalCell⟩
         program.IsCuttingSequence ∧ program.subCases = 1 ∧ branch.Legal state ∧
           branch.run state = ⟨run.steps.map
             (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2) ++
               CutMolecule.optional (CutComponent.remainderOf N.data.incidence run.remaining),
             physicalCell⟩) ∧
        (∑ c : {c : Component // c ∈ selected},
          originalCtx.goodCount ((part c).steps.map
            (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2))) ≤
          originalCtx.goodCount (run.steps.map
            (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) ∧
        J1.card ≤ originalCtx.goodCount (run.steps.map
          (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) +
          2 * (selected.card + parameters.recollisionCap *
            ∑ c ∈ selected, (positive c).card)
 := by
  classical
  intro F frame old originalBase nativeSupport currentD actualT tree refined output
    originalCell physicalCell originalCtx J evidence apart J1 targetOne Component carrier
    selected fiber cardinal fiberFacts
  obtain ⟨owner, ownerInjective, ownerLines, _rankSum, ownerCap⟩ :=
    c12_recLarge_same_owner_jOne_selected_positive_cluster_rank_of_facts source N trace one caps (forests one) selected
  refine ⟨owner, ownerInjective, ownerLines, ?_⟩
  intro positive native decode partSupport partCtx
  let Selected := {c : Component // c ∈ selected}
  let piece := fun sa : Finset N.data.incidence.Atom × Finset N.data.incidence.Atom =>
    (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2
  have full : N.data.IsFull := trace.target_isFull input.full
  have regular : N.data.incidence.IsRegular := N.data.incidence.isRegular_of_isFull full
  have noTwo : N.data.incidence.NoTwoOvSegments :=
    trace.noTwoOvSegments sourceNoTwo
  have currentEpsilon : currentD.eps = epsilon := epsilonRead
  have phase (c : Component) : (native c).incidence.SegmentConstant (partSupport c) := by
    have whole : (native c).incidence.SegmentConstant
        ((q1217ActualOutputState N.data N.wellFormed (carrier c) true d ∘
          trace.stateTransport) '' originalBase) :=
      (actual_leaf_free_refinement_inputs_of_source_forests forests input frame old (carrier c)).2.2.2.1
    apply whole.mono
    rintro z ⟨parent, parentMember, rfl⟩
    obtain ⟨original, originalMember, rfl⟩ := parentMember.1
    exact ⟨original, originalMember, rfl⟩
  have componentWitness (c : Selected) :
      ∃ (T : (native c.val).incidence.proposition1217Tally)
        (R : N.data.incidence.proposition1217Run),
        T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
        T.fourCount ≤ 1 ∧
        (fiber c.val).card ≤ (partCtx c.val).goodCount (q1217TallyComponents T) +
          2 * (1 + parameters.recollisionCap * (positive c.val).card) ∧
        R.start = Finset.univ ∧ R.remaining = Finset.univ \ carrier c.val ∧
        R.steps = T.steps.map
          (fun sa => (Finset.univ \ (carrier c.val \ sa.1.image (decode c.val)),
            sa.2.image (decode c.val))) ∧
        R.fourCount = T.fourCount ∧
        (∀ sa ∈ R.steps, sa.2 ⊆ carrier c.val) ∧
        (∀ sa ∈ R.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
          N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
          N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ sa ∈ R.steps, (piece sa).IsTwo ∨ (piece sa).IsThree ∨
          (piece sa).IsFour ∨ (piece sa).IsThirtyThreeA) ∧
        (partCtx c.val).goodCount (q1217TallyComponents T) ≤
          originalCtx.goodCount (R.steps.map piece) := by
    have cap : ((native c.val).incidence.bondCount : ℤ) -
        ((Finset.univ : Finset (native c.val).incidence.Atom).card : ℤ) + 1 ≤
        ((parameters.recollisionCap * (positive c.val).card : ℕ) : ℤ) := by
      have bound := (q1217_original_component_native_rank_le N.data N.wellFormed
        targetOne c.val).trans (ownerCap c.val c.property)
      simpa only [Nat.cast_mul] using bound
    have inJ (pr : N.data.incidence.Atom × N.data.incidence.Atom)
        (present : pr ∈ fiber c.val) : pr ∈ J :=
      (Finset.mem_filter.mp ((fiberFacts c.val c.property).2.1 present)).1
    have pairEvidence : ∀ pr ∈ fiber c.val,
        N.data.incidence.ActualUniformStrongPairPorts currentD physicalCell pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 := by
      intro pr present
      have facts := evidence pr (inJ pr present)
      exact ⟨facts.2.2.2.2.restrict (fun _ h => h.2), facts.2.2.2.1⟩
    obtain ⟨T, start, noB, no44, four, count⟩ :=
      jOne_native_choice_three N regular full noTwo targetOne c.val currentD physicalCell
        (parameters.recollisionCap * (positive c.val).card) (phase c.val) cap (fiber c.val)
        (fiberFacts c.val c.property).2.2 pairEvidence
        (fun pr present pr' present' different =>
          apart pr (inJ pr present) pr' (inJ pr' present') different)
    have nativeCount : (fiber c.val).card ≤
        (partCtx c.val).goodCount (q1217TallyComponents T) +
          2 * (1 + parameters.recollisionCap * (positive c.val).card) := by
      simpa only [p1218_actual_output_splittingData, currentEpsilon] using count
    obtain ⟨R, rStart, rEnd, recorded, rFour, cuts, raw, normal⟩ :=
      jOne_replay_normal N regular (carrier c.val) T start noB no44
    obtain ⟨_nonempty, convex, _connected⟩ :=
      q1217_original_layer_component_geometry N.data N.wellFormed targetOne c.val
    have reflected := (q1217_actual_free_uniform_choice_three_context_reflection
      N.data N.wellFormed regular (carrier c.val) convex currentD physicalCell T noB no44).2
    have credit : (partCtx c.val).goodCount (q1217TallyComponents T) ≤
        originalCtx.goodCount (R.steps.map piece) := by
      simpa only [p1218_actual_output_splittingData, currentEpsilon, recorded,
        List.map_map, Function.comp_def] using reflected
    exact ⟨T, R, start, noB, no44, four, nativeCount, rStart, rEnd, recorded,
      rFour, cuts, raw, normal, credit⟩
  choose T part starts noBs no44s fours counts partStarts partEnds recorded
    partFours cuts raw normal reflected using componentWitness
  have carrierInjective : Function.Injective carrier := by
    intro c c' same
    have here : (Quotient.out c).val ∈ carrier c :=
      (N.data.incidence.mem_componentOfClass (N.data.layers.atomsAt targetOne) c _).mpr
        ⟨(Quotient.out c).property, Quotient.out_eq c⟩
    have there : (Quotient.out c).val ∈ carrier c' := same ▸ here
    obtain ⟨_inside, first⟩ :=
      (N.data.incidence.mem_componentOfClass (N.data.layers.atomsAt targetOne) c _).mp here
    obtain ⟨_inside', last⟩ :=
      (N.data.incidence.mem_componentOfClass (N.data.layers.atomsAt targetOne) c' _).mp there
    exact first.symm.trans last
  let G := selected.image carrier
  have selectedCarrierInjective : Function.Injective (fun c : Selected => carrier c.val) :=
    fun _ _ same => Subtype.ext (carrierInjective same)
  have imageSelected : Finset.univ.image (fun c : Selected => carrier c.val) = G := by
    ext A
    simp only [Finset.mem_image, Finset.mem_univ, true_and, G]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c.val, c.property, rfl⟩
    · rintro ⟨c, present, rfl⟩
      exact ⟨⟨c, present⟩, rfl⟩
  have ownerOf (A : Finset N.data.incidence.Atom) (present : A ∈ G) :
      ∃ c : Selected, carrier c.val = A := by
    obtain ⟨c, selectedC, same⟩ := Finset.mem_image.mp present
    exact ⟨⟨c, selectedC⟩, same⟩
  let Q : Finset N.data.incidence.Atom → N.data.incidence.proposition1217Run := fun A =>
    if present : A ∈ G then part (Classical.choose (ownerOf A present))
    else N.data.incidence.p1218_emptyRun Finset.univ
  have partRead (c : Selected) : Q (carrier c.val) = part c := by
    have present : carrier c.val ∈ G := Finset.mem_image.mpr ⟨c.val, c.property, rfl⟩
    have same : Classical.choose (ownerOf (carrier c.val) present) = c :=
      selectedCarrierInjective (Classical.choose_spec (ownerOf (carrier c.val) present))
    simp only [Q, dite_eq_left present, same]
  let f := fun A : Finset N.data.incidence.Atom => (Q A).fourCount
  let g := fun A : Finset N.data.incidence.Atom => originalCtx.goodCount ((Q A).steps.map piece)
  have selectFamily := q1217_original_layer_selected_selectFamily N.data N.wellFormed targetOne selected
  have selectTerminal := q1217_original_layer_selected_selectTerminal N.data N.wellFormed targetOne selected
  obtain ⟨run, runStart, runEnd, runFour, runCuts, _runRaw, runNormal, credit⟩ :=
    q1217_selected_original_choice_three_assembly N.wellFormed.linePathWellFormed
      selectFamily selectTerminal originalCtx Q f g (by
        intro A present
        obtain ⟨c, selectedC, rfl⟩ := Finset.mem_image.mp present
        let i : Selected := ⟨c, selectedC⟩
        refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
        · change (Q (carrier i.val)).start = Finset.univ
          rw [partRead i]
          exact partStarts i
        · change (Q (carrier i.val)).remaining = Finset.univ \ carrier i.val
          rw [partRead i]
          exact partEnds i
        · change ∀ sa ∈ (Q (carrier i.val)).steps, sa.2 ⊆ carrier i.val
          rw [partRead i]
          exact cuts i
        · change ∀ sa ∈ (Q (carrier i.val)).steps,
            N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
              N.data.incidence.PieceIsThree sa.1 sa.2 ∨
              N.data.incidence.PieceIsFour sa.1 sa.2 ∨
              N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2
          rw [partRead i]
          exact raw i
        · change ∀ sa ∈ (Q (carrier i.val)).steps,
            (piece sa).IsTwo ∨ (piece sa).IsThree ∨
              (piece sa).IsFour ∨ (piece sa).IsThirtyThreeA
          rw [partRead i]
          exact normal i)
  have sumRead (h : Finset N.data.incidence.Atom → ℕ) :
      G.sum h = ∑ c : Selected, h (carrier c.val) := by
    rw [← imageSelected]
    exact Finset.sum_image selectedCarrierInjective.injOn
  have fourSum : run.fourCount = ∑ c : Selected, (part c).fourCount := by
    calc
      run.fourCount = G.sum f := runFour
      _ = ∑ c : Selected, f (carrier c.val) := sumRead f
      _ = ∑ c : Selected, (part c).fourCount :=
        Finset.sum_congr rfl (fun c _ => by simp only [f, partRead c])
  have fourBound : run.fourCount ≤ selected.card := by
    rw [fourSum]
    calc
      (∑ c : Selected, (part c).fourCount) ≤ ∑ _c : Selected, 1 :=
        Finset.sum_le_sum (fun c _ => (partFours c).trans_le (fours c))
      _ = selected.card := by simp [Selected]
  have sameRegion : G.biUnion id = selected.biUnion carrier := by
    ext a
    simp only [G, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨A, ⟨c, present, rfl⟩, inside⟩
      exact ⟨c, present, inside⟩
    · rintro ⟨c, present, inside⟩
      exact ⟨carrier c, ⟨c, present, rfl⟩, inside⟩
  have finalCredit : (∑ c : Selected, originalCtx.goodCount ((part c).steps.map piece)) ≤
      originalCtx.goodCount (run.steps.map piece) := by
    have same : G.sum g = ∑ c : Selected, originalCtx.goodCount ((part c).steps.map piece) := by
      rw [sumRead g]
      exact Finset.sum_congr rfl (fun c _ => by simp only [g, partRead c])
    rwa [same] at credit
  have fiberSum : J1.card = ∑ c : Selected, (fiber c.val).card := by
    rw [cardinal]
    exact (Finset.sum_coe_sort selected (fun c => (fiber c).card)).symm
  have lossSum : (∑ c : Selected, 2 * (1 + parameters.recollisionCap * (positive c.val).card)) =
      2 * (selected.card + parameters.recollisionCap * ∑ c ∈ selected, (positive c).card) := by
    calc
      (∑ c : Selected, 2 * (1 + parameters.recollisionCap * (positive c.val).card)) =
          ∑ c ∈ selected, 2 * (1 + parameters.recollisionCap * (positive c).card) :=
        Finset.sum_coe_sort selected
          (fun c => (2 : ℕ) * (1 + parameters.recollisionCap * (positive c).card))
      _ = 2 * (selected.card + parameters.recollisionCap *
          ∑ c ∈ selected, (positive c).card) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.card_eq_sum_ones, ← Finset.mul_sum]
  have count : J1.card ≤ originalCtx.goodCount (run.steps.map piece) +
      2 * (selected.card + parameters.recollisionCap * ∑ c ∈ selected, (positive c).card) := by
    calc
      J1.card = ∑ c : Selected, (fiber c.val).card := fiberSum
      _ ≤ ∑ c : Selected, (originalCtx.goodCount ((part c).steps.map piece) +
          2 * (1 + parameters.recollisionCap * (positive c.val).card)) :=
        Finset.sum_le_sum (fun c _ => (counts c).trans (Nat.add_le_add_right (reflected c) _))
      _ = (∑ c : Selected, originalCtx.goodCount ((part c).steps.map piece)) +
          2 * (selected.card + parameters.recollisionCap * ∑ c ∈ selected, (positive c).card) := by
        rw [Finset.sum_add_distrib, lossSum]
      _ ≤ originalCtx.goodCount (run.steps.map piece) +
          2 * (selected.card + parameters.recollisionCap * ∑ c ∈ selected, (positive c).card) :=
        Nat.add_le_add_right finalCredit _
  have operation := q1217_actual_run_operation (Definition94Variables d N.data.incidence) run physicalCell
  refine ⟨T, part, run, ?_, runStart, ?_, fourSum, fourBound, ?_, runNormal,
    ?_, finalCredit, count⟩
  · intro c
    exact ⟨starts c, noBs c, no44s c, fours c, partStarts c, partEnds c,
      recorded c, partFours c, reflected c, counts c⟩
  · change run.remaining = Finset.univ \ G.biUnion id at runEnd
    rw [sameRegion] at runEnd
    exact runEnd
  · change ∀ sa ∈ run.steps, sa.2 ⊆ G.biUnion id at runCuts
    rw [sameRegion] at runCuts
    exact runCuts
  · simpa only [runStart] using operation


theorem c12_recLarge_same_owner_jOne_choiceThree_actual_counts_run
    {parameters : MoleculeData.Definition320Parameters}
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (member : QualifiedMember parameters family source)
    (input : QualifiedSourceInput source family d epsilon)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (Y : Finset N.data.incidence.Atom)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (epsilonRead : originalD.eps = epsilon) :
    let F := generalCutOutputData N.data N.wellFormed Y true
    let frame := c12RecLargeFrameWord source d N trace
    let old : Leaf frame := ⟨OperationTree.Branch.leaf, OperationTree.Branch.leaf⟩
    let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input frame old)
    let nativeSupport : Set (Definition94Variables d F.incidence) :=
      (q1217ActualOutputState N.data N.wellFormed Y true d ∘ trace.stateTransport) ''
        originalBase
    let currentD := q1218_actual_prefix_splittingData trace originalD
    ∀ (actualT : F.incidence.proposition1217Tally)
      (tree : OperationTree F.incidence (Definition94Variables d F.incidence))
      (refined : tree.Branch),
    let output := refined.run ⟨q1217TallyComponents actualT, nativeSupport⟩
    let originalCell := (q1217ActualOutputState N.data N.wellFormed Y true d) ⁻¹'
      output.restriction
    let physicalCell := (trace.stateTransport '' originalBase) ∩ originalCell
    let originalCtx : GoodnessContext d N.data.incidence :=
      ⟨epsilon, physicalCell, N.data.links, N.data.layers⟩
    ∀ J : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
      (∀ pr ∈ J, pr.1 ∈ Y ∧ pr.2 ∈ Y ∧
        N.data.layers.atomLayer pr.1 = N.data.layers.atomLayer pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
        N.data.incidence.ActualUniformStrongPairPorts currentD originalCell pr.1 pr.2) →
      (∀ pr ∈ J, ∀ pr' ∈ J, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) →
    let J1 := J.filter (fun pr => (N.data.layers.atomLayer pr.1).val = one.val)
    let targetOne := AtomLayer.cast trace.bounds_eq one
    let Component := N.data.incidence.BondComponent (N.data.layers.atomsAt targetOne)
    let carrier := fun c : Component =>
      N.data.incidence.componentOfClass (N.data.layers.atomsAt targetOne) c
    ∀ (selected : Finset Component)
      (fiber : Component → Finset (N.data.incidence.Atom × N.data.incidence.Atom)),
      J1.card = ∑ c ∈ selected, (fiber c).card →
      (∀ c ∈ selected, (fiber c).Nonempty ∧ fiber c ⊆ J1 ∧
        ∀ pr ∈ fiber c, pr.1 ∈ carrier c ∧ pr.2 ∈ carrier c) →
    ∃ owner : Component → N.data.ExactLayerComponent targetOne,
      Set.InjOn owner selected ∧
      (∀ c ∈ selected, ∀ a ∈ carrier c,
        ∀ line : N.data.ExactLayerLine targetOne,
          N.data.incidence.AtomOnLine a line.val →
          N.data.exactLayerComponentOfLine targetOne line = owner c) ∧
      let positive := fun c : Component =>
        (C12ChoiceTwo.positiveClusters source.molecule one).filter
          (fun cluster => C12ChoiceTwo.clusterOwner source.molecule N trace one cluster = owner c)
      let native := fun c : Component => generalCutOutputData N.data N.wellFormed (carrier c) true
      let decode := fun (c : Component) (a : (native c).incidence.Atom) =>
        (generalCutOutputAtomEquiv N.data N.wellFormed (carrier c) true a).val
      let partSupport := fun c : Component =>
        (q1217ActualOutputState N.data N.wellFormed (carrier c) true d) '' physicalCell
      let partCtx := fun c : Component =>
        (⟨epsilon, partSupport c, (native c).links, (native c).layers⟩ :
          GoodnessContext d (native c).incidence)
      ∃ (T : (c : {c : Component // c ∈ selected}) →
          (native c.val).incidence.proposition1217Tally)
        (part : {c : Component // c ∈ selected} → N.data.incidence.proposition1217Run)
        (run : N.data.incidence.proposition1217Run),
        (∀ c : {c : Component // c ∈ selected},
          (T c).start = Finset.univ ∧ (T c).thirtyThreeBCount = 0 ∧
          (T c).fortyFourCount = 0 ∧ (T c).fourCount ≤ 1 ∧
          (part c).start = Finset.univ ∧
          (part c).remaining = Finset.univ \ carrier c.val ∧
          (part c).steps = (T c).steps.map
            (fun sa => (Finset.univ \ (carrier c.val \ sa.1.image (decode c.val)),
              sa.2.image (decode c.val))) ∧
          (part c).fourCount = (T c).fourCount ∧
          (partCtx c.val).goodCount (q1217TallyComponents (T c)) ≤
            originalCtx.goodCount ((part c).steps.map
              (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) ∧
          (fiber c.val).card ≤ (partCtx c.val).goodCount (q1217TallyComponents (T c)) +
            2 * (1 + parameters.recollisionCap * (positive c.val).card)) ∧
        run.start = Finset.univ ∧
        run.remaining = Finset.univ \ selected.biUnion carrier ∧
        run.fourCount = ∑ c : {c : Component // c ∈ selected}, (part c).fourCount ∧
        run.fourCount ≤ selected.card ∧
        (∀ sa ∈ run.steps, sa.2 ⊆ selected.biUnion carrier) ∧
        (∀ sa ∈ run.steps,
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsTwo ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThree ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsFour ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThirtyThreeA) ∧
        (let program := OperationTree.ofCuts N.data.incidence
           (Definition94Variables d N.data.incidence) (run.steps.map Prod.snd) 0
         let branch := OperationTree.branchOfCuts N.data.incidence
           (Definition94Variables d N.data.incidence) (run.steps.map Prod.snd) 0
         let state : OperationTree.State N.data.incidence
             (Definition94Variables d N.data.incidence) :=
           ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ),
             physicalCell⟩
         program.IsCuttingSequence ∧ program.subCases = 1 ∧ branch.Legal state ∧
           branch.run state = ⟨run.steps.map
             (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2) ++
               CutMolecule.optional (CutComponent.remainderOf N.data.incidence run.remaining),
             physicalCell⟩) ∧
        (∑ c : {c : Component // c ∈ selected},
          originalCtx.goodCount ((part c).steps.map
            (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2))) ≤
          originalCtx.goodCount (run.steps.map
            (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) ∧
        J1.card ≤ originalCtx.goodCount (run.steps.map
          (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) +
          2 * (selected.card + parameters.recollisionCap *
            ∑ c ∈ selected, (positive c).card)
 := by
  have originalForests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed layer := by
    have bounded := member.1
    cases family with
    | regular => exact bounded.2.2.2.2.2.1.1
    | error => exact bounded.1.2.2.2.2.2.2.1.1
  exact c12_recLarge_same_owner_jOne_choiceThree_actual_counts_run_of_facts
    member.2.noTwoOvSegments originalForests input N trace one
    (fun cluster => ((Boltzmann.HardSphere.Proposition97Blueprint.q97_bounded_member_layer_carrier
      parameters family source member.1 one).2.2 cluster).2) Y originalD epsilonRead

end Boltzmann.HardSphere.Proposition97Qualified

end
