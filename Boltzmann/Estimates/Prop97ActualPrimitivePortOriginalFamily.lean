module

public import Boltzmann.Estimates.Prop97PrimitivePortWordPreSplit
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRun
public import Boltzmann.Estimates.Prop1217ActualTallyOperation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses

/-!
The literal original E witness produces a cardinality-preserving owner
family and an original-layer ledger. Its whole-cell ports are retained
before any state is read. The source-forest Choice1 executor below runs
on the original molecule with the identity prefix; it does not claim that
these original endpoints survived a different selected O-prefix.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The owners of the SAME fixed original witness ports. -/
def q97PrimitivePortOriginalOwnerFamily (data : MoleculeData) {k : ℕ}
    (witness : q97PrimitivePortWitness data k) :
    Finset (data.incidence.Atom × data.incidence.Atom) :=
  Finset.univ.image fun i : Fin k =>
    (data.incidence.portAtom (witness.val i).1,
      data.incidence.portAtom (witness.val i).2)

/-- The literal original physical-layer fiber of that owner family. -/
def q97PrimitivePortOriginalLayerFamily (data : MoleculeData) {k : ℕ}
    (witness : q97PrimitivePortWitness data k) (layer : AtomLayer data.layers.bounds) :
    Finset (data.incidence.Atom × data.incidence.Atom) :=
  (q97PrimitivePortOriginalOwnerFamily data witness).filter
    fun pr => data.layers.atomLayer pr.1 = layer

private theorem original_owner_family_ledger (data : MoleculeData) {k : ℕ}
    (witness : q97PrimitivePortWitness data k) :
    (q97PrimitivePortOriginalOwnerFamily data witness).card = k ∧
    (∀ pr ∈ q97PrimitivePortOriginalOwnerFamily data witness,
      ∃ i : Fin k, pr = (data.incidence.portAtom (witness.val i).1,
        data.incidence.portAtom (witness.val i).2)) ∧
    (∀ pr ∈ q97PrimitivePortOriginalOwnerFamily data witness,
      data.incidence.PrimitivePair data.layers pr.1 pr.2) ∧
    (∀ pr ∈ q97PrimitivePortOriginalOwnerFamily data witness,
      ∀ other ∈ q97PrimitivePortOriginalOwnerFamily data witness,
        pr ≠ other → Disjoint ({pr.1, pr.2} : Finset data.incidence.Atom)
          {other.1, other.2}) ∧
    (∀ layer : AtomLayer data.layers.bounds,
      ∀ pr ∈ q97PrimitivePortOriginalLayerFamily data witness layer,
        data.layers.atomLayer pr.1 = layer ∧ data.layers.atomLayer pr.2 = layer) ∧
    (∑ layer : AtomLayer data.layers.bounds,
      (q97PrimitivePortOriginalLayerFamily data witness layer).card) = k := by
  let owners := fun i : Fin k => (data.incidence.portAtom (witness.val i).1,
    data.incidence.portAtom (witness.val i).2)
  have injective : Function.Injective owners := by
    intro i j same
    by_contra different
    have apart := witness.property.2 i j different
    have first : (owners i).1 ∈ ({(owners i).1, (owners i).2} :
        Finset data.incidence.Atom) := Finset.mem_insert_self _ _
    have second : (owners i).1 ∈ ({(owners j).1, (owners j).2} :
        Finset data.incidence.Atom) := by
      rw [congrArg Prod.fst same]
      exact Finset.mem_insert_self _ _
    exact Finset.disjoint_left.mp apart first second
  have cardinal : (q97PrimitivePortOriginalOwnerFamily data witness).card = k := by
    rw [q97PrimitivePortOriginalOwnerFamily, Finset.card_image_of_injective _ injective]
    simp only [Finset.card_univ, Fintype.card_fin]
  have recorded : ∀ pr ∈ q97PrimitivePortOriginalOwnerFamily data witness,
      ∃ i : Fin k, pr = owners i := by
    intro pr member
    obtain ⟨i, _all, equal⟩ := Finset.mem_image.mp member
    exact ⟨i, equal.symm⟩
  have primitive : ∀ pr ∈ q97PrimitivePortOriginalOwnerFamily data witness,
      data.incidence.PrimitivePair data.layers pr.1 pr.2 := by
    intro pr member
    obtain ⟨i, rfl⟩ := recorded pr member
    exact (witness.property.1 i).2.1
  refine ⟨cardinal, recorded, primitive, ?_, ?_, ?_⟩
  · intro pr member other otherMember different
    obtain ⟨i, rfl⟩ := recorded pr member
    obtain ⟨j, rfl⟩ := recorded other otherMember
    exact witness.property.2 i j (fun same => different (congrArg owners same))
  · intro layer pr member
    obtain ⟨original, onLayer⟩ := Finset.mem_filter.mp member
    exact ⟨onLayer, (primitive pr original).1.symm.trans onLayer⟩
  · have partition := Finset.card_eq_sum_card_fiberwise
      (f := fun pr : data.incidence.Atom × data.incidence.Atom =>
        data.layers.atomLayer pr.1)
      (s := q97PrimitivePortOriginalOwnerFamily data witness)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa only [q97PrimitivePortOriginalLayerFamily, cardinal] using partition.symm

/-- The same original-source Choice1 executions, with their selected
owner fibers and literal rebased cut ledger. The reference chooses cuts;
the selected fixed ports retain their whole-cell certificate. -/
structure q97ActualOriginalPrimitivePortChoiceOneExecution
    (data : MoleculeData) {d : ℕ} (D : data.incidence.SplittingData d)
    (support : Set (Definition94Variables d data.incidence))
    (layer : AtomLayer data.layers.bounds)
    (family : Finset (data.incidence.Atom × data.incidence.Atom)) where
  reference : Definition94Variables d data.incidence
  referenceMember : reference ∈ support
  selected : Finset (data.incidence.BondComponent (data.layers.atomsAt layer))
  fiber : data.incidence.BondComponent (data.layers.atomsAt layer) →
    Finset (data.incidence.Atom × data.incidence.Atom)
  pair : data.incidence.BondComponent (data.layers.atomsAt layer) →
    data.incidence.Atom × data.incidence.Atom
  parts : data.incidence.BondComponent (data.layers.atomsAt layer) → data.incidence.proposition1217Run
  ledger : List (data.incidence.BondComponent (data.layers.atomsAt layer) × Finset data.incidence.Atom)
  run : data.incidence.proposition1217Run
  familyCardinality : family.card = ∑ c ∈ selected, (fiber c).card
  fiberOwners : ∀ c ∈ selected, (fiber c).Nonempty ∧ fiber c ⊆ family ∧
    ∀ pr ∈ fiber c,
      pr.1 ∈ data.incidence.componentOfClass (data.layers.atomsAt layer) c ∧
      pr.2 ∈ data.incidence.componentOfClass (data.layers.atomsAt layer) c
  fiberCovers : ∀ pr ∈ family, ∃ c ∈ selected, pr ∈ fiber c
  fiberDisjoint : ∀ c c', c ≠ c' → Disjoint (fiber c) (fiber c')
  pairFacts : ∀ c ∈ selected, pair c ∈ family ∧
    data.incidence.ActualUniformStrongPairPorts D support (pair c).1 (pair c).2 ∧
    data.incidence.PrimitivePair data.layers (pair c).1 (pair c).2 ∧
    data.incidence.definition124IsStronglyDegenerate data.layers
      (q1217PhysicalStateData D reference) (pair c).1 (pair c).2 ∧
    (parts c).start = Finset.univ ∧
    (parts c).remaining = Finset.univ \ data.incidence.componentOfClass (data.layers.atomsAt layer) c ∧
    (parts c).fourCount = 0 ∧
    (parts c).steps.head? = some (Finset.univ, {(pair c).1, (pair c).2})
  selectFamily : data.incidence.proposition1218StageThreeSelectFamily Finset.univ
    (data.layers.atomsAt layer) (selected.image (data.incidence.componentOfClass (data.layers.atomsAt layer)))
  selectTerminal : data.incidence.proposition1218StageThreeSelectTerminal Finset.univ
    (data.layers.atomsAt layer) (selected.image (data.incidence.componentOfClass (data.layers.atomsAt layer)))
  ledgerComponents : (ledger.map Prod.fst).toFinset = selected
  ledgerNodup : (ledger.map Prod.fst).Nodup
  ledgerMasks : ∀ entry ∈ ledger, entry.1 ∈ selected ∧ entry.2 ⊆
    ((selected.image (data.incidence.componentOfClass (data.layers.atomsAt layer))).erase
      (data.incidence.componentOfClass (data.layers.atomsAt layer) entry.1)).biUnion id
  runStart : run.start = Finset.univ
  runEnd : run.remaining = Finset.univ \
    (selected.image (data.incidence.componentOfClass (data.layers.atomsAt layer))).biUnion id
  runFour : run.fourCount = 0
  runFortyFour : run.steps.countP
    (fun sa => decide (data.incidence.PieceIsFortyFour sa.1 sa.2)) = selected.card
  runSteps : run.steps = ledger.flatMap (fun entry =>
    (parts entry.1).steps.map (fun sa => (sa.1 \ entry.2, sa.2)))
  runCuts : ∀ sa ∈ run.steps, sa.2 ⊆
    (selected.image (data.incidence.componentOfClass (data.layers.atomsAt layer))).biUnion id
  runRaw : ∀ sa ∈ run.steps,
    (data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∨
      data.incidence.PieceIsFortyFour sa.1 sa.2
  heads : ∀ entry ∈ ledger,
    (Finset.univ \ entry.2, {(pair entry.1).1, (pair entry.1).2}) ∈ run.steps ∧
    data.incidence.PieceIsFortyFour (Finset.univ \ entry.2)
      {(pair entry.1).1, (pair entry.1).2} ∧
    ((CutComponent.remainderOf data.incidence (Finset.univ \ entry.2)).piece
      {(pair entry.1).1, (pair entry.1).2}).IsFortyFour

/-- Read the same fixed-port owner ledger on any actual data carrier,
including the target of an actual prefix. No source qualification is invented. -/
theorem q97_primitive_port_owner_family_ledger (data : MoleculeData) {k : ℕ}
    (witness : q97PrimitivePortWitness data k) :
    (q97PrimitivePortOriginalOwnerFamily data witness).card = k ∧
    (∀ pr ∈ q97PrimitivePortOriginalOwnerFamily data witness,
      ∃ i : Fin k, pr = (data.incidence.portAtom (witness.val i).1,
        data.incidence.portAtom (witness.val i).2)) ∧
    (∀ pr ∈ q97PrimitivePortOriginalOwnerFamily data witness,
      data.incidence.PrimitivePair data.layers pr.1 pr.2) ∧
    (∀ pr ∈ q97PrimitivePortOriginalOwnerFamily data witness,
      ∀ other ∈ q97PrimitivePortOriginalOwnerFamily data witness,
        pr ≠ other → Disjoint ({pr.1, pr.2} : Finset data.incidence.Atom)
          {other.1, other.2}) ∧
    (∀ layer : AtomLayer data.layers.bounds,
      ∀ pr ∈ q97PrimitivePortOriginalLayerFamily data witness layer,
        data.layers.atomLayer pr.1 = layer ∧ data.layers.atomLayer pr.2 = layer) ∧
    (∑ layer : AtomLayer data.layers.bounds,
      (q97PrimitivePortOriginalLayerFamily data witness layer).card) = k :=
  original_owner_family_ledger data witness

namespace Proposition97Qualified

variable {source : InitialGainMolecule} {family : Family} {d : ℕ}

/-- Produce the original E owner family on the literal non-NONE E leaf.
Every recorded pair retains its original fixed-port certificate on the
actual source support, and all physical-layer fibers account for kE once.
This is not forward endpoint survival through the old word's trace. -/
theorem q97_actual_primitive_port_word_original_owner_family
    (D : source.molecule.data.incidence.SplittingData d)
    (input : QualifiedSourceInput source family d D.eps)
    (constants : CombinationConstants) (word : Word source d) (old : Leaf word)
    (code : Fin (Fintype.card (q97PrimitivePortWitness source.molecule.data
      (q97PrimitivePortWitnessRhoThreshold source constants)))) :
    let k := q97PrimitivePortWitnessRhoThreshold source constants
    let witness := q97PrimitivePortWitnessAt source.molecule.data k code
    let leaf : Leaf (primitivePortWord input D constants word) :=
      ⟨.split code.castSucc old.1, old.2⟩
    let support := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
      (input.support ∩ originalCell input (primitivePortWord input D constants word) leaf)
    (q97PrimitivePortOriginalOwnerFamily source.molecule.data witness).card = k ∧
    (∀ pr ∈ q97PrimitivePortOriginalOwnerFamily source.molecule.data witness,
      ∃ i : Fin k, pr = (source.molecule.data.incidence.portAtom (witness.val i).1,
        source.molecule.data.incidence.portAtom (witness.val i).2)) ∧
    (∀ pr ∈ q97PrimitivePortOriginalOwnerFamily source.molecule.data witness,
      source.molecule.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
        source.molecule.data.incidence.PrimitivePair source.molecule.data.layers pr.1 pr.2) ∧
    (∀ pr ∈ q97PrimitivePortOriginalOwnerFamily source.molecule.data witness,
      ∀ other ∈ q97PrimitivePortOriginalOwnerFamily source.molecule.data witness,
        pr ≠ other → Disjoint ({pr.1, pr.2} : Finset source.molecule.data.incidence.Atom)
          {other.1, other.2}) ∧
    (∀ layer : AtomLayer source.molecule.data.layers.bounds,
      ∀ pr ∈ q97PrimitivePortOriginalLayerFamily source.molecule.data witness layer,
        source.molecule.data.layers.atomLayer pr.1 = layer ∧
          source.molecule.data.layers.atomLayer pr.2 = layer) ∧
    (∑ layer : AtomLayer source.molecule.data.layers.bounds,
      (q97PrimitivePortOriginalLayerFamily source.molecule.data witness layer).card) = k := by
  intro k witness leaf support
  obtain ⟨cardinal, recorded, _primitive, apart, layers, total⟩ :=
    original_owner_family_ledger source.molecule.data witness
  have inside : support ⊆ q97PrimitivePortWitnessCell source.molecule.data D k code.castSucc := by
    exact primitive_port_word_original_image_subset input D constants word leaf
  refine ⟨cardinal, recorded, ?_, apart, layers, total⟩
  intro pr member
  obtain ⟨i, rfl⟩ := recorded pr member
  have geometry := q97_primitive_port_witness_large_uniform source.molecule.data D k code i
  exact ⟨geometry.2.restrict inside, geometry.1⟩

/-- Execute the SAME original witness fiber by the source-forest Choice1
producer, on original M with the actual identity prefix. This preserves
its original endpoints, all fiber cardinalities and the actual cut ledger.
No completed-prefix component cap or final pair-retention claim is added. -/
theorem q97_actual_primitive_port_word_original_choice_one_execution
    (D : source.molecule.data.incidence.SplittingData d)
    (input : QualifiedSourceInput source family d D.eps)
    (sourceForests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (regular : source.molecule.data.incidence.IsRegular)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (constants : CombinationConstants) (word : Word source d) (old : Leaf word)
    (code : Fin (Fintype.card (q97PrimitivePortWitness source.molecule.data
      (q97PrimitivePortWitnessRhoThreshold source constants)))) :
    let k := q97PrimitivePortWitnessRhoThreshold source constants
    let witness := q97PrimitivePortWitnessAt source.molecule.data k code
    let leaf : Leaf (primitivePortWord input D constants word) :=
      ⟨.split code.castSucc old.1, old.2⟩
    let support := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
      (input.support ∩ originalCell input (primitivePortWord input D constants word) leaf)
    support = ∅ ∨ ∀ layer : AtomLayer source.molecule.data.layers.bounds, Nonempty
      (q97ActualOriginalPrimitivePortChoiceOneExecution source.molecule.data D support layer
        (q97PrimitivePortOriginalLayerFamily source.molecule.data witness layer)) := by
  intro k witness leaf support
  obtain ⟨_cardinal, _recorded, uniform, _apart, layers, _total⟩ :=
    q97_actual_primitive_port_word_original_owner_family D input constants word old code
  by_cases live : support.Nonempty
  · obtain ⟨point, inSupport⟩ := live
    apply Or.inr
    intro layer
    let F := q97PrimitivePortOriginalLayerFamily source.molecule.data witness layer
    have selected : ∀ pr ∈ F, pr ∈ q97PrimitivePortOriginalOwnerFamily source.molecule.data witness := by
      intro pr member
      exact (Finset.mem_filter.mp member).1
    have evidence : ∀ pr ∈ F,
        source.molecule.data.incidence.definition124IsStronglyDegenerate source.molecule.data.layers
          (q1217PhysicalStateData D point) pr.1 pr.2 ∧
        source.molecule.data.incidence.PrimitivePair source.molecule.data.layers pr.1 pr.2 ∧
        (GoodnessContext.mk (q1217PhysicalStateData D point).eps
          {((fun e => ((q1217PhysicalStateData D point).x e,
            (q1217PhysicalStateData D point).v e)), (q1217PhysicalStateData D point).t)}
          source.molecule.data.links source.molecule.data.layers :
            GoodnessContext d source.molecule.data.incidence).ChoiceThreePortPair pr.1 pr.2 := by
      intro pr member
      obtain ⟨certificate, primitive⟩ := uniform pr (selected pr member)
      have physical := certificate.atState point inSupport
      exact ⟨q1217_actual_strong_pair_ports_strongly_degenerate source.molecule.data
        source.molecule.wellFormed regular (q1217PhysicalStateData D point) primitive physical,
        primitive, q1217_actual_strong_pair_ports_choice_three source.molecule.data
          (q1217PhysicalStateData D point) physical⟩
    obtain ⟨components, fiber, pair, parts, ledger, run,
        cardinal, owners, covers, apart, pairFacts,
        _carrierCardinality, selectFamily, selectTerminal, ledgerSet, ledgerNodup, masks,
        start, finished, four, count, steps, cuts, raw, _normal, heads⟩ :=
      q1217_completed_original_family_choice_one_run_of_source_forests source.molecule
        source.molecule sourceForests (.done source.molecule.data source.molecule.wellFormed)
        layer regular input.full noTwo (q1217PhysicalStateData D point) F
        (fun pr member => (layers layer pr member).1) evidence
    refine ⟨{
      reference := point
      referenceMember := inSupport
      selected := components
      fiber := fiber
      pair := pair
      parts := parts
      ledger := ledger
      run := run
      familyCardinality := cardinal
      fiberOwners := owners
      fiberCovers := covers
      fiberDisjoint := apart
      pairFacts := ?_
      selectFamily := selectFamily
      selectTerminal := selectTerminal
      ledgerComponents := ledgerSet
      ledgerNodup := ledgerNodup
      ledgerMasks := masks
      runStart := start
      runEnd := finished
      runFour := four
      runFortyFour := count
      runSteps := steps
      runCuts := cuts
      runRaw := raw
      heads := heads }⟩
    intro component member
    obtain ⟨inFiber, strong, _primitive, _choiceThree, partStart, partEnd, partFour,
      partHead, _shape, _partCount, _tail, _partCuts⟩ := pairFacts component member
    have inFamily := (owners component member).2.1 inFiber
    obtain ⟨certificate, primitive⟩ := uniform (pair component) (selected _ inFamily)
    exact ⟨inFamily, certificate, primitive, strong, partStart, partEnd, partFour, partHead⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp live)

private def originalECellSplit (d : ℕ)
    (cell : Set (Definition73RealAssociatedVariables d source.molecule.data.incidence)) :
    OperationTree source.molecule.data.incidence
      (Definition73RealAssociatedVariables d source.molecule.data.incidence) :=
  .split 2 (fun side => if side = 0 then cell else cellᶜ) (fun _ => .leaf)

private theorem originalECellSplit_certified
    (cell : Set (Definition73RealAssociatedVariables d source.molecule.data.incidence))
    (measurable : MeasurableSet cell) : SplitCertified (originalECellSplit d cell) := by
  refine ⟨?_, ?_, fun _ => True.intro⟩
  · intro state
    by_cases inside : state ∈ cell
    · refine ⟨0, ?_, ?_⟩
      · change state ∈ (if (0 : Fin 2) = 0 then cell else cellᶜ)
        rw [ite_eq_left rfl]
        exact inside
      · intro side member
        by_contra different
        have absent : state ∉ cell := by
          simpa only [ite_eq_right different, Set.mem_compl_iff] using member
        exact absent inside
    · refine ⟨1, by simpa using inside, ?_⟩
      intro side member
      have different : side ≠ 0 := by
        intro equal
        change state ∈ (if side = 0 then cell else cellᶜ) at member
        rw [ite_eq_left equal] at member
        exact inside member
      apply Fin.ext
      have bound := side.isLt
      have nonzero : side.val ≠ 0 := fun equal => different (Fin.ext equal)
      omega
  · intro side
    by_cases equal : side = 0
    · simpa only [ite_eq_left equal] using measurable
    · simpa only [ite_eq_right equal] using measurable.compl

/-- Reexecute the actual original Run on this literal original E cell.
The word's target is original M and its trace is the actual identity;
the complementary cell retains the full original molecule. -/
def q97ActualOriginalPrimitivePortLayerWord
    (D : source.molecule.data.incidence.SplittingData d)
    (input : QualifiedSourceInput source family d D.eps)
    (constants : CombinationConstants) (word : Word source d) (old : Leaf word)
    (code : Fin (Fintype.card (q97PrimitivePortWitness source.molecule.data
      (q97PrimitivePortWitnessRhoThreshold source constants))))
    (R : source.molecule.data.incidence.proposition1217Run) : Word source d where
  preSplit := originalECellSplit d (originalCell input (primitivePortWord input D constants word)
    ⟨.split code.castSucc old.1, old.2⟩)
  preSplit_noCut := fun _ => True.intro
  preSplit_certified := originalECellSplit_certified _
    (measurableSet_originalCell input (primitivePortWord input D constants word)
      ⟨.split code.castSucc old.1, old.2⟩)
  target _ := source.molecule.data
  trace _ := .done source.molecule.data source.molecule.wellFormed
  tree branch := match branch with
    | .split side .leaf => if side = 0 then OperationTree.ofCuts source.molecule.data.incidence
        (Definition73RealAssociatedVariables d source.molecule.data.incidence) (R.steps.map Prod.snd) 0
      else .leaf
  tree_certified branch := by
    cases branch with
    | split side rest =>
      cases rest
      by_cases equal : side = 0
      · simpa only [ite_eq_left equal] using splitCertified_of_isCuttingSequence _
          (OperationTree.ofCuts_isCuttingSequence source.molecule.data.incidence
            (Definition73RealAssociatedVariables d source.molecule.data.incidence) (R.steps.map Prod.snd) 0)
      · simp only [ite_eq_right equal, SplitCertified]

/-- The original-cell word executes this same produced Run, and every
branch is legal. Its active output retains the exact recorded components
and its literal final remainder, including all original endpoint names. -/
theorem q97_actual_original_primitive_port_layer_word_readback
    (D : source.molecule.data.incidence.SplittingData d)
    (input : QualifiedSourceInput source family d D.eps)
    (constants : CombinationConstants) (word : Word source d) (old : Leaf word)
    (code : Fin (Fintype.card (q97PrimitivePortWitness source.molecule.data
      (q97PrimitivePortWitnessRhoThreshold source constants))))
    (R : source.molecule.data.incidence.proposition1217Run) (start : R.start = Finset.univ) :
    let produced := q97ActualOriginalPrimitivePortLayerWord D input constants word old code R
    (∀ leaf : Leaf produced, leaf.2.Legal (initialState (produced.target leaf.1))) ∧
    (∀ final : Leaf produced, final.1 = .split 0 .leaf →
      outputMolecule produced final =
        R.steps.map (fun sa => (CutComponent.remainderOf source.molecule.data.incidence sa.1).piece sa.2) ++
          CutMolecule.optional (CutComponent.remainderOf source.molecule.data.incidence R.remaining)) := by
  intro produced
  let V := Definition73RealAssociatedVariables d source.molecule.data.incidence
  have operation := q1217_actual_run_operation V R Set.univ
  obtain ⟨cutting, _one, legal, same⟩ := operation
  rw [start] at legal same
  have forced : ∀ branch : OperationTree.Branch
      (OperationTree.ofCuts source.molecule.data.incidence V (R.steps.map Prod.snd) 0),
      branch = OperationTree.branchOfCuts source.molecule.data.incidence V (R.steps.map Prod.snd) 0 := by
    intro branch
    exact (eq_cuttingBranch _ cutting branch).trans
      (eq_cuttingBranch _ cutting (OperationTree.branchOfCuts _ _ _ _)).symm
  constructor
  · rintro ⟨first, second⟩
    cases first with
    | split side rest =>
      cases rest
      change second.Legal (initialState source.molecule.data)
      revert second
      change ∀ second : OperationTree.Branch (if side = 0 then
        OperationTree.ofCuts source.molecule.data.incidence V (R.steps.map Prod.snd) 0
        else OperationTree.leaf), second.Legal (initialState source.molecule.data)
      by_cases equal : side = 0
      · rw [ite_eq_left equal]
        intro second
        rw [forced second]
        exact legal
      · rw [ite_eq_right equal]
        intro second
        cases second
        change True
        exact True.intro
  · rintro ⟨first, second⟩ active
    cases active
    change (second.run (initialState source.molecule.data)).molecule = _
    revert second
    change ∀ second : OperationTree.Branch (if (0 : Fin 2) = 0 then
      OperationTree.ofCuts source.molecule.data.incidence V (R.steps.map Prod.snd) 0
      else OperationTree.leaf),
      (second.run (initialState source.molecule.data)).molecule =
        R.steps.map (fun sa =>
          (CutComponent.remainderOf source.molecule.data.incidence sa.1).piece sa.2) ++
          CutMolecule.optional (CutComponent.remainderOf source.molecule.data.incidence R.remaining)
    rw [ite_eq_left rfl]
    intro second
    rw [forced second]
    exact congrArg OperationTree.State.molecule same

/-- The original E source produces both its actual Choice1 packet and
its original-target legal cell word. The same run is read into that word;
there is no second prefix, reference selection or cutting execution. -/
theorem q97_actual_primitive_port_word_original_choice_one_layer_word
    (D : source.molecule.data.incidence.SplittingData d)
    (input : QualifiedSourceInput source family d D.eps)
    (sourceForests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (regular : source.molecule.data.incidence.IsRegular)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (constants : CombinationConstants) (word : Word source d) (old : Leaf word)
    (code : Fin (Fintype.card (q97PrimitivePortWitness source.molecule.data
      (q97PrimitivePortWitnessRhoThreshold source constants)))) :
    let k := q97PrimitivePortWitnessRhoThreshold source constants
    let witness := q97PrimitivePortWitnessAt source.molecule.data k code
    let leaf : Leaf (primitivePortWord input D constants word) :=
      ⟨.split code.castSucc old.1, old.2⟩
    let support := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
      (input.support ∩ originalCell input (primitivePortWord input D constants word) leaf)
    support = ∅ ∨ ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      ∃ execution : q97ActualOriginalPrimitivePortChoiceOneExecution source.molecule.data D support layer
          (q97PrimitivePortOriginalLayerFamily source.molecule.data witness layer),
        let produced := q97ActualOriginalPrimitivePortLayerWord D input constants word old code execution.run
        (∀ final : Leaf produced, final.2.Legal (initialState (produced.target final.1))) ∧
        (∀ final : Leaf produced, final.1 = .split 0 .leaf →
          outputMolecule produced final =
            execution.run.steps.map
              (fun sa => (CutComponent.remainderOf source.molecule.data.incidence sa.1).piece sa.2) ++
                CutMolecule.optional (CutComponent.remainderOf source.molecule.data.incidence
                  execution.run.remaining)) := by
  intro k witness leaf support
  rcases q97_actual_primitive_port_word_original_choice_one_execution D input sourceForests
    regular noTwo constants word old code with empty | executions
  · exact Or.inl empty
  · apply Or.inr
    intro layer
    obtain ⟨execution⟩ := executions layer
    refine ⟨execution, ?_⟩
    exact q97_actual_original_primitive_port_layer_word_readback D input constants word old code
      execution.run execution.runStart

end Proposition97Qualified
end
end Boltzmann.HardSphere
