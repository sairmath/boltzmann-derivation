module

public import Boltzmann.Estimates.Prop1217ActualWeakAtomPortWitnessSplitting
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBProfileTerminalDispatch
public import Boltzmann.Estimates.Prop97ActualLeafBranchReplayWord
public import Boltzmann.Estimates.Prop97ActualFreeSparseStopping
public import Boltzmann.Estimates.Prop1217ActualSparsePhysicalReaders
public import Boltzmann.Estimates.Prop1217ActualFreeWeakCount
public import Boltzmann.Estimates.Prop1217ActualTallyShapeContext
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamilySourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorNonweakProfileTalliesSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeakSourceClauses

/-!
# Uniform weak charges on a genuine fallback cell of the same tally

The original weak profile fixes pair time conditions. The additional
finite velocity-pair classifier fixes the ports witnessing weak atoms.
Both charge maps use the supplied complete tally and its actual history;
neither classifier chooses a new cutting. Quantitative statements below
are point-quantified. Empty restrictions do not assert a density budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Proposition97Qualified
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem singleton_end {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (S : Finset M.Atom) (n : M.Atom) (p : M.Port) (owner : M.portAtom p = n) :
    M.PieceEndAt S {n} n p := by
  refine ⟨owner, ?_⟩
  intro bond
  have intactS := section12_segmentIntact_of_piecePortForm_eq_bond bond
  by_cases intactN : M.SegmentIntact {n} (M.portEdge p)
  · rw [M.piecePortForm_of_inside intactS intactN] at bond
    let hbond := path.bondOrientation
    let e : M.BondEdge := ⟨M.portEdge p, bond⟩
    have parent : hbond.parentAtom e = n :=
      Finset.mem_singleton.mp (intactN (M.bcb_parentAtom_mem_segmentAtoms hbond e))
    have child : hbond.childAtom e = n :=
      Finset.mem_singleton.mp (intactN (M.bcb_childAtom_mem_segmentAtoms hbond e))
    have via := hbond.parentVia_endpoints e
    rw [parent, child] at via
    exact acyclic n (Relation.TransGen.single ⟨e.val, via⟩)
  · rw [M.piecePortForm_singleton_eq_free owner intactS intactN] at bond
    exact EdgeForm.noConfusion bond

private theorem atom_uniform_good {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (D : M.SplittingData d) (ctx : GoodnessContext d M) (epsilon : ctx.epsilon = D.eps)
    (S : Finset M.Atom) (n : M.Atom) (earlier : M.CutMolecule)
    (degree : M.pieceDegree S {n} n = 3 ∨ M.pieceDegree S {n} n = 4)
    (e f : M.Edge) (kind : M.atomKind n = .C)
    (first : e ∈ M.edgesAtAtom n) (second : f ∈ M.edgesAtAtom n) (different : e ≠ f)
    (close : ∀ z ∈ ctx.restriction,
      dist (z.1 e).2 (z.1 f).2 ≤ D.epsUpsilon) :
    ctx.IsGood earlier ((CutComponent.remainderOf M S).piece {n}) := by
  obtain ⟨p, ownerP, edgeP⟩ := (M.mem_edgesAtAtom n e).mp first
  obtain ⟨q, ownerQ, edgeQ⟩ := (M.mem_edgesAtAtom n f).mp second
  have endP := singleton_end path acyclic S n p ownerP
  have endQ := singleton_end path acyclic S n q ownerQ
  have serial : M.atomKind n = .O → ¬ M.SerialPortsAt p q := by
    intro isO
    exact (show False from AtomKind.noConfusion (kind.symm.trans isO)).elim
  have ends := q1217_actual_witness_end_pair path acyclic regular S {n}
    (Finset.mem_singleton_self n) endP endQ
    (by simpa only [edgeP, edgeQ] using different) serial
  have velocities : ctx.VelocitiesNear (M.portEdge p) (M.portEdge q) := by
    intro z member
    rw [epsilon]
    simpa only [edgeP, edgeQ, SplittingData.epsUpsilon, farThreshold,
      initialLinkFarFactor, initialLinkUpsilon, upsilon, Real.rpow_eq_pow] using close z member
  rcases degree with three | four
  · obtain ⟨fixed, atFixed⟩ := M.exists_pieceFixedEndAt_of_pieceDegree_eq_three top bottom three
    have fixedPort := q1217_actual_witness_fixed_port path acyclic regular S {n}
      (Finset.mem_singleton_self n) atFixed
    exact Or.inl ⟨(CutComponent.piece_remainderOf_isThree_iff M path acyclic regular S {n}).mpr
      ⟨n, rfl, three⟩, n, rfl, fixed, fixedPort.1, fixedPort.2,
      Or.inr ⟨p, q, ends, Or.inl velocities⟩⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨(CutComponent.piece_remainderOf_isFour_iff M path acyclic regular S {n}).mpr
        ⟨n, rfl, four⟩, n, rfl, Or.inr ⟨p, q, ends, Or.inl velocities⟩⟩)))

private theorem good_steps_card_le {M : RawIncidence} {d : ℕ}
    (T : M.proposition1217Tally) (ctx : GoodnessContext d M)
    (selected : Finset (Finset M.Atom × Finset M.Atom))
    (inside : ∀ sa ∈ selected, sa ∈ T.steps)
    (good : ∀ sa ∈ selected, ∀ i, T.steps[i]? = some sa →
      ctx.IsGood ((q1217TallyComponents T).take i)
        ((CutComponent.remainderOf M sa.1).piece sa.2)) :
    selected.card ≤ ctx.goodCount (q1217TallyComponents T) := by
  have hasIndex (sa : selected) : ∃ i : ℕ,
      i < T.steps.length ∧ T.steps[i]? = some sa.val := by
    obtain ⟨i, bound, value⟩ := List.mem_iff_getElem.mp (inside sa.val sa.property)
    exact ⟨i, bound, by rw [List.getElem?_eq_getElem bound, value]⟩
  choose index bounded atIndex using hasIndex
  let indices := (List.range (q1217TallyComponents T).length).filter fun i =>
    decide (∃ X, (q1217TallyComponents T)[i]? = some X ∧
      ctx.IsGood ((q1217TallyComponents T).take i) X)
  have inIndices (sa : selected) : index sa ∈ indices.toFinset := by
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr ?_, ?_⟩
    · simpa only [q1217TallyComponents, List.length_map] using bounded sa
    · simp only [decide_eq_true_eq]
      refine ⟨(CutComponent.remainderOf M sa.val.1).piece sa.val.2, ?_,
        good sa.val sa.property (index sa) (atIndex sa)⟩
      rw [q1217TallyComponents, List.getElem?_map, atIndex sa]
      rfl
  let embedding : selected → indices.toFinset := fun sa => ⟨index sa, inIndices sa⟩
  have injective : Function.Injective embedding := by
    intro first second same
    have sameIndex : index first = index second := congrArg Subtype.val same
    apply Subtype.ext
    have firstAt := atIndex first
    rw [sameIndex] at firstAt
    exact Option.some.inj (firstAt.symm.trans (atIndex second))
  have bound := Fintype.card_le_of_injective embedding injective
  have count : selected.card ≤ indices.toFinset.card := by
    simpa only [Fintype.card_coe] using bound
  rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)] at count
  exact count

private theorem singleton_step {M : RawIncidence} (T : M.proposition1217Tally)
    (V : Finset M.Atom) (inside : V ⊆ T.start) (singletons : q1215SingletonsOn M T.steps V)
    (n : M.Atom) (member : n ∈ V) :
    ∃ sa ∈ T.steps, sa.2 = {n} ∧
      (M.pieceDegree sa.1 {n} n = 3 ∨ M.pieceDegree sa.1 {n} n = 4) := by
  obtain ⟨sa, inSteps, inPiece⟩ := q1217_tally_atom_cut T n (inside member)
  rcases singletons sa inSteps n member inPiece with ⟨a, single, degree⟩ | ⟨a, single, degree⟩
  · have equal : n = a := Finset.mem_singleton.mp (single ▸ inPiece)
    subst a
    exact ⟨sa, inSteps, single, Or.inl (by simpa only [single] using degree)⟩
  · have equal : n = a := Finset.mem_singleton.mp (single ▸ inPiece)
    subst a
    exact ⟨sa, inSteps, single, Or.inr (by simpa only [single] using degree)⟩

private theorem uniform_atom_count {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (D : M.SplittingData d) (T : M.proposition1217Tally) (V : Finset M.Atom)
    (inside : V ⊆ T.start) (singletons : q1215SingletonsOn M T.steps V)
    (ctx : GoodnessContext d M) (epsilon : ctx.epsilon = D.eps)
    (point : Definition73AllEdgeRealAssociatedVariables d M)
    (fixedWitness : ∀ n ∈ M.definition1216WeaklyDegenerateAtoms (q1217PhysicalStateData D point) V,
      ∃ e f : M.Edge, M.atomKind n = .C ∧ e ∈ M.edgesAtAtom n ∧ f ∈ M.edgesAtAtom n ∧
        e ≠ f ∧ ∀ z ∈ ctx.restriction, dist (z.1 e).2 (z.1 f).2 ≤ D.epsUpsilon) :
    (M.definition1216WeaklyDegenerateAtoms (q1217PhysicalStateData D point) V).card ≤
      ctx.goodCount (q1217TallyComponents T) := by
  let atoms := M.definition1216WeaklyDegenerateAtoms (q1217PhysicalStateData D point) V
  have witness (n : M.Atom) (member : n ∈ atoms) :
      ∃ sa ∈ T.steps, sa.2 = {n} ∧
        ∀ i, T.steps[i]? = some sa → ctx.IsGood ((q1217TallyComponents T).take i)
          ((CutComponent.remainderOf M sa.1).piece sa.2) := by
    obtain ⟨inV, _weak⟩ := definition1216_mem_weaklyDegenerateAtoms.mp member
    obtain ⟨sa, inSteps, single, degree⟩ := singleton_step T V inside singletons n inV
    obtain ⟨e, f, kind, first, second, different, close⟩ := fixedWitness n member
    refine ⟨sa, inSteps, single, ?_⟩
    intro i _atIndex
    rw [single]
    exact atom_uniform_good path acyclic regular top bottom D ctx epsilon sa.1 n
      ((q1217TallyComponents T).take i) degree e f kind first second different close
  let step (n : M.Atom) := if member : n ∈ atoms then Classical.choose (witness n member) else (∅, ∅)
  have facts (n : M.Atom) (member : n ∈ atoms) :
      step n ∈ T.steps ∧ (step n).2 = {n} ∧
        ∀ i, T.steps[i]? = some (step n) → ctx.IsGood ((q1217TallyComponents T).take i)
          ((CutComponent.remainderOf M (step n).1).piece (step n).2) := by
    simpa only [step, dite_eq_left member] using Classical.choose_spec (witness n member)
  have injective : Set.InjOn step (atoms : Set M.Atom) := by
    intro a ha b hb equal
    exact Finset.singleton_inj.mp ((facts a ha).2.1.symm.trans
      ((congrArg Prod.snd equal).trans (facts b hb).2.1))
  have bound : (atoms.image step).card ≤ ctx.goodCount (q1217TallyComponents T) := by
    apply good_steps_card_le T ctx
    · intro sa member
      obtain ⟨n, inAtoms, rfl⟩ := Finset.mem_image.mp member
      exact (facts n inAtoms).1
    · intro sa member
      obtain ⟨n, inAtoms, rfl⟩ := Finset.mem_image.mp member
      exact (facts n inAtoms).2.2
  exact (Finset.card_image_of_injOn injective).symm.trans_le bound

private theorem pair_charge {M : RawIncidence} {d : ℕ}
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (D : M.SplittingData d) (T : M.proposition1217Tally) (V : Finset M.Atom)
    (inside : V ⊆ T.start) (singletons : q1215SingletonsOn M T.steps V)
    (pair : Finset M.Atom) (member : pair ∈ M.definition1216WeaklyDegeneratePairs D V) :
    ∃ sa ∈ T.steps, ∃ a b : M.Atom,
      pair = {a, b} ∧ M.definition1216WeaklyDegeneratePair D a b ∧
      sa.2 = {b} ∧ a ∉ sa.1 ∧ M.pieceDegree sa.1 {b} b = 3 ∧
      M.CutPrecedes (q1217StepsCutTree M T.steps) {a} {b} := by
  obtain ⟨⟨subset, size⟩, a, inA, b, inB, weak⟩ := definition1216_mem_weaklyDegeneratePairs.mp member
  have pairEq : ({a, b} : Finset M.Atom) = pair := by
    apply Finset.eq_of_subset_of_card_le
    · intro n member
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      exact member.elim (fun equal => equal ▸ inA) (fun equal => equal ▸ inB)
    · simp [size, weak.1]
  obtain ⟨sa, stepA, singleA, degreeA⟩ := singleton_step T V inside singletons a (subset inA)
  obtain ⟨sb, stepB, singleB, degreeB⟩ := singleton_step T V inside singletons b (subset inB)
  have different : sa ≠ sb := by
    intro same
    exact weak.1 (Finset.singleton_inj.mp
      (singleA.symm.trans ((congrArg Prod.snd same).trans singleB)))
  have finish (a b : M.Atom) (sa sb : Finset M.Atom × Finset M.Atom)
      (pairEq : pair = {a, b}) (weak : M.definition1216WeaklyDegeneratePair D a b)
      (later : sb ∈ T.steps) (singleA : sa.2 = {a}) (singleB : sb.2 = {b})
      (degree : M.pieceDegree sb.1 {b} b = 3 ∨ M.pieceDegree sb.1 {b} b = 4)
      (order : M.CutPrecedes (q1217StepsCutTree M T.steps) sa.2 sb.2)
      (disjoint : Disjoint sa.2 sb.1) :
      ∃ sc ∈ T.steps, ∃ x y : M.Atom,
        pair = {x, y} ∧ M.definition1216WeaklyDegeneratePair D x y ∧
        sc.2 = {y} ∧ x ∉ sc.1 ∧ M.pieceDegree sc.1 {y} y = 3 ∧
        M.CutPrecedes (q1217StepsCutTree M T.steps) {x} {y} := by
    have removed : a ∉ sb.1 := fun alive =>
      Finset.disjoint_left.mp disjoint (singleA.symm ▸ Finset.mem_singleton_self a) alive
    have three := q1217_removed_neighbor_singleton_three top bottom sb.1 weak.2.2.2.1
      (M.ovAdjacent_symm weak.2.1) removed degree
    exact ⟨sb, later, a, b, pairEq, weak, singleB, removed, three,
      by simpa only [singleA, singleB] using order⟩
  rcases q1217_tally_steps_compare T stepA stepB different with ⟨order, disjoint⟩ | ⟨order, disjoint⟩
  · exact finish a b sa sb pairEq.symm weak stepB singleA singleB degreeB order disjoint
  · exact finish b a sb sa (by simpa only [Finset.pair_comm] using pairEq.symm)
      (definition1216_weaklyDegeneratePair_symm weak) stepA singleB singleA degreeA order disjoint

private theorem uniform_pair_count {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (D : M.SplittingData d) (T : M.proposition1217Tally) (V : Finset M.Atom)
    (inside : V ⊆ T.start) (singletons : q1215SingletonsOn M T.steps V)
    (ctx : GoodnessContext d M) (epsilon : ctx.epsilon = D.eps)
    (point : Definition73AllEdgeRealAssociatedVariables d M)
    (fixedPair : ∀ a ∈ V, ∀ b ∈ V,
      M.definition1216WeaklyDegeneratePair (q1217PhysicalStateData D point) a b →
        ∀ z ∈ ctx.restriction,
          M.definition1216WeaklyDegeneratePair (q1217PhysicalStateData D z) a b) :
    (M.definition1216WeaklyDegeneratePairs (q1217PhysicalStateData D point) V).card ≤
      ctx.goodCount (q1217TallyComponents T) := by
  let tested := q1217_actual_tally_splittingData (q1217PhysicalStateData D point) T
  let pairs := M.definition1216WeaklyDegeneratePairs (q1217PhysicalStateData D point) V
  have witness (pair : Finset M.Atom) (member : pair ∈ pairs) :=
    pair_charge top bottom tested T V inside singletons pair member
  let step (pair : Finset M.Atom) :=
    if member : pair ∈ pairs then Classical.choose (witness pair member) else (∅, ∅)
  have facts (pair : Finset M.Atom) (member : pair ∈ pairs) :
      step pair ∈ T.steps ∧ ∃ a b : M.Atom,
        pair = {a, b} ∧ M.definition1216WeaklyDegeneratePair tested a b ∧
        (step pair).2 = {b} ∧ a ∉ (step pair).1 ∧
        M.pieceDegree (step pair).1 {b} b = 3 ∧
        M.CutPrecedes (q1217StepsCutTree M T.steps) {a} {b} := by
    simpa only [step, dite_eq_left member] using Classical.choose_spec (witness pair member)
  have injective : Set.InjOn step (pairs : Set (Finset M.Atom)) := by
    intro pair member other inOther equal
    obtain ⟨_, a, b, pairEq, weak, single, removed, degree, _⟩ := facts pair member
    obtain ⟨_, c, e, otherEq, weakOther, singleOther, removedOther, _, _⟩ := facts other inOther
    have laterEq : b = e := Finset.singleton_inj.mp
      (single.symm.trans ((congrArg Prod.snd equal).trans singleOther))
    subst e
    have earlierEq : a = c := q1217_removed_c_neighbors_unique_at_three path top bottom
      (step pair).1 weak.2.2.2.1 weak.2.2.1 weakOther.2.2.1 degree
      (M.ovAdjacent_symm weak.2.1) (M.ovAdjacent_symm weakOther.2.1) removed
      (by simpa only [equal] using removedOther)
    subst c
    exact pairEq.trans otherEq.symm
  have good (pair : Finset M.Atom) (member : pair ∈ pairs) :
      ∀ i, T.steps[i]? = some (step pair) → ctx.IsGood ((q1217TallyComponents T).take i)
        ((CutComponent.remainderOf M (step pair).1).piece (step pair).2) := by
    obtain ⟨_inSteps, a, b, pairEq, weak, single, removed, degree, before⟩ := facts pair member
    obtain ⟨⟨subset, _size⟩, _x, _hx, _y, _hy, _weak⟩ :=
      definition1216_mem_weaklyDegeneratePairs.mp member
    have aInV : a ∈ V := subset (by rw [pairEq]; simp)
    have bInV : b ∈ V := subset (by rw [pairEq]; simp)
    obtain ⟨fixed, atFixed, _⟩ := q1217_removed_neighbor_fixed_end (step pair).1
      weak.2.2.2.1 (M.ovAdjacent_symm weak.2.1) removed
    intro i atIndex
    have prior : M.PriorAtom tested (step pair).2 a :=
      ⟨{a}, by simpa only [single, tested, q1217_actual_tally_splittingData] using before,
        Finset.mem_singleton_self a⟩
    obtain ⟨p, earlier⟩ := q1217_actual_prior_atom_live_port path acyclic regular
      (q1217PhysicalStateData D point) T atIndex prior
    have fixedPort := q1217_actual_witness_fixed_port (n := b) (p := fixed) path acyclic regular
      (step pair).1 (step pair).2 (by rw [single]; exact Finset.mem_singleton_self b)
      (by simpa only [single] using atFixed)
    refine Or.inl ⟨(CutComponent.piece_remainderOf_isThree_iff M path acyclic regular
      (step pair).1 (step pair).2).mpr ⟨b, single, by simpa only [single] using degree⟩,
      b, single, fixed, fixedPort.1, fixedPort.2, Or.inl ⟨a, p, earlier, Or.inl ?_⟩⟩
    intro z inCell
    rw [epsilon, abs_sub_comm]
    exact (fixedPair a aInV b bInV weak z inCell).2.2.2.2
  have bound : (pairs.image step).card ≤ ctx.goodCount (q1217TallyComponents T) := by
    apply good_steps_card_le T ctx
    · intro sa member
      obtain ⟨pair, inPairs, rfl⟩ := Finset.mem_image.mp member
      exact (facts pair inPairs).1
    · intro sa member
      obtain ⟨pair, inPairs, rfl⟩ := Finset.mem_image.mp member
      exact good pair inPairs
  exact (Finset.card_image_of_injOn injective).symm.trans_le bound

private theorem weak_cell_native_part_readback
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    {d : ℕ} (originalD : M.data.incidence.SplittingData d)
    (A : Finset N.data.incidence.Atom)
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD).numCases)
    (originalState : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (prefixState : Definition73AllEdgeRealAssociatedVariables d N.data.incidence)
    (read : trace.stateTransport originalState = prefixState)
    (part : (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD).Part
      code originalState) :
    (q1217ActualWeakSplitting
      (p1218_actual_output_splittingData N.data N.wellFormed A true
        (q1218_actual_prefix_splittingData trace originalD))).Part code
      (q1217ActualOutputState N.data N.wellFormed A true d prefixState) := by
  have nativePart : (q1217ActualWeakSplitting
      (p1218_actual_output_splittingData N.data N.wellFormed A true
        (q1218_actual_prefix_splittingData trace originalD))).Part code
      (q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport originalState)) := by
    simpa only [q1217InitialGainBoundedErrorNonweakProfileSplitting, Splitting.Part] using part
  simpa only [read] using nativePart

private theorem weak_cell_free_sparse_pair_readback
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    {d : ℕ} (originalD : M.data.incidence.SplittingData d)
    (state : Definition73AllEdgeRealAssociatedVariables d N.data.incidence)
    (a b : N.data.incidence.Atom) :
    N.data.incidence.definition1216WeaklyDegeneratePair
      (q1217PhysicalStateData
        (q1218_actual_prefix_splittingData trace
          (q97ActualFreeSparseSourceData M.data originalD)) state) a b ↔
      N.data.incidence.definition1216WeaklyDegeneratePair
        (q1217PhysicalStateData (q1218_actual_prefix_splittingData trace originalD) state) a b := by
  unfold definition1216WeaklyDegeneratePair
  rfl

private theorem profile_pair_uniform
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    {d : ℕ} (originalD : M.data.incidence.SplittingData d)
    (A V : Finset N.data.incidence.Atom) (inside : V ⊆ A)
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD).numCases)
    (originalStates : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (coarse : ∀ state ∈ originalStates,
      (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD).Part code state)
    (ctx : GoodnessContext d N.data.incidence)
    (inImage : ctx.restriction ⊆ trace.stateTransport '' originalStates)
    (point : Definition73AllEdgeRealAssociatedVariables d N.data.incidence)
    (pointMember : point ∈ ctx.restriction) :
    let D := q1218_actual_prefix_splittingData trace (q97ActualFreeSparseSourceData M.data originalD)
    ∀ a ∈ V, ∀ b ∈ V,
      N.data.incidence.definition1216WeaklyDegeneratePair (q1217PhysicalStateData D point) a b →
        ∀ z ∈ ctx.restriction,
          N.data.incidence.definition1216WeaklyDegeneratePair (q1217PhysicalStateData D z) a b := by
  intro D a inA b inB weak z inCell
  let F := generalCutOutputData N.data N.wellFormed A true
  let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
  let originalPrefixD := q1218_actual_prefix_splittingData trace originalD
  let bandD := p1218_actual_output_splittingData N.data N.wellFormed A true originalPrefixD
  let a' : F.incidence.Atom := atoms.symm ⟨a, decide_eq_true (inside inA)⟩
  let b' : F.incidence.Atom := atoms.symm ⟨b, decide_eq_true (inside inB)⟩
  have aRead : (atoms a').val = a := congrArg Subtype.val (atoms.apply_symm_apply _)
  have bRead : (atoms b').val = b := congrArg Subtype.val (atoms.apply_symm_apply _)
  obtain ⟨first, firstMember, firstRead⟩ := inImage pointMember
  obtain ⟨second, secondMember, secondRead⟩ := inImage inCell
  let firstNative := q1217ActualOutputState N.data N.wellFormed A true d point
  let secondNative := q1217ActualOutputState N.data N.wellFormed A true d z
  have firstPart : (q1217ActualWeakSplitting bandD).Part code firstNative :=
    weak_cell_native_part_readback M N trace originalD A code first point firstRead
      (coarse first firstMember)
  have secondPart : (q1217ActualWeakSplitting bandD).Part code secondNative :=
    weak_cell_native_part_readback M N trace originalD A code second z secondRead
      (coarse second secondMember)
  have weakFirst : F.incidence.definition1216WeaklyDegeneratePair
      (q1217PhysicalStateData bandD firstNative) a' b' := by
    have target : N.data.incidence.definition1216WeaklyDegeneratePair
        (q1217PhysicalStateData originalPrefixD point) (atoms a').val (atoms b').val := by
      have originalWeak :=
        (weak_cell_free_sparse_pair_readback M N trace originalD point a b).mp weak
      simpa only [aRead, bRead] using originalWeak
    exact (q1217_actual_free_weak_pair_iff N.data N.wellFormed A
      (q1217PhysicalStateData originalPrefixD point) a' b').mpr target
  have fixed := q1217_actual_weak_splitting_part_weak_iff F.incidence
    (generalCutOutputData_wellFormed N.data N.wellFormed A true).linePathWellFormed bandD
    code firstNative secondNative firstPart secondPart
  have weakSecond := (fixed.2 a' b').mp weakFirst
  have target := (q1217_actual_free_weak_pair_iff N.data N.wellFormed A
    (q1217PhysicalStateData originalPrefixD z) a' b').mp weakSecond
  have targetD :=
    (weak_cell_free_sparse_pair_readback M N trace originalD z
      (atoms a').val (atoms b').val).mpr target
  simpa only [aRead, bRead] using targetD

/-- One finite witness split, followed by the supplied SAME complete
tally's recorded cuts. This operation does not choose or refine a tally. -/
def q1217ActualWeakAtomPortWitnessProgram {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) :
    OperationTree M (Definition73AllEdgeRealAssociatedVariables d M) :=
  let splitting := q1217ActualWeakAtomPortWitnessSplitting D
  .split splitting.numCases (fun code => {point | splitting.Part code point})
    (fun _ => OperationTree.ofCuts M _ (T.steps.map Prod.snd) 0)

private theorem witness_program_certified {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (D : M.SplittingData d) (T : M.proposition1217Tally) :
    SplitCertified (q1217ActualWeakAtomPortWitnessProgram D T) := by
  have measurable := (q1217_actual_weak_atom_port_witness_splitting_measurable_and_numCases
    M path acyclic top bottom D).2.2.1
  refine ⟨?_, measurable, ?_⟩
  · intro point
    refine ⟨(q1217ActualWeakAtomPortWitnessSplitting D).subCase point, rfl, ?_⟩
    intro code member
    exact member.symm
  · intro code
    exact splitCertified_of_isCuttingSequence _ (OperationTree.ofCuts_isCuttingSequence M _ _ 0)

private theorem witness_program_cases {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) :
    (q1217ActualWeakAtomPortWitnessProgram D T).subCases =
      (q1217ActualWeakAtomPortWitnessSplitting D).numCases := by
  simp only [q1217ActualWeakAtomPortWitnessProgram, OperationTree.subCases,
    OperationTree.subCases_eq_one_of_isCuttingSequence _
      (OperationTree.ofCuts_isCuttingSequence M _ _ 0),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fin]

private theorem cuts_cells (M : RawIncidence) (V : Type) :
    ∀ (cuts : List (Finset M.Atom)) (i : ℕ),
      Branch.cells (OperationTree.branchOfCuts M V cuts i) = Set.univ
  | [], _ => rfl
  | _ :: rest, i => cuts_cells M V rest (i + 1)

private theorem witness_program_readback {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (whole : T.start = Finset.univ)
    (restriction : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (branch : (q1217ActualWeakAtomPortWitnessProgram D T).Branch) :
    let state : OperationTree.State M (Definition73AllEdgeRealAssociatedVariables d M) :=
      ⟨CutMolecule.optional (CutComponent.remainderOf M Finset.univ), restriction⟩
    branch.Legal state ∧
      branch.run state = ⟨q1217TallyComponents T, restriction ∩ Branch.cells branch⟩ := by
  intro state
  cases branch with
  | split code tail =>
    have tailEq := OperationTree.Branch.eq_branchOfCuts M _ (T.steps.map Prod.snd) 0 tail
    subst tail
    have run := q1217_actual_tally_operation _ T
      (restriction ∩ {point | (q1217ActualWeakAtomPortWitnessSplitting D).Part code point})
    rw [whole] at run
    refine ⟨⟨?_, run.2.2.1⟩, ?_⟩
    · intro point
      refine ⟨(q1217ActualWeakAtomPortWitnessSplitting D).subCase point, rfl, ?_⟩
      intro other member
      exact member.symm
    · simpa only [q1217ActualWeakAtomPortWitnessProgram, Branch.run, Branch.cells,
        cuts_cells, Set.inter_univ] using run.2.2.2

/-- On the genuine fallback original cell, the fixed port classifier
charges weak atoms and weak pairs to the supplied same complete tally.
The lower bound is point-quantified; empty cells assert no density. -/
theorem q97_actual_profile_weak_fallback_same_tally_cell_count_of_input
    {parameters : MoleculeData.Definition320Parameters} {family : Family} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (_empty : R.deleted = ∅)
    (_ordered : ∀ a b : N.data.incidence.Atom, N.data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (regular : N.data.incidence.IsRegular) (_noTwo : N.data.incidence.NoTwoOvSegments)
    (_full : N.data.IsFull) (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d originalD.eps)
    (cTwo cThree : ℝ) :
    let Y := proposition1213Y R N.wellFormed.bondOrientation
      (q1213BoundaryLines N sel.boundary) sel.lineSet (some lowerLayer) sel.zetaU
    let V := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD
    ∀ (T : N.data.incidence.proposition1217Tally)
      (_whole : T.start = Finset.univ)
      (_shapes : ∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
      (_singletons : q1215SingletonsOn N.data.incidence T.steps V)
      (partMeasurable : ∀ code : Fin splitting.numCases,
        MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
          splitting.Part code state})
      (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
      (code : Fin splitting.numCases) (_phaseLeaf : phases code = .leaf),
    let oldWord := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
    ∀ branch : (CutStaged.normalize (phases code)).Branch,
    let oldLeaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
      partMeasurable phases code branch
    let oldSupport := input.support ∩ originalCell input oldWord oldLeaf
    (∀ x ∈ oldSupport,
      q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
        originalD cTwo cThree
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x)) →
    let currentD := q1218_actual_prefix_splittingData trace
      (q97ActualFreeSparseSourceData M.data originalD)
    let currentSupport := trace.stateTransport ''
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full '' oldSupport)
    let witnessSplitting := q1217ActualWeakAtomPortWitnessSplitting currentD
    let program := q1217ActualWeakAtomPortWitnessProgram currentD T
    Measurable witnessSplitting.subCase ∧
      witnessSplitting.numCases ≤ 7 ^ Fintype.card N.data.incidence.Atom ∧
      SplitCertified program ∧ program.subCases = witnessSplitting.numCases ∧
      ∀ outBranch : program.Branch,
        let cell := currentSupport ∩ Boltzmann.Molecule.RawIncidence.OperationTree.P818.Branch.cells outBranch
        let ctx : GoodnessContext d N.data.incidence :=
          ⟨originalD.eps, cell, N.data.links, N.data.layers⟩
        let state : OperationTree.State N.data.incidence
            (Definition73AllEdgeRealAssociatedVariables d N.data.incidence) :=
          ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), currentSupport⟩
        outBranch.Legal state ∧
        outBranch.run state = ⟨q1217TallyComponents T, cell⟩ ∧
        ctx.OnlyGoodNormalBad (q1217TallyComponents T) ∧
        (∀ point ∈ cell,
          N.data.incidence.definition1216WeakDegeneracyCount
            (q1217PhysicalStateData currentD point) V ≤
              2 * ctx.goodCount (q1217TallyComponents T)) ∧
        (∀ point ∈ cell,
          cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
            2 * (ctx.goodCount (q1217TallyComponents T) : ℝ)) := by
  intro Y V A splitting T whole shapes singletons partMeasurable phases code _phaseLeaf oldWord branch oldLeaf
    oldSupport dominance currentD currentSupport witnessSplitting program
  have classifier := q1217_actual_weak_atom_port_witness_splitting_measurable_and_numCases
    N.data.incidence N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic
    N.wellFormed.atomsHaveTwoTopPorts N.wellFormed.atomsHaveTwoBottomPorts currentD
  have inWhole : V ⊆ T.start := by rw [whole]; exact Finset.subset_univ _
  have inBand : V ⊆ A :=
    (N.data.incidence.ud_definition1214LayerV_subset N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y).trans
      (R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_refl _)
        (ThinLayer.le_of_lt (lower.below lowerLayer selected)))
  let originalStates := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    input.full '' oldSupport
  have coarse : ∀ state ∈ originalStates, splitting.Part code state := by
    rintro state ⟨x, member, rfl⟩
    exact member.2.1.1
  refine ⟨classifier.1, ?_, witness_program_certified N.wellFormed.linePathWellFormed
    N.wellFormed.parentAcyclic N.wellFormed.atomsHaveTwoTopPorts N.wellFormed.atomsHaveTwoBottomPorts currentD T,
    witness_program_cases currentD T, ?_⟩
  · simpa only [Identity.card] using classifier.2.1
  · intro outBranch cell ctx state
    have actual := witness_program_readback currentD T whole currentSupport outBranch
    have rawCount : ∀ point ∈ cell,
        N.data.incidence.definition1216WeakDegeneracyCount
          (q1217PhysicalStateData currentD point) V ≤
            2 * ctx.goodCount (q1217TallyComponents T) := by
      intro point pointMember
      dsimp only [program, q1217ActualWeakAtomPortWitnessProgram] at outBranch
      cases outBranch with
      | split witnessCode tail =>
        have pointPart : witnessSplitting.Part witnessCode point := pointMember.2.1
        have allPart : ∀ z ∈ ctx.restriction, witnessSplitting.Part witnessCode z := by
          intro z member
          exact member.2.1
        have atomBound := uniform_atom_count N.wellFormed.linePathWellFormed
          N.wellFormed.parentAcyclic regular N.wellFormed.atomsHaveTwoTopPorts N.wellFormed.atomsHaveTwoBottomPorts
          currentD T V inWhole singletons ctx rfl point (by
            intro n member
            have weak := (definition1216_mem_weaklyDegenerateAtoms.mp member).2
            have present := (q1217_actual_weak_atom_port_witness_part_weak_iff
              currentD witnessCode point pointPart n).mp weak
            cases chosen : q1217ActualWeakAtomPortWitnessChoice currentD witnessCode n with
            | none => exact False.elim (present chosen)
            | some witness =>
              obtain ⟨e, f, _pair, kind, first, second, different, uniform⟩ :=
                q1217_actual_weak_atom_port_witness_uniform_via
                  currentD witnessCode n witness chosen
              exact ⟨e, f, kind, first, second, different,
                fun z member => (uniform z (allPart z member)).2.2.2.2⟩)
        have pairBound := uniform_pair_count N.wellFormed.linePathWellFormed
          N.wellFormed.parentAcyclic regular N.wellFormed.atomsHaveTwoTopPorts N.wellFormed.atomsHaveTwoBottomPorts
          currentD T V inWhole singletons ctx rfl point
          (profile_pair_uniform M N trace originalD A V inBand code originalStates coarse ctx
            (fun _ member => member.1) point pointMember)
        change (N.data.incidence.definition1216WeaklyDegenerateAtoms
          (q1217PhysicalStateData currentD point) V).card +
            (N.data.incidence.definition1216WeaklyDegeneratePairs
              (q1217PhysicalStateData currentD point) V).card ≤ _
        omega
    refine ⟨actual.1, actual.2,
      q1217_actual_tally_only_good_normal_bad N.wellFormed.linePathWellFormed
        N.wellFormed.parentAcyclic regular T ctx shapes, rawCount, ?_⟩
    intro point pointMember
    obtain ⟨originalState, ⟨x, member, rfl⟩, pointRead⟩ := pointMember.1
    have lowerBound := (dominance x member).2
    have physical := q1217_actual_prefix_physical_state_data trace originalD
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x)
    rw [physical] at lowerBound
    change cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
      (N.data.incidence.definition1216WeakDegeneracyCount
        (q1217PhysicalStateData currentD
          (trace.stateTransport (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
            input.full x))) V : ℝ) at lowerBound
    rw [pointRead] at lowerBound
    have boundReal : (N.data.incidence.definition1216WeakDegeneracyCount
        (q1217PhysicalStateData currentD point) V : ℝ) ≤
          2 * (ctx.goodCount (q1217TallyComponents T) : ℝ) := by exact_mod_cast rawCount point pointMember
    exact lowerBound.trans boundReal

/-- Legacy error-family entry projects the same physical count once. -/
theorem q97_actual_profile_weak_fallback_same_tally_cell_count
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (_member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (_empty : R.deleted = ∅)
    (_ordered : ∀ a b : N.data.incidence.Atom, N.data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (regular : N.data.incidence.IsRegular) (_noTwo : N.data.incidence.NoTwoOvSegments)
    (_full : N.data.IsFull) (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d originalD.eps)
    (cTwo cThree : ℝ) :
    let Y := proposition1213Y R N.wellFormed.bondOrientation
      (q1213BoundaryLines N sel.boundary) sel.lineSet (some lowerLayer) sel.zetaU
    let V := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD
    ∀ (T : N.data.incidence.proposition1217Tally)
      (_whole : T.start = Finset.univ)
      (_shapes : ∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
      (_singletons : q1215SingletonsOn N.data.incidence T.steps V)
      (partMeasurable : ∀ code : Fin splitting.numCases,
        MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
          splitting.Part code state})
      (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
      (code : Fin splitting.numCases) (_phaseLeaf : phases code = .leaf),
    let oldWord := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
    ∀ branch : (CutStaged.normalize (phases code)).Branch,
    let oldLeaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
      partMeasurable phases code branch
    let oldSupport := input.support ∩ originalCell input oldWord oldLeaf
    (∀ x ∈ oldSupport,
      q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
        originalD cTwo cThree
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x)) →
    let currentD := q1218_actual_prefix_splittingData trace
      (q97ActualFreeSparseSourceData M.data originalD)
    let currentSupport := trace.stateTransport ''
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full '' oldSupport)
    let witnessSplitting := q1217ActualWeakAtomPortWitnessSplitting currentD
    let program := q1217ActualWeakAtomPortWitnessProgram currentD T
    Measurable witnessSplitting.subCase ∧
      witnessSplitting.numCases ≤ 7 ^ Fintype.card N.data.incidence.Atom ∧
      SplitCertified program ∧ program.subCases = witnessSplitting.numCases ∧
      ∀ outBranch : program.Branch,
        let cell := currentSupport ∩ Boltzmann.Molecule.RawIncidence.OperationTree.P818.Branch.cells outBranch
        let ctx : GoodnessContext d N.data.incidence :=
          ⟨originalD.eps, cell, N.data.links, N.data.layers⟩
        let state : OperationTree.State N.data.incidence
            (Definition73AllEdgeRealAssociatedVariables d N.data.incidence) :=
          ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), currentSupport⟩
        outBranch.Legal state ∧
        outBranch.run state = ⟨q1217TallyComponents T, cell⟩ ∧
        ctx.OnlyGoodNormalBad (q1217TallyComponents T) ∧
        (∀ point ∈ cell,
          N.data.incidence.definition1216WeakDegeneracyCount
            (q1217PhysicalStateData currentD point) V ≤
              2 * ctx.goodCount (q1217TallyComponents T)) ∧
        (∀ point ∈ cell,
          cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
            2 * (ctx.goodCount (q1217TallyComponents T) : ℝ)) := by
  exact q97_actual_profile_weak_fallback_same_tally_cell_count_of_input M N gain trace R _empty
    _ordered sel lower lowerLayer selected regular _noTwo _full d originalD input cTwo cThree

/-- Pull the same all-edge witness cells back through the genuine full
chart. The recorded cuts remain literally those of the supplied tally. -/
def q97ActualWeakAtomPortWitnessRealProgram (data : MoleculeData) {d : ℕ}
    (full : data.IsFull) (D : data.incidence.SplittingData d)
    (T : data.incidence.proposition1217Tally) :
    OperationTree data.incidence (Definition73RealAssociatedVariables d data.incidence) :=
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
  let splitting := q1217ActualWeakAtomPortWitnessSplitting D
  .split splitting.numCases (fun code => chart ⁻¹' {point | splitting.Part code point})
    (fun _ => OperationTree.ofCuts data.incidence _ (T.steps.map Prod.snd) 0)

private theorem real_program_certified (data : MoleculeData) {d : ℕ}
    (wf : data.WellFormed) (full : data.IsFull) (D : data.incidence.SplittingData d)
    (T : data.incidence.proposition1217Tally) :
    SplitCertified (q97ActualWeakAtomPortWitnessRealProgram data full D T) := by
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  have measurable := (q1217_actual_weak_atom_port_witness_splitting_measurable_and_numCases
    data.incidence wf.linePathWellFormed wf.parentAcyclic
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts D).2.2.1
  refine ⟨?_, fun code => (measurable code).preimage chart.measurable, ?_⟩
  · intro point
    refine ⟨(q1217ActualWeakAtomPortWitnessSplitting D).subCase (chart point), rfl, ?_⟩
    intro code member
    exact member.symm
  · intro code
    exact splitCertified_of_isCuttingSequence _ (OperationTree.ofCuts_isCuttingSequence _ _ _ 0)

private theorem real_program_cases (data : MoleculeData) {d : ℕ}
    (full : data.IsFull) (D : data.incidence.SplittingData d)
    (T : data.incidence.proposition1217Tally) :
    (q97ActualWeakAtomPortWitnessRealProgram data full D T).subCases =
      (q1217ActualWeakAtomPortWitnessSplitting D).numCases := by
  simp only [q97ActualWeakAtomPortWitnessRealProgram, OperationTree.subCases,
    OperationTree.subCases_eq_one_of_isCuttingSequence _
      (OperationTree.ofCuts_isCuttingSequence _ _ _ 0),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fin]

private def real_branch_raw (data : MoleculeData) {d : ℕ}
    (full : data.IsFull) (D : data.incidence.SplittingData d)
    (T : data.incidence.proposition1217Tally)
    (branch : (q97ActualWeakAtomPortWitnessRealProgram data full D T).Branch) :
    (q1217ActualWeakAtomPortWitnessProgram D T).Branch :=
  .split ((OperationTree.P818.Branch.splitEquiv branch).1)
    (OperationTree.branchOfCuts data.incidence _ (T.steps.map Prod.snd) 0)

private theorem real_branch_cells (data : MoleculeData) {d : ℕ}
    (full : data.IsFull) (D : data.incidence.SplittingData d)
    (T : data.incidence.proposition1217Tally)
    (branch : (q97ActualWeakAtomPortWitnessRealProgram data full D T).Branch) :
    Branch.cells branch =
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) ⁻¹'
        Branch.cells (real_branch_raw data full D T branch) := by
  cases branch with
  | split code tail =>
    have tailEq := OperationTree.Branch.eq_branchOfCuts data.incidence _ (T.steps.map Prod.snd) 0 tail
    subst tail
    dsimp only [real_branch_raw, OperationTree.P818.Branch.splitEquiv]
    simp only [Equiv.coe_fn_mk, Branch.cells, cuts_cells, Set.inter_univ]

private theorem real_program_readback (data : MoleculeData) {d : ℕ}
    (full : data.IsFull) (D : data.incidence.SplittingData d)
    (T : data.incidence.proposition1217Tally) (whole : T.start = Finset.univ)
    (restriction : Set (Definition73RealAssociatedVariables d data.incidence))
    (branch : (q97ActualWeakAtomPortWitnessRealProgram data full D T).Branch) :
    let state : OperationTree.State data.incidence (Definition73RealAssociatedVariables d data.incidence) :=
      ⟨CutMolecule.optional (CutComponent.remainderOf data.incidence Finset.univ), restriction⟩
    branch.Legal state ∧
      branch.run state = ⟨q1217TallyComponents T, restriction ∩ Branch.cells branch⟩ := by
  intro state
  cases branch with
  | split code tail =>
    have tailEq := OperationTree.Branch.eq_branchOfCuts data.incidence _ (T.steps.map Prod.snd) 0 tail
    subst tail
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    have actual := q1217_actual_tally_operation _ T
      (restriction ∩ chart ⁻¹' {point | (q1217ActualWeakAtomPortWitnessSplitting D).Part code point})
    rw [whole] at actual
    refine ⟨⟨?_, actual.2.2.1⟩, ?_⟩
    · intro point
      refine ⟨(q1217ActualWeakAtomPortWitnessSplitting D).subCase (chart point), rfl, ?_⟩
      intro other member
      exact member.symm
    · simpa only [q97ActualWeakAtomPortWitnessRealProgram, Branch.run, Branch.cells,
        cuts_cells, Set.inter_univ] using actual.2.2.2

namespace Proposition97Qualified

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- The actual dispatch table either retains its already selected branch
or installs the same supplied tally and its fixed velocity-witness cells. -/
def leafWeakWitnessProgram (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (originalD : source.molecule.data.incidence.SplittingData d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (old : Leaf word) : OperationTree (word.target old.1).incidence
      (Definition73RealAssociatedVariables d (word.target old.1).incidence) :=
  match replacements old with
  | none => old.2.forcedProgram
  | some tally => q97ActualWeakAtomPortWitnessRealProgram (word.target old.1)
      ((word.trace old.1).target_isFull input.full)
      (q1218_actual_prefix_splittingData (word.trace old.1)
        (q97ActualFreeSparseSourceData source.molecule.data originalD)) tally

private theorem leaf_weak_program_certified (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (originalD : source.molecule.data.incidence.SplittingData d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally) (old : Leaf word) :
    SplitCertified (leafWeakWitnessProgram input word originalD replacements old) := by
  cases same : replacements old with
  | none =>
    simpa only [leafWeakWitnessProgram, same] using
      splitCertified_of_isCuttingSequence _ old.2.forcedProgram_isCuttingSequence
  | some tally =>
    simpa only [leafWeakWitnessProgram, same] using
      real_program_certified (word.target old.1) (word.trace old.1).target_wellFormed
        ((word.trace old.1).target_isFull input.full)
        (q1218_actual_prefix_splittingData (word.trace old.1)
          (q97ActualFreeSparseSourceData source.molecule.data originalD)) tally

/-- This is the sole program-word assembly: it keeps each actual old
cell, prefix, clock and gain, and makes no tally or refiner selection. -/
def actualLeafWeakWitnessWord (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (originalD : source.molecule.data.incidence.SplittingData d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally) : Word source d :=
  leafProgramWord input word (leafWeakWitnessProgram input word originalD replacements)
    (leaf_weak_program_certified input word originalD replacements)

def actualLeafWeakWitnessOldLeaf (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (originalD : source.molecule.data.incidence.SplittingData d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualLeafWeakWitnessWord input word originalD replacements)) : Leaf word :=
  leafProgramWordBranchEquiv input word (leafWeakWitnessProgram input word originalD replacements)
    (leaf_weak_program_certified input word originalD replacements) leaf.1

/-- The exact finite case sum uses one case on retained branches and the
same witness classifier on replaced branches, including zero atoms. -/
theorem actual_leaf_weak_witness_word_card
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally) :
    Fintype.card (Leaf (actualLeafWeakWitnessWord input word originalD replacements)) =
      ∑ old : Leaf word, match replacements old with
      | none => 1
      | some _ => (q1217ActualWeakAtomPortWitnessSplitting
          (q1218_actual_prefix_splittingData (word.trace old.1)
            (q97ActualFreeSparseSourceData source.molecule.data originalD))).numCases := by
  rw [actualLeafWeakWitnessWord, leaf_program_word_card]
  apply Finset.sum_congr rfl
  intro old _member
  cases same : replacements old with
  | none =>
    simpa only [leafWeakWitnessProgram, same] using old.2.forcedProgram_cases
  | some tally =>
    simpa only [leafWeakWitnessProgram, same] using
      real_program_cases (word.target old.1) ((word.trace old.1).target_isFull input.full)
        (q1218_actual_prefix_splittingData (word.trace old.1)
          (q97ActualFreeSparseSourceData source.molecule.data originalD)) tally

/-- A real retained-atom embedding pays the added witness cases using
original atoms. In particular zero original atoms add no case factor. -/
theorem actual_leaf_weak_witness_word_card_le
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally) :
    Fintype.card (Leaf (actualLeafWeakWitnessWord input word originalD replacements)) ≤
      Fintype.card (Leaf word) * 7 ^ source.molecule.data.incidence.atomCount := by
  rw [actual_leaf_weak_witness_word_card]
  calc
    _ ≤ ∑ _old : Leaf word, 7 ^ source.molecule.data.incidence.atomCount := by
      apply Finset.sum_le_sum
      intro old _member
      cases same : replacements old with
      | none =>
        have positive : 0 < (7 : ℕ) ^ source.molecule.data.incidence.atomCount :=
          Nat.pow_pos (by norm_num)
        change 1 ≤ (7 : ℕ) ^ source.molecule.data.incidence.atomCount
        exact Nat.succ_le_of_lt positive
      | some tally =>
        have wf := (word.trace old.1).target_wellFormed
        have bound := (q1217_actual_weak_atom_port_witness_splitting_measurable_and_numCases
          (word.target old.1).incidence wf.linePathWellFormed wf.parentAcyclic
          wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
          (q1218_actual_prefix_splittingData (word.trace old.1)
            (q97ActualFreeSparseSourceData source.molecule.data originalD))).2.1
        have atomsCard := Fintype.card_le_of_injective (word.trace old.1).retainedAtomEmbedding
          (word.trace old.1).retainedAtomEmbedding.injective
        have atoms : (word.target old.1).incidence.atomCount ≤
            source.molecule.data.incidence.atomCount := by
          simpa only [Identity.card] using atomsCard
        simpa only [same] using bound.trans
          (Nat.pow_le_pow_right (by norm_num : 0 < (7 : ℕ)) atoms)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem leaf_weak_program_readback
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally) (old : Leaf word)
    (oldLegal : old.2.Legal (initialState (word.target old.1)))
    (whole : ∀ tally, replacements old = some tally → tally.start = Finset.univ) :
    ∀ branch : (leafWeakWitnessProgram input word originalD replacements old).Branch,
      branch.Legal (initialState (word.target old.1)) ∧
        (branch.run (initialState (word.target old.1))).molecule =
          match replacements old with
          | none => outputMolecule word old
          | some tally => q1217TallyComponents tally := by
  unfold leafWeakWitnessProgram
  cases same : replacements old with
  | none =>
    intro branch
    rw [Branch.forcedBranch_unique old.2 branch]
    have runSame := old.2.forcedBranch_run (initialState (word.target old.1))
    have moleculeSame := congrArg
      (@OperationTree.State.molecule (word.target old.1).incidence
        (Definition73RealAssociatedVariables d (word.target old.1).incidence)) runSame
    exact ⟨old.2.forcedBranch_legal _ Set.univ Set.univ oldLegal, moleculeSame⟩
  | some tally =>
    intro branch
    have actual := real_program_readback (word.target old.1)
      ((word.trace old.1).target_isFull input.full)
      (q1218_actual_prefix_splittingData (word.trace old.1)
        (q97ActualFreeSparseSourceData source.molecule.data originalD)) tally
      (whole tally same) Set.univ branch
    exact ⟨actual.1, congrArg OperationTree.State.molecule actual.2⟩

/-- All retained and replacement cuts are real legal cuts on the same
prefix target. Their exact output and once-gain ledger are read back. -/
theorem actual_leaf_weak_witness_word_readback
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
    (whole : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
    (leaf : Leaf (actualLeafWeakWitnessWord input word originalD replacements)) :
    let next := actualLeafWeakWitnessWord input word originalD replacements
    let old := actualLeafWeakWitnessOldLeaf input word originalD replacements leaf
    next.target leaf.1 = word.target old.1 ∧
      next.trace leaf.1 = word.trace old.1 ∧
      leaf.2.Legal (initialState (next.target leaf.1)) ∧ GainPaidOnce (epsilon := epsilon) next leaf ∧
      outputMolecule next leaf = match replacements old with
      | none => outputMolecule word old
      | some tally => q1217TallyComponents tally := by
  intro next old
  have actual := leaf_weak_program_readback input word originalD replacements old
    (oldLegal old) (whole old) leaf.2
  exact ⟨rfl, rfl, actual.1, gainPaidOnce_of_legal input next leaf actual.1, actual.2⟩

private theorem leaf_weak_program_raw_cell
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally) (old : Leaf word)
    (tally : (word.target old.1).incidence.proposition1217Tally)
    (replaced : replacements old = some tally) :
    ∀ branch : (leafWeakWitnessProgram input word originalD replacements old).Branch,
      ∃ raw : (q1217ActualWeakAtomPortWitnessProgram
        (q1218_actual_prefix_splittingData (word.trace old.1)
          (q97ActualFreeSparseSourceData source.molecule.data originalD)) tally).Branch,
        Branch.cells branch =
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
            ((word.trace old.1).target_isFull input.full)) ⁻¹' Branch.cells raw := by
  unfold leafWeakWitnessProgram
  rw [replaced]
  intro branch
  exact ⟨real_branch_raw (word.target old.1) ((word.trace old.1).target_isFull input.full)
      (q1218_actual_prefix_splittingData (word.trace old.1)
        (q97ActualFreeSparseSourceData source.molecule.data originalD)) tally branch,
    real_branch_cells (word.target old.1) ((word.trace old.1).target_isFull input.full)
      (q1218_actual_prefix_splittingData (word.trace old.1)
        (q97ActualFreeSparseSourceData source.molecule.data originalD)) tally branch⟩

private theorem inverse_cell_readback {X Y : Type*}
    (chart : X ≃ Y) (realCell : Set X) (rawCell : Set Y)
    (cells : realCell = chart ⁻¹' rawCell) :
    chart.symm ⁻¹' realCell = rawCell := by
  rw [cells]
  ext point
  change chart (chart.symm point) ∈ rawCell ↔ point ∈ rawCell
  rw [chart.apply_symm_apply]

/-- The actual installed cell has exactly the original physical support
intersected with one of the same all-edge fixed-port witness cells. -/
theorem actual_leaf_weak_witness_word_replaced_context
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualLeafWeakWitnessWord input word originalD replacements)) :
    let next := actualLeafWeakWitnessWord input word originalD replacements
    let old := actualLeafWeakWitnessOldLeaf input word originalD replacements leaf
    ∀ (tally : (word.target old.1).incidence.proposition1217Tally)
      (_replaced : replacements old = some tally),
      ∃ raw : (q1217ActualWeakAtomPortWitnessProgram
        (q1218_actual_prefix_splittingData (word.trace old.1)
          (q97ActualFreeSparseSourceData source.molecule.data originalD)) tally).Branch,
        goodnessContext input next leaf =
          {goodnessContext input word old with restriction :=
            (goodnessContext input word old).restriction ∩ Branch.cells raw} := by
  intro next old tally replaced
  obtain ⟨raw, cells⟩ := leaf_weak_program_raw_cell input word originalD replacements old
    tally replaced leaf.2
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d)
    ((word.trace old.1).target_isFull input.full)
  have transported : chart.symm ⁻¹' Branch.cells leaf.2 = Branch.cells raw :=
    inverse_cell_readback chart.toEquiv _ _ cells
  have restriction := leaf_program_word_source_restriction input word
    (leafWeakWitnessProgram input word originalD replacements)
    (leaf_weak_program_certified input word originalD replacements) leaf
  have restriction' : (goodnessContext input next leaf).restriction =
      (goodnessContext input word old).restriction ∩ Branch.cells raw :=
    restriction.trans (congrArg
      (fun cell => (goodnessContext input word old).restriction ∩ cell) transported)
  refine ⟨raw, ?_⟩
  exact congrArg (fun cell =>
    (⟨epsilon, cell, (word.target old.1).links, (word.target old.1).layers⟩ :
      GoodnessContext d (word.target old.1).incidence)) restriction'

private theorem profile_context_actual {M N : LabeledMolecule}
    (gain : InitialGainSet M.data) {d : ℕ}
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d epsilon)
    (trace : ODeletionPrefix M.data N.data)
    (splitting : Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (partMeasurable : ∀ code, MeasurableSet {state | splitting.Part code state})
    (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin splitting.numCases) (branch : (CutStaged.normalize (phases code)).Branch) :
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
    let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting partMeasurable phases code branch
    goodnessContext input word leaf =
      (⟨epsilon, trace.stateTransport ''
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
          (input.support ∩ originalCell input word leaf)), N.data.links, N.data.layers⟩ :
        GoodnessContext d N.data.incidence) := by
  intro word leaf
  change (⟨epsilon,
    definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (trace.target_isFull input.full) ''
        (stageMap trace input.full '' (input.support ∩ originalCell input word leaf)),
    N.data.links, N.data.layers⟩ : GoodnessContext d N.data.incidence) = _
  apply congrArg (fun cell =>
    (⟨epsilon, cell, N.data.links, N.data.layers⟩ : GoodnessContext d N.data.incidence))
  ext point
  constructor
  · rintro ⟨current, ⟨x, member, rfl⟩, read⟩
    refine ⟨definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x,
      ⟨x, member, rfl⟩, ?_⟩
    simpa only [stageMap, MeasurableEquiv.apply_symm_apply] using read
  · rintro ⟨original, ⟨x, member, rfl⟩, read⟩
    refine ⟨stageMap trace input.full x, ⟨x, member, rfl⟩, ?_⟩
    simpa only [stageMap, MeasurableEquiv.apply_symm_apply] using read

private theorem old_good_le_corrected_component
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d) (leaf : Leaf word) :
    (goodnessContext input word leaf).goodCount (outputMolecule word leaf) ≤
      goodComponentCount input word leaf := by
  unfold GoodnessContext.goodCount goodComponentCount
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro index _member good
  simp only [decide_eq_true_eq] at good ⊢
  obtain ⟨X, atX, oldGood⟩ := good
  exact ⟨X, atX, InitialGainGoodness.Component.good_of_old
    (inheritedGain word leaf) (goodnessContext input word leaf) oldGood⟩

/-- Install the real same-T fallback execution on its genuine original
profile cell. The selected output is classified with its actual inherited
gain and has the point-wise weak density bound. No empty-cell payment or
final NineFiftyOne assertion is made here. -/
theorem q97_actual_profile_weak_fallback_installed_count_of_input
    {parameters : MoleculeData.Definition320Parameters} {family : Family} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b : N.data.incidence.Atom, N.data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d originalD.eps)
    (cTwo cThree : ℝ) :
    let Y := proposition1213Y R N.wellFormed.bondOrientation
      (q1213BoundaryLines N sel.boundary) sel.lineSet (some lowerLayer) sel.zetaU
    let V := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD
    ∀ (T : N.data.incidence.proposition1217Tally)
      (_whole : T.start = Finset.univ)
      (_shapes : ∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
      (_singletons : q1215SingletonsOn N.data.incidence T.steps V)
      (partMeasurable : ∀ code : Fin splitting.numCases, MeasurableSet {state | splitting.Part code state})
      (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
      (code : Fin splitting.numCases) (_phaseLeaf : phases code = .leaf),
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
    ∀ branch : (CutStaged.normalize (phases code)).Branch,
    let originalLeaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
      partMeasurable phases code branch
    (∀ x ∈ input.support ∩ originalCell input word originalLeaf,
      q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
        originalD cTwo cThree
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x)) →
    ∀ (replacements : ∀ old : Leaf word, Option (word.target old.1).incidence.proposition1217Tally)
      (_wholeReplacements : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
      (leaf : Leaf (actualLeafWeakWitnessWord input word originalD replacements))
      (_sameOld : actualLeafWeakWitnessOldLeaf input word originalD replacements leaf = originalLeaf)
      (_replaced : replacements originalLeaf = some T),
    let next := actualLeafWeakWitnessWord input word originalD replacements
    let ctx := goodnessContext input next leaf
    leaf.2.Legal (initialState (next.target leaf.1)) ∧
      GainPaidOnce (epsilon := originalD.eps) next leaf ∧
      outputMolecule next leaf = q1217TallyComponents T ∧ Classified input next leaf ∧
      badCount next leaf = T.fourCount + GoodnessContext.emptyEndCount N.data.incidence ∧
      (∀ point ∈ ctx.restriction,
        N.data.incidence.definition1216WeakDegeneracyCount
          (q1217PhysicalStateData (q1218_actual_prefix_splittingData trace
            (q97ActualFreeSparseSourceData M.data originalD)) point) V ≤
              2 * goodComponentCount input next leaf) ∧
      (∀ point ∈ ctx.restriction,
        cTwo⁻¹ * (lower.rhoThird : ℝ) ≤ 2 * (goodComponentCount input next leaf : ℝ)) := by
  intro Y V A splitting T whole shapes singletons partMeasurable phases code phaseLeaf word branch originalLeaf
    dominance replacements wholeReplacements leaf sameOld replaced next ctx
  have oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)) := by
    rintro ⟨first, second⟩
    cases first with
    | split other rest =>
      cases rest
      have legal := actual_cut_staged_initial_legal N.data N.wellFormed d (phases other)
        (CutStaged.ofBranch (phases other) second)
      rw [CutStaged.toBranch_ofBranch] at legal
      exact legal
  have actual := actual_leaf_weak_witness_word_readback input word originalD replacements
    oldLegal wholeReplacements leaf
  have output : outputMolecule next leaf = q1217TallyComponents T := by
    have output := actual.2.2.2.2
    rw [sameOld, replaced] at output
    exact output
  obtain ⟨raw, context⟩ := actual_leaf_weak_witness_word_replaced_context input word originalD
    replacements leaf T (by rw [sameOld]; exact replaced)
  rw [sameOld, profile_context_actual gain input trace splitting partMeasurable phases code branch] at context
  have packet := q97_actual_profile_weak_fallback_same_tally_cell_count_of_input M N gain trace R empty
    ordered sel lower lowerLayer selected regular noTwo full d originalD input cTwo cThree
    T whole shapes singletons partMeasurable phases code phaseLeaf branch dominance
  have rawPacket := packet.2.2.2.2 raw
  have classification : Classified input next leaf := by
    change ∀ (i : ℕ) (X : N.data.incidence.CutComponent),
      (outputMolecule next leaf)[i]? = some X →
        InitialGainGoodness.Component.IsGood (data := N.data) (inheritedGain next leaf) ctx
          ((outputMolecule next leaf).take i) X ∨
        InitialGainGoodness.Component.IsNormal (data := N.data) (inheritedGain next leaf) ctx
          ((outputMolecule next leaf).take i) X ∨
        GoodnessContext.IsBad (M := N.data.incidence) X
    intro i X atX
    rw [output] at atX ⊢
    have rawClass : GoodnessContext.OnlyGoodNormalBad (M := N.data.incidence) ctx
        (q1217TallyComponents T) := by
      dsimp only [ctx, next]
      rw [context]
      exact rawPacket.2.2.1
    rcases rawClass i X atX with good | normal | bad
    · exact Or.inl (InitialGainGoodness.Component.good_of_old (data := N.data)
        (inheritedGain next leaf) ctx good)
    · have actualNormal := InitialGainGoodness.Component.old_normal_good_or_normal (data := N.data)
        (inheritedGain next leaf) ctx normal
      exact actualNormal.elim Or.inl (fun normal => Or.inr (Or.inl normal))
    · exact Or.inr (Or.inr bad)
  have corrected := old_good_le_corrected_component input next leaf
  rw [output, context] at corrected
  have four := q1217_actual_tally_context_four_count N.wellFormed.linePathWellFormed
    N.wellFormed.parentAcyclic regular T
  have bad : badCount next leaf = T.fourCount + GoodnessContext.emptyEndCount N.data.incidence := by
    change GoodnessContext.fourCount (M := N.data.incidence) (outputMolecule next leaf) +
      GoodnessContext.emptyEndCount N.data.incidence = _
    rw [output, four]
  refine ⟨actual.2.2.1, actual.2.2.2.1, output, classification, bad, ?_, ?_⟩
  · intro point pointMember
    dsimp only [ctx, next] at pointMember
    rw [context] at pointMember
    exact (rawPacket.2.2.2.1 point pointMember).trans (Nat.mul_le_mul_left 2 corrected)
  · intro point pointMember
    dsimp only [ctx, next] at pointMember
    rw [context] at pointMember
    exact (rawPacket.2.2.2.2 point pointMember).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr corrected) (by norm_num : (0 : ℝ) ≤ 2))

/-- Legacy error-family entry projects the same installed count once. -/
theorem q97_actual_profile_weak_fallback_installed_count
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b : N.data.incidence.Atom, N.data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d originalD.eps)
    (cTwo cThree : ℝ) :
    let Y := proposition1213Y R N.wellFormed.bondOrientation
      (q1213BoundaryLines N sel.boundary) sel.lineSet (some lowerLayer) sel.zetaU
    let V := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD
    ∀ (T : N.data.incidence.proposition1217Tally)
      (_whole : T.start = Finset.univ)
      (_shapes : ∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
      (_singletons : q1215SingletonsOn N.data.incidence T.steps V)
      (partMeasurable : ∀ code : Fin splitting.numCases, MeasurableSet {state | splitting.Part code state})
      (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
      (code : Fin splitting.numCases) (_phaseLeaf : phases code = .leaf),
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
    ∀ branch : (CutStaged.normalize (phases code)).Branch,
    let originalLeaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
      partMeasurable phases code branch
    (∀ x ∈ input.support ∩ originalCell input word originalLeaf,
      q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
        originalD cTwo cThree
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x)) →
    ∀ (replacements : ∀ old : Leaf word, Option (word.target old.1).incidence.proposition1217Tally)
      (_wholeReplacements : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
      (leaf : Leaf (actualLeafWeakWitnessWord input word originalD replacements))
      (_sameOld : actualLeafWeakWitnessOldLeaf input word originalD replacements leaf = originalLeaf)
      (_replaced : replacements originalLeaf = some T),
    let next := actualLeafWeakWitnessWord input word originalD replacements
    let ctx := goodnessContext input next leaf
    leaf.2.Legal (initialState (next.target leaf.1)) ∧
      GainPaidOnce (epsilon := originalD.eps) next leaf ∧
      outputMolecule next leaf = q1217TallyComponents T ∧ Classified input next leaf ∧
      badCount next leaf = T.fourCount + GoodnessContext.emptyEndCount N.data.incidence ∧
      (∀ point ∈ ctx.restriction,
        N.data.incidence.definition1216WeakDegeneracyCount
          (q1217PhysicalStateData (q1218_actual_prefix_splittingData trace
            (q97ActualFreeSparseSourceData M.data originalD)) point) V ≤
              2 * goodComponentCount input next leaf) ∧
      (∀ point ∈ ctx.restriction,
        cTwo⁻¹ * (lower.rhoThird : ℝ) ≤ 2 * (goodComponentCount input next leaf : ℝ)) := by
  exact (fun (_legacyLowest : M.data.layers.bounds.ellLo = 1) =>
    q97_actual_profile_weak_fallback_installed_count_of_input M N gain trace R empty ordered
      sel lower lowerLayer selected regular noTwo full d originalD input cTwo cThree) member.1.1

end Proposition97Qualified
end
end Boltzmann.HardSphere
