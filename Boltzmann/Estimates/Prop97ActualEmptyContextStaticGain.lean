module

public import Boltzmann.Estimates.Prop97ActualStaticZeroSeedCleanup
public import Boltzmann.Estimates.Prop1217ActualWitnessPorts
public import Boltzmann.Estimates.Prop1217ActualTallyOperation
public import Boltzmann.Molecule.Cutting.Definition94Toy
public import Boltzmann.Molecule.Cutting.Prop1218LowerGoodThirtyThreeB
public import Boltzmann.Molecule.Cutting.Prop124
public import Boltzmann.Estimates.Prop97QualifiedInterface

/-!
# Actual empty-context credit for the same static tally

An empty restriction supplies no physical weak witness. The actual raw
33 pieces nevertheless have the fixed and end ports required by Definition
9.4. Prove these ports first, then use the genuinely empty restriction for
the universal geometry. The same D-free static tally is selected before
any context and all its raw 33 positions inject into actual good indices.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem static_highest_c_top_end {M : RawIncidence}
    (path : M.LinePathWellFormed) {S A : Finset M.Atom} {a : M.Atom}
    (highest : M.IsHighestIn A a) (kind : M.atomKind a = .C)
    {p : M.Port} (owner : M.portAtom p = a) (side : M.portSide p = .top) :
    M.PieceEndAt S A a p := by
  refine ⟨owner, ?_⟩
  have notSeen : ∀ b ∈ A, ¬ M.SeesAtom p b := by
    intro b member sees
    have parent := M.ovParent_of_seesAtom_top side sees
    rw [owner] at parent
    exact highest.2 b member (M.precedes_of_ovParent path parent)
  by_cases intact : M.SegmentIntact S (M.portEdge p)
  · by_cases inside : M.SegmentIntact A (M.portEdge p)
    · rw [M.piecePortForm_of_inside intact inside]
      intro bond
      let edge : M.BondEdge := ⟨M.portEdge p, bond⟩
      have ends := path.bondOrientation.parentVia_endpoints edge
      have member : path.bondOrientation.parentAtom edge ∈ A := by
        obtain ⟨q, qOwner, _, qEdge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp ends.2.1
        apply inside
        exact (M.mem_segmentAtoms _ _).mpr
          ⟨q, qOwner, qEdge ▸ M.sameMaximalOvSegment_refl _⟩
      exact notSeen _ member
        (Or.inr ⟨side, M.portEdge p, ends.2.1, Relation.ReflTransGen.refl⟩)
    · rw [M.piecePortForm_eq_free intact inside (by
        rintro ⟨b, member, _, sees⟩
        exact notSeen b member sees)]
      exact EdgeForm.noConfusion
  · rw [M.piecePortForm_of_broken intact,
      M.portForm_of_broken_cAtom intact (owner ▸ kind)]
    exact EdgeForm.noConfusion

/-- Every real raw 33 piece is good on the actual empty restriction.
The fixed/end ports are derived from the raw piece and source geometry;
no physical datum, point, weak exclusion or witness-success premise enters. -/
theorem q97_actual_empty_context_thirtyThree_good
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {d : ℕ} (ctx : GoodnessContext d data.incidence) (blank : ctx.restriction = ∅)
    (earlier : data.incidence.CutMolecule) (S A : Finset data.incidence.Atom)
    (shape : data.incidence.PieceIsThirtyThree S A) :
    ctx.IsGood earlier ((CutComponent.remainderOf data.incidence S).piece A) := by
  let M := data.incidence
  obtain ⟨m, n, different, carrier, _bond, mDegree, nDegree⟩ := shape
  have hm : m ∈ A := by rw [carrier]; simp
  have hn : n ∈ A := by rw [carrier]; simp
  by_cases isA : M.PieceIsThirtyThreeA S A
  · obtain ⟨p, first⟩ := M.exists_pieceFixedEndAt_of_pieceDegree_eq_three
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts mDegree
    obtain ⟨q, second⟩ := M.exists_pieceFixedEndAt_of_pieceDegree_eq_three
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts nDegree
    have firstPort := q1217_actual_witness_fixed_port wf.linePathWellFormed
      wf.parentAcyclic regular S A hm first
    have secondPort := q1217_actual_witness_fixed_port wf.linePathWellFormed
      wf.parentAcyclic regular S A hn second
    refine Or.inr (Or.inl ⟨(CutComponent.piece_remainderOf_isThirtyThreeA_iff M
      wf.linePathWellFormed wf.parentAcyclic regular S A).mpr isA,
      m, n, different, carrier, p, q, firstPort.1, firstPort.2,
      secondPort.1, secondPort.2, Or.inl ?_⟩)
    simp [GoodnessContext.PositionsFar, blank]
  · have rawB : M.PieceIsThirtyThreeB S A :=
      ⟨⟨m, n, different, carrier, _bond, mDegree, nDegree⟩, isA⟩
    have kinds := p1218_thirtyThreeB_atoms_C wf.linePathWellFormed
      wf.parentAcyclic regular noTwo rawB
    obtain ⟨a, highest⟩ := M.exists_isHighestIn wf.parentAcyclic ⟨m, hm⟩
    obtain ⟨p, q, distinct, ports⟩ := Finset.card_eq_two.mp
      (M.card_topPortsAt wf.atomsHaveTwoTopPorts a)
    have hp := (M.mem_topPortsAt a p).mp (by rw [ports]; simp)
    have hq := (M.mem_topPortsAt a q).mp (by rw [ports]; simp)
    have edges : M.portEdge p ≠ M.portEdge q := fun equal =>
      distinct (M.eq_of_portEdge_eq_of_portSide_eq wf.linePathWellFormed
        equal (hp.2.trans hq.2.symm))
    have first := static_highest_c_top_end wf.linePathWellFormed (S := S) highest
      (kinds a highest.1) hp.1 hp.2
    have second := static_highest_c_top_end wf.linePathWellFormed (S := S) highest
      (kinds a highest.1) hq.1 hq.2
    have pair := q1217_actual_witness_end_pair wf.linePathWellFormed wf.parentAcyclic
      regular S A highest.1 first second edges (by
        intro isO
        have isC := kinds a highest.1
        rw [isC] at isO
        exact AtomKind.noConfusion isO)
    refine Or.inr (Or.inr (Or.inl ⟨(CutComponent.piece_remainderOf_isThirtyThreeB_iff M
      wf.linePathWellFormed wf.parentAcyclic regular S A).mpr rawB,
      m, n, different, carrier, kinds m hm, kinds n hn,
      ⟨a, highest.1, p, q, pair, ?_⟩, ?_⟩))
    · simp [GoodnessContext.VelocitiesFar, blank]
    · simp [GoodnessContext.TimesFar, blank]

/-- Literal raw 33 positions of this same tally inject into its actual
Definition 9.4 good indices on the empty context. Earlier history is kept. -/
theorem q97_actual_empty_context_tally_thirtyThree_credit
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally)
    {d : ℕ} (ctx : GoodnessContext d data.incidence) (blank : ctx.restriction = ∅) :
    T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
      ctx.goodCount (q1217TallyComponents T) := by
  let selected := T.steps.filter fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2)
  have inSteps (sa : selected.toFinset) : sa.val ∈ T.steps :=
    (List.mem_filter.mp (List.mem_toFinset.mp sa.property)).1
  have raw (sa : selected.toFinset) : data.incidence.PieceIsThirtyThree sa.val.1 sa.val.2 :=
    of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp sa.property)).2
  have hasIndex (sa : selected.toFinset) :
      ∃ i : ℕ, i < T.steps.length ∧ T.steps[i]? = some sa.val := by
    obtain ⟨i, bound, value⟩ := List.mem_iff_getElem.mp (inSteps sa)
    exact ⟨i, bound, by rw [List.getElem?_eq_getElem bound, value]⟩
  choose position positionBound positionAt using hasIndex
  let indices := (List.range (q1217TallyComponents T).length).filter fun i =>
    decide (∃ X, (q1217TallyComponents T)[i]? = some X ∧
      ctx.IsGood ((q1217TallyComponents T).take i) X)
  have inIndices (sa : selected.toFinset) : position sa ∈ indices.toFinset := by
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr ?_, ?_⟩
    · simpa only [q1217TallyComponents, List.length_map] using positionBound sa
    · simp only [decide_eq_true_eq]
      refine ⟨(CutComponent.remainderOf data.incidence sa.val.1).piece sa.val.2, ?_,
        q97_actual_empty_context_thirtyThree_good data wf regular noTwo ctx blank
          ((q1217TallyComponents T).take (position sa)) sa.val.1 sa.val.2 (raw sa)⟩
      rw [q1217TallyComponents, List.getElem?_map, positionAt sa]
      rfl
  let embedding : selected.toFinset → indices.toFinset :=
    fun sa => ⟨position sa, inIndices sa⟩
  have injective : Function.Injective embedding := by
    intro first second same
    have positions : position first = position second := congrArg Subtype.val same
    have firstAt := positionAt first
    rw [positions] at firstAt
    exact Subtype.ext (Option.some.inj (firstAt.symm.trans (positionAt second)))
  have bound := Fintype.card_le_of_injective embedding injective
  have cards : selected.toFinset.card ≤ indices.toFinset.card := by
    simpa only [Fintype.card_coe] using bound
  rw [List.toFinset_card_of_nodup (T.steps_nodup.filter _),
    List.toFinset_card_of_nodup (List.nodup_range.filter _)] at cards
  exact (List.countP_eq_length_filter (l := T.steps)).trans_le cards

/-- Select the genuine static complete tally once before all empty physical
contexts. Its real raw gain becomes actual good credit using the derived
ports, and it executes legally as the same one-case cutting sequence. -/
theorem q97_actual_static_complete_empty_context_gain
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    (whole : U.state = Finset.univ) (rho d : ℕ) (cTwo : ℝ) :
    let cThree := cTwo ^ (100 : ℕ)
    let cFour := cThree ^ (100 : ℕ)
    let cFive := cFour ^ (100 : ℕ)
    data.incidence.proposition1217ReductionTwo hbond U (rho : ℝ) cFive →
    max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo →
    ∃ T : data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.fortyFourCount = 0 ∧
      (∀ ctx : GoodnessContext d data.incidence, ctx.restriction = ∅ →
        cFour⁻¹ * (rho : ℝ) ≤ proposition1217Gain d
          (ctx.goodCount (q1217TallyComponents T)) T.fourCount) ∧
      ∀ (W : Type) (restriction : Set W),
        let tree := OperationTree.ofCuts data.incidence W (T.steps.map Prod.snd) 0
        let branch := OperationTree.branchOfCuts data.incidence W (T.steps.map Prod.snd) 0
        let state : OperationTree.State data.incidence W :=
          ⟨CutMolecule.optional (CutComponent.remainderOf data.incidence Finset.univ), restriction⟩
        tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
          branch.run state = ⟨q1217TallyComponents T, restriction⟩ := by
  intro cThree cFour cFive reduction large
  obtain ⟨T, start, no44, rawGain⟩ := q97_actual_static_complete_raw_gain
    data wf regular noTwo U whole rho d cTwo reduction large
  refine ⟨T, start, no44, ?_, ?_⟩
  · intro ctx blank
    have credit := q97_actual_empty_context_tally_thirtyThree_credit data wf regular noTwo T ctx blank
    have weighted := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr credit)
      (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
    exact rawGain.trans (sub_le_sub_right weighted _)
  · intro W restriction
    simpa only [start] using q1217_actual_tally_operation W T restriction

/-- The already selected common powers and combination certificate pay
the static C4 scale. No new constants, final budget or execution is chosen. -/
theorem q97_actual_selected_common_empty_late_payment
    (d : ℕ) (cTwo cThree cFour cEight : ℝ) (K : LayerSelectionConstants)
    (constants : Proposition97Qualified.CombinationConstants)
    (twoLarge : 2 ≤ cTwo)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (eightTwo : 2 ≤ cEight) (fiveEight : K.cFive ≤ cEight)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (largeRootGain : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen) :
    36 * cEight * cFour ≤ constants.cThirteen := by
  have twoOne : 1 ≤ cTwo := (by norm_num : (1 : ℝ) ≤ 2).trans twoLarge
  have threeOne : 1 ≤ cThree := by
    rw [threePower]
    exact one_le_pow₀ twoOne
  have fourOne : 1 ≤ cFour := by
    rw [fourPower]
    exact one_le_pow₀ threeOne
  have fourFive : cFour ≤ K.cFive := by
    rw [fivePower]
    exact le_self_pow₀ fourOne (by norm_num : (100 : ℕ) ≠ 0)
  have fourEight : cFour ≤ cEight := fourFive.trans fiveEight
  have eightOne : 1 ≤ cEight := (by norm_num : (1 : ℝ) ≤ 2).trans eightTwo
  have eightNonnegative : 0 ≤ cEight := zero_le_one.trans eightOne
  have squareTwelve : cEight ^ 2 ≤ K.cTwelve := by
    rw [twelvePower]
    calc
      cEight ^ 2 ≤ cEight ^ 100 := pow_le_pow_right₀ eightOne (by norm_num : 2 ≤ 100)
      _ ≤ (cEight ^ 100) ^ 100 :=
        le_self_pow₀ (one_le_pow₀ eightOne) (by norm_num : (100 : ℕ) ≠ 0)
      _ ≤ ((cEight ^ 100) ^ 100) ^ 100 :=
        le_self_pow₀ (one_le_pow₀ (one_le_pow₀ eightOne)) (by norm_num : (100 : ℕ) ≠ 0)
      _ ≤ (((cEight ^ 100) ^ 100) ^ 100) ^ 100 :=
        le_self_pow₀ (one_le_pow₀ (one_le_pow₀ (one_le_pow₀ eightOne)))
          (by norm_num : (100 : ℕ) ≠ 0)
  have twelvePayment : 9 * cEight ^ 2 ≤ constants.cTwelve :=
    (mul_le_mul_of_nonneg_left squareTwelve (by norm_num : (0 : ℝ) ≤ 9)).trans rootConstants
  have powerOne : 1 ≤ (3 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
  calc
    36 * cEight * cFour ≤ 36 * cEight * cEight :=
      mul_le_mul_of_nonneg_left fourEight (mul_nonneg (by norm_num) eightNonnegative)
    _ = 36 * cEight ^ 2 := by ring
    _ ≤ 306 * cEight ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num : (36 : ℝ) ≤ 306) (sq_nonneg cEight)
    _ = 34 * (9 * cEight ^ 2) := by ring
    _ ≤ 34 * constants.cTwelve :=
      mul_le_mul_of_nonneg_left twelvePayment (by norm_num : (0 : ℝ) ≤ 34)
    _ ≤ 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve := by
      have scaled := mul_le_mul_of_nonneg_left powerOne (by norm_num : (0 : ℝ) ≤ 34)
      simpa only [mul_one] using mul_le_mul_of_nonneg_right scaled constants.cTwelve_pos.le
    _ ≤ constants.cThirteen := largeRootGain

end
end Boltzmann.HardSphere
