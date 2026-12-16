module

public import Boltzmann.Molecule.Section14FirstPairWitness
public import Boltzmann.Molecule.Section14NativeContactCases
public import Boltzmann.Molecule.Section14GoodCountRestriction
public import Boltzmann.Molecule.Section14ClusterGoodTree
public import Boltzmann.Molecule.Section14RootBoundaryFiniteCoordinates
public import Boltzmann.Molecule.Section14FixedTopPeelCertificate

/-!
# The generic Section 14.3 gain package (shared by nodes B5 and B6b)

Locked arXiv:2408.07818v3, Section 14.3 Points 4--5 and (14.30) (printed
pp. 175--177), Definition 9.4(3)(a)--(b), Proposition 12.2(3)--(4),
Proposition 10.4(2).

The per-class (14.28) bound of a single-root molecule needs, on its Point 4
regularized molecule, a complete elementary cutting with DISJOINT gain blocks,
one near/far gain per block:

* `I` indexes the gain blocks. Choice 2 for a corrected `T` molecule takes
  the cyclic clusters (node B5); the root-first DOWN run of a `rho = 1`
  molecule (a `T^err` class with a `rho = 0` source) takes one block (B6b).
* Each gain block carries two earlier free references, on distinct maximal
  ov-segments, and its first `{33A}` pair whose two fixed ends agree IN PHASE
  with the two reference ends on the analytic support
  (`Section14FirstPairPhaseWitness`).
* Near case (side `0`): a reference creator `{3}` is good by (9.46); far case
  (side `1`): the `{33A}` pair is good by (9.47).

The phase form is needed for the root-first run: a `{33A}` fixed end can be the
Point 4 initial fixed copy, whose reference is the root piece; they agree only
through the original regular contact phases along the split ov-segment, not
through a common maximal ov-segment of the regularized incidence (see
`Section14RootSegment.incidence_first_pair_references`). The segment form of the
Choice 2 chain converts (`Section14FirstPairWitness.toPhase`).

## Contents

* `RawIncidence.Section14FirstPairPhaseWitness` and the conversion
  `Section14FirstPairWitness.toPhase`.
* `RawIncidence.section14_first_pair_phase_far_good`: the far case makes the
  recorded pair a good `{33A}`, from the phase form.
* `Section14GainPackage data epsilon support I`: the package.
* `Section14GainPackage.caseRegion`, `Section14GainPackage.goodCount_le`: on
  any subset of a branch region, the whole recorded tally has at least `|I|`
  good pieces.
* `Section14GainPackage.section14_cases`: for the Section 14 root segment of a
  single-root molecule, every measurable test splits into the `2^|I|` near/far
  branch tests with exact integral identity at EVERY fixed root tuple, each
  branch keeping the `|I|` good pieces.

Terminal shapes and order of the cut spine of the tally are derived in
`Boltzmann.Estimates.Section14GainPackageTerminals` (the spine lives in
`Estimates`). No estimate is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

/-- **The phase form of the first-pair witness.** The SAME recorded first
`{33A}` pair and its literal fixed ports as `Section14FirstPairWitness`; each
fixed end agrees in phase with its reference end on the analytic support,
instead of lying on the same maximal ov-segment. -/
structure Section14FirstPairPhaseWitness (M : RawIncidence)
    (steps : List (Finset M.Atom × Finset M.Atom)) (first second : M.Port)
    {d : ℕ} (support : Set (Definition94Variables d M)) where
  before : List (Finset M.Atom × Finset M.Atom)
  remaining : Finset M.Atom
  firstAtom : M.Atom
  secondAtom : M.Atom
  after : List (Finset M.Atom × Finset M.Atom)
  record : steps = before ++ (remaining, {firstAtom, secondAtom}) :: after
  different : firstAtom ≠ secondAtom
  shape : M.PieceIsThirtyThreeA remaining {firstAtom, secondAtom}
  firstFixed : M.Port
  secondFixed : M.Port
  firstOwner : M.portAtom firstFixed = firstAtom
  secondOwner : M.portAtom secondFixed = secondAtom
  firstForm : M.portForm remaining firstFixed = .nonemptyEnd .fixed
  secondForm : M.portForm remaining secondFixed = .nonemptyEnd .fixed
  firstPhase : ∀ z ∈ support, z.1 (M.portEdge firstFixed) = z.1 (M.portEdge first)
  secondPhase : ∀ z ∈ support, z.1 (M.portEdge secondFixed) = z.1 (M.portEdge second)

/-- A same-segment witness is a phase witness on every support of regular
contact states. -/
def Section14FirstPairWitness.toPhase {M : RawIncidence}
    {steps : List (Finset M.Atom × Finset M.Atom)} {first second : M.Port}
    (pair : Section14FirstPairWitness M steps first second) (path : M.LinePathWellFormed)
    {d : ℕ} (epsilon : ℝ) (original : M.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d M))
    (contacts : ∀ z ∈ support, ∀ atom, z ∈ (original atom).definition73RegularContactStateSet epsilon) :
    Section14FirstPairPhaseWitness M steps first second support where
  before := pair.before
  remaining := pair.remaining
  firstAtom := pair.firstAtom
  secondAtom := pair.secondAtom
  after := pair.after
  record := pair.record
  different := pair.different
  shape := pair.shape
  firstFixed := pair.firstFixed
  secondFixed := pair.secondFixed
  firstOwner := pair.firstOwner
  secondOwner := pair.secondOwner
  firstForm := pair.firstForm
  secondForm := pair.secondForm
  firstPhase z member := path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    original epsilon z (contacts z member) pair.firstSegment
  secondPhase z member := path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    original epsilon z (contacts z member) pair.secondSegment

/-- The far reference case makes the SAME recorded pair a good `{33A}` in
Definition 9.4(3)(b), on any restriction inside the phase support. -/
theorem section14_first_pair_phase_far_good
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular)
    {steps : List (Finset M.Atom × Finset M.Atom)} {first second : M.Port}
    {d : ℕ} {support : Set (Definition94Variables d M)}
    (pair : Section14FirstPairPhaseWitness M steps first second support)
    (epsilon : ℝ) (restriction : Set (Definition94Variables d M)) (inside : restriction ⊆ support)
    (far : ∀ z ∈ restriction,
      z ∈ nearFarCases d M epsilon (M.portEdge first) (M.portEdge second) 1)
    (links : InitialLinkData M) (layers : LayerData M) :
    (GoodnessContext.mk epsilon restriction links layers).IsGoodThirtyThreeA
      ((CutComponent.remainderOf M pair.remaining).piece {pair.firstAtom, pair.secondAtom}) := by
  have kept (port : M.Port) (member : M.portAtom port ∈ ({pair.firstAtom, pair.secondAtom} : Finset M.Atom))
      (fixed : M.portForm pair.remaining port = .nonemptyEnd .fixed) :
      ((CutComponent.remainderOf M pair.remaining).piece {pair.firstAtom, pair.secondAtom}).IsFixedPort port := by
    refine ⟨member, ?_⟩
    rw [CutComponent.piece_remainderOf_portForm M path acyclic regular _ _ member]
    have fixedPiece : port ∈ M.fixedPiecePortsAt pair.remaining {pair.firstAtom, pair.secondAtom}
        (M.portAtom port) := by
      rw [M.fixedPiecePortsAt_eq path regular member]
      exact (M.mem_fixedPortsIn _ _ _).mpr ⟨rfl, fixed⟩
    exact ((M.mem_fixedPiecePortsAt _ _ _ _).mp fixedPiece).2
  refine ⟨(CutComponent.piece_remainderOf_isThirtyThreeA_iff M path acyclic regular _ _).mpr pair.shape,
    pair.firstAtom, pair.secondAtom, pair.different, rfl, pair.firstFixed, pair.secondFixed,
    kept _ (by rw [pair.firstOwner]; simp) pair.firstForm, pair.firstOwner,
    kept _ (by rw [pair.secondOwner]; simp) pair.secondForm, pair.secondOwner, Or.inl ?_⟩
  intro z member
  have apart := far z member
  change nearThreshold d epsilon < dist (z.1 (M.portEdge first)).1 (z.1 (M.portEdge second)).1 at apart
  change nearThreshold d epsilon ≤ dist (z.1 (M.portEdge pair.firstFixed)).1
    (z.1 (M.portEdge pair.secondFixed)).1
  rw [pair.firstPhase z (inside member), pair.secondPhase z (inside member)]
  exact le_of_lt apart

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule
open Classical MeasureTheory RawIncidence RetainedFixedTopDisintegration
open scoped ENNReal
noncomputable section

/-- **The generic Section 14.3 gain package** on a molecule `data` (in use:
the Point 4 regularized molecule of a single-root input), for the radius
`epsilon` and the analytic support `support` (in use: the copied original
regular-contact states). It records

* a complete elementary cutting `tally`, the concatenation of `blockCount`
  runs `blocks`, with no `{4}` and only `{2}`, `{3}`, `{33A}` pieces;
* the gain blocks `index : I ↪ Fin blockCount`, each with two earlier free
  references `first i`, `second i` on distinct maximal ov-segments and its
  first `{33A}` pair `pairs i` in phase form on `support`;
* in each gain block and each near/far side, a good piece on the side's part
  of `support` (Definition 9.4, with the links and layers of `data`);
* the fixed-top peel certificate of every recorded step
  (`Section14FixedTopPeelStep`, node B4), in step order, a pair as first then
  second, consumed by the sided-spine composition of the tally. -/
structure Section14GainPackage (data : MoleculeData) {d : ℕ} (epsilon : ℝ)
    (support : Set (Definition94Variables d data.incidence)) (I : Type) [Fintype I] where
  blockCount : ℕ
  blocks : Fin blockCount → data.incidence.proposition1217Run
  tally : data.incidence.proposition1217Tally
  start : tally.start = Finset.univ
  record : tally.steps = (List.ofFn fun i => (blocks i).steps).flatten
  index : I ↪ Fin blockCount
  first : (i : I) → Section14FreeReference data.incidence (blocks (index i)).steps
  second : (i : I) → Section14FreeReference data.incidence (blocks (index i)).steps
  notSame : ∀ i, ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge (first i).port)
    (data.incidence.portEdge (second i).port)
  pairs : (i : I) → Section14FirstPairPhaseWitness data.incidence (blocks (index i)).steps
    (first i).port (second i).port support
  four : tally.fourCount = 0
  shapes : ∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
    data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2
  good : ∀ (i : I) (side : Fin 2),
    1 ≤ (GoodnessContext.mk epsilon
      (support ∩ nearFarCases d data.incidence epsilon (data.incidence.portEdge (first i).port)
        (data.incidence.portEdge (second i).port) side) data.links data.layers).goodCount
      (data.incidence.section14RecordedPieces (blocks (index i)).steps)
  peel : ∀ entry ∈ tally.steps, data.incidence.Section14FixedTopPeelStep entry.1 entry.2

namespace Section14GainPackage

variable {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
  {support : Set (Definition94Variables d data.incidence)} {I : Type} [Fintype I]
  (pkg : Section14GainPackage data epsilon support I)

/-- The edge pair whose positions decide the near/far side of gain block `i`. -/
def referencePair (i : I) : data.incidence.Edge × data.incidence.Edge :=
  (data.incidence.portEdge (pkg.first i).port, data.incidence.portEdge (pkg.second i).port)

/-- The part of the support in the near/far branch `branch`. -/
def caseRegion (branch : I → Fin 2) : Set (Definition94Variables d data.incidence) :=
  support ∩ {z | ∀ i, z ∈ nearFarCases d data.incidence epsilon
    (pkg.referencePair i).1 (pkg.referencePair i).2 (branch i)}

/-- The recorded pieces of the tally are the concatenated recorded pieces of
the blocks. -/
theorem recordedPieces_tally :
    data.incidence.section14RecordedPieces pkg.tally.steps =
      (List.ofFn fun i => data.incidence.section14RecordedPieces (pkg.blocks i).steps).flatten := by
  rw [pkg.record]
  simp only [section14RecordedPieces, List.map_flatten, List.map_ofFn]
  rfl

/-- **(14.30) on a branch:** on any restriction inside a branch region, the
whole recorded tally has at least `|I|` good pieces. -/
theorem goodCount_le (branch : I → Fin 2) (restriction : Set (Definition94Variables d data.incidence))
    (inside : restriction ⊆ pkg.caseRegion branch) :
    Fintype.card I ≤ (GoodnessContext.mk epsilon restriction data.links data.layers).goodCount
      (data.incidence.section14RecordedPieces pkg.tally.steps) := by
  let ctx : GoodnessContext d data.incidence := ⟨epsilon, restriction, data.links, data.layers⟩
  have each (i : I) : 1 ≤ ctx.goodCount
      (data.incidence.section14RecordedPieces (pkg.blocks (pkg.index i)).steps) := by
    apply (pkg.good i (branch i)).trans
    apply section14_goodCount_restrict
    intro z member
    exact ⟨(inside member).1, (inside member).2 i⟩
  have count := section14_goodCount_indexed ctx
    (fun j => data.incidence.section14RecordedPieces (pkg.blocks j).steps) pkg.index each
  rwa [pkg.recordedPieces_tally]

end Section14GainPackage

/-! ## The Section 14 root-segment case decomposition -/

namespace Section14GainPackage

/-- **The near/far branch tests of a gain package.** For the Section 14 root
segment of a single-root molecule and a package on its regularized molecule
over the copied regular-contact support, every measurable test splits into
`2^|I|` branch tests: each is measurable, below the test, supported in its
branch region, keeps the `|I|` good pieces on its own support, and their
integrals against the regularized retained kernel sum EXACTLY to the test's at
EVERY fixed root tuple. -/
theorem section14_cases (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {I : Type} [Fintype I] :
    let data := M.section14RegularizedData uniqueRoot connected hasAtom noLinks
    let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
    let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
      (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∀ (pkg : Section14GainPackage data epsilon support I)
      (schedule : boundary.data.incidence.Definition73AtomLinearization)
      (input : Definition94Variables d data.incidence → ℝ≥0∞), Measurable input →
    ∃ qCase : (I → Fin 2) → Definition94Variables d data.incidence → ℝ≥0∞,
      (∀ branch, Measurable (qCase branch)) ∧
      (∀ branch state, qCase branch state ≤ input state) ∧
      (∀ branch state, qCase branch state ≠ 0 → state ∈ pkg.caseRegion branch) ∧
      (∀ branch, Fintype.card I ≤
        (GoodnessContext.mk epsilon (Function.support (qCase branch)) data.links data.layers).goodCount
          (data.incidence.section14RecordedPieces pkg.tally.steps)) ∧
      ∀ fixed : FixedTopPhase d boundary.data.incidence,
        (∫⁻ state, input state ∂retainedFixedTopKernel
          (Section14RootSegment.schedule root schedule)
          (Section14RootSegment.incidence_linePathWellFormed root boundary.wellFormed.linePathWellFormed
            boundary.wellFormed.parentAcyclic) (Section14RootSegment.presentations root original)
          epsilon (fun _ => fixed root)) =
        ∑ branch : I → Fin 2,
          ∫⁻ state, qCase branch state ∂retainedFixedTopKernel
            (Section14RootSegment.schedule root schedule)
            (Section14RootSegment.incidence_linePathWellFormed root boundary.wellFormed.linePathWellFormed
              boundary.wellFormed.parentAcyclic) (Section14RootSegment.presentations root original)
            epsilon (fun _ => fixed root) := by
  intro data boundary root original support pkg schedule input measurableInput
  obtain ⟨qCase, measurableCase, dominated, caseSupport, integral⟩ :=
    Section14RootSegment.native_contact_case_decomposition root schedule boundary.wellFormed.linePathWellFormed
      boundary.wellFormed.parentAcyclic
      (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom)
      original positive pkg.referencePair input measurableInput
  refine ⟨qCase, measurableCase, dominated, ?_, ?_, integral⟩
  · intro branch state nonzero
    exact ⟨(caseSupport branch state nonzero).1, (caseSupport branch state nonzero).2⟩
  · intro branch
    apply pkg.goodCount_le branch
    intro state nonzero
    exact ⟨(caseSupport branch state nonzero).1, (caseSupport branch state nonzero).2⟩

end Section14GainPackage

end
end Boltzmann.Molecule
