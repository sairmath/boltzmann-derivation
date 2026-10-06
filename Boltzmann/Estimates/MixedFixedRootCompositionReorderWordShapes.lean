module

public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordSelect
public import Boltzmann.Estimates.Prop1217ActualTallyTerminalShapes
public import Boltzmann.Estimates.Prop1217ActualComponentPairShapes
public import Boltzmann.Estimates.Prop1217ActualFixedSingletonShapes
public import Boltzmann.Molecule.Cutting.Prop1218StageFourIntactVisibility
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOutputVisibility

/-!
# Every terminal of the refined co-spine of an actual word leaf is elementary or empty

Locked arXiv:2408.07818v3, Definition 8.11 (printed p. 72), Definition 9.4
(p. 83), Proposition 9.9 and its use after (9.75) (pp. 88–89, 94–95).

For a produced `Proposition97Qualified.Output` without `{33B}` components, every
complete terminal component of each word leaf's refined co-spine tree
(`wordSpine`) has an elementary whole shape or no atom (`wordShapes`). This is
the shape hypothesis of the velocity-image consumer.

The proof:

* every literal leaf of the refined tree has a whole shape `{2}`, `{3}`, `{4}`
  or `{44}`, or no atom (`build_allLeafShapes`): the peeled `{2}` and `{3}`
  blocks by the existing remainder shapes; a degree-4 block by its transported
  degrees and, for a `{44}` block, by its ORIGINAL bond carried through the
  actual free outputs and the actual fixed output (literal visibility); the
  base leaf by fullness;
* every complete component of such a leaf is atom-free or has the same whole
  shape (`terminal_shapes_of_allLeafShapes`; the `{44}` case is
  `component_fortyFour`).

No estimate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word

open Classical
open HardSphere HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular ComponentRestrictionConstruction
open RawIncidence RawIncidence.CutComponent
open Blocks

noncomputable section

/-! ## Leaf shapes and terminal shapes -/

/-- The whole shape of a literal leaf: atom-free, or `{2}`, `{3}`, `{4}`,
`{33A}` or `{44}`. -/
def LeafShape (data : MoleculeData) : Prop :=
  (Finset.univ : Finset data.incidence.Atom) = ∅ ∨
    data.incidence.PieceIsTwo Finset.univ Finset.univ ∨
    data.incidence.PieceIsThree Finset.univ Finset.univ ∨
    data.incidence.PieceIsFour Finset.univ Finset.univ ∨
    data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ∨
    data.incidence.PieceIsFortyFour Finset.univ Finset.univ

/-- Every literal leaf of a tree has a whole shape. -/
def AllLeafShapes {data : MoleculeData} {wf : data.WellFormed} : CutTree data wf → Prop
  | .leaf data _ => LeafShape data
  | .cut _ free fixed => AllLeafShapes free ∧ AllLeafShapes fixed

/-- **A complete component of a whole `{44}` leaf** is atom-free or `{44}`:
the original bond places both atoms in the same component. -/
theorem component_fortyFour {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (regular : source.incidence.IsRegular)
    (shape : source.incidence.PieceIsFortyFour Finset.univ Finset.univ) :
    (Finset.univ : Finset target.incidence.Atom) = ∅ ∨
      target.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  by_cases empty : (Finset.univ : Finset target.incidence.Atom) = ∅
  · exact Or.inl empty
  right
  obtain ⟨a, _⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨x, y, different, pair, bond, xDegree, yDegree⟩ := shape
  let decode := fun b : target.incidence.Atom => (R.atomEquiv.symm b).val
  have injective : Function.Injective decode :=
    fun _ _ h => R.atomEquiv.symm.injective (Subtype.ext h)
  have oldRetained : decode a ∈ source.atomsInMoleculeComponents components :=
    (R.atomEquiv.symm a).property
  obtain ⟨p, q, pOwner, qOwner, _, _, pSees, qSees⟩ := id bond
  have both : x ∈ source.atomsInMoleculeComponents components ∧
      y ∈ source.atomsInMoleculeComponents components := by
    have membership : decode a = x ∨ decode a = y := by
      have member : decode a ∈ ({x, y} : Finset source.incidence.Atom) :=
        pair ▸ Finset.mem_univ _
      simpa only [Finset.mem_insert, Finset.mem_singleton] using member
    rcases membership with isX | isY
    · have xRetained : x ∈ source.atomsInMoleculeComponents components := isX ▸ oldRetained
      exact ⟨xRetained, q1217_actual_component_sees_retained source components p y
        (pOwner.symm ▸ xRetained) pSees⟩
    · have yRetained : y ∈ source.atomsInMoleculeComponents components := isY ▸ oldRetained
      exact ⟨q1217_actual_component_sees_retained source components q x
        (qOwner.symm ▸ yRetained) qSees, yRetained⟩
  let m := R.atomEquiv ⟨x, both.1⟩
  let n := R.atomEquiv ⟨y, both.2⟩
  have mDecoded : decode m = x := congrArg Subtype.val (R.atomEquiv.symm_apply_apply _)
  have nDecoded : decode n = y := congrArg Subtype.val (R.atomEquiv.symm_apply_apply _)
  have nativeDifferent : m ≠ n := fun same =>
    different (mDecoded.symm.trans ((congrArg decode same).trans nDecoded))
  have image : (Finset.univ.image decode : Finset source.incidence.Atom) = {x, y} := by
    ext b
    constructor
    · intro _
      rw [← pair]
      exact Finset.mem_univ b
    · intro member
      rcases Finset.mem_insert.mp member with isX | isY
      · exact Finset.mem_image.mpr ⟨m, Finset.mem_univ _, mDecoded.trans isX.symm⟩
      · exact Finset.mem_image.mpr ⟨n, Finset.mem_univ _,
          nDecoded.trans (Finset.mem_singleton.mp isY).symm⟩
  have nativePair : (Finset.univ : Finset target.incidence.Atom) = {m, n} := by
    apply Finset.image_injective injective
    rw [image, Finset.image_insert, Finset.image_singleton, mDecoded, nDecoded]
  have nativeRegular := isRegular_of_componentRestriction R regular
  have degree (b : target.incidence.Atom) :
      target.incidence.pieceDegree Finset.univ Finset.univ b =
        source.incidence.pieceDegree Finset.univ Finset.univ (decode b) := by
    rw [target.incidence.pieceDegree_eq_degreeIn R.targetWellFormed.linePathWellFormed
        nativeRegular (Finset.mem_univ _),
      source.incidence.pieceDegree_eq_degreeIn R.sourceWellFormed.linePathWellFormed regular
        (Finset.mem_univ _)]
    exact q1217_actual_component_whole_degree R b
  refine ⟨m, n, nativeDifferent, nativePair, ?_, ?_, ?_⟩
  · apply q1217_actual_component_whole_bond R m n nativeDifferent
    change source.incidence.PieceBondBetween Finset.univ Finset.univ (decode m) (decode n)
    rw [mDecoded, nDecoded]
    exact bond
  · rw [degree, mDecoded]
    exact xDegree
  · rw [degree, nDecoded]
    exact yDegree

/-- The component of an allowed whole leaf, read as elementary or atom-free. -/
private theorem elementary_of_allowed {target : MoleculeData}
    (shape : (Finset.univ : Finset target.incidence.Atom) = ∅ ∨
      target.incidence.PieceIsTwo Finset.univ Finset.univ ∨
      target.incidence.PieceIsThree Finset.univ Finset.univ ∨
      target.incidence.PieceIsFour Finset.univ Finset.univ ∨
      target.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ) :
    target.incidence.PieceIsElementary Finset.univ Finset.univ ∨
      target.incidence.atomCount = 0 := by
  rcases shape with empty | two | three | four | pair
  · right
    have card := congrArg Finset.card empty
    simpa only [Finset.card_univ, Finset.card_empty, RawIncidence.Atom, Identity.card] using card
  · exact Or.inl (Or.inl two)
  · exact Or.inl (Or.inr (Or.inl three))
  · exact Or.inl (Or.inr (Or.inr (Or.inl four)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl pair.1))))

/-- **Terminal shapes from leaf shapes.** Every complete terminal component of
a tree whose leaves all have whole shapes is elementary or atom-free. -/
theorem terminal_shapes_of_allLeafShapes {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) :
    data.incidence.IsRegular → AllLeafShapes tree →
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
        (terminalData tree terminal).incidence.atomCount = 0 := by
  induction tree with
  | leaf data wellFormed =>
      intro regular shape component
      let R := canonicalComponentRestrictionRealization wellFormed {component}
      rcases shape with empty | two | three | four | pair | fortyFour
      · exact elementary_of_allowed (Or.inl (q1217_actual_component_atoms_empty R empty))
      · exact elementary_of_allowed (q1217_actual_component_allowed_shape R regular (Or.inl two))
      · exact elementary_of_allowed
          (q1217_actual_component_allowed_shape R regular (Or.inr (Or.inl three)))
      · exact elementary_of_allowed
          (q1217_actual_component_allowed_shape R regular (Or.inr (Or.inr (Or.inl four))))
      · exact elementary_of_allowed
          (q1217_actual_component_allowed_shape R regular (Or.inr (Or.inr (Or.inr pair))))
      · rcases component_fortyFour R regular fortyFour with empty | pairShape
        · exact elementary_of_allowed (Or.inl empty)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr pairShape))))
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro regular shapes terminal
      cases terminal with
      | inl value =>
          exact ihFree (generalCutOutputData_isRegular data wellFormed selection regular true)
            shapes.1 value
      | inr value =>
          exact ihFixed (generalCutOutputData_isRegular data wellFormed selection regular false)
            shapes.2 value


/-! ## Literal visibility along the actual free remainders -/

section Remainder

variable {T : MoleculeData}

/-- The remainder reads the target's literal visibility. -/
def SeesFaithful (R : FreeRemainder T) : Prop :=
  ∀ (p : R.data.incidence.Port) (a : R.data.incidence.Atom),
    R.data.incidence.SeesAtom p a ↔ T.incidence.SeesAtom (R.port p) (R.atom a)

/-- Every target port at an atom of the remainder is a port of the remainder. -/
def PortsComplete (R : FreeRemainder T) : Prop :=
  ∀ (q : T.incidence.Port) (a : R.data.incidence.Atom),
    T.incidence.portAtom q = R.atom a → ∃ p, R.port p = q

theorem seesFaithful_root (twf : T.WellFormed) (full : T.IsFull) :
    SeesFaithful (FreeRemainder.root T twf full) :=
  fun _ _ => Iff.rfl

theorem portsComplete_root (twf : T.WellFormed) (full : T.IsFull) :
    PortsComplete (FreeRemainder.root T twf full) :=
  fun q _ _ => ⟨q, rfl⟩

/-- An actual free output keeps the literal visibility of the target. -/
theorem SeesFaithful.peel {R : FreeRemainder T} (faithful : SeesFaithful R)
    (A : Finset R.data.incidence.Atom) : SeesFaithful (R.peel A) := by
  intro p a
  exact (p1218_actual_free_output_seesAtom_iff R.data R.wf A p a).trans (faithful _ _)

/-- An actual free output keeps every target port of its atoms. -/
theorem PortsComplete.peel {R : FreeRemainder T} (complete : PortsComplete R)
    (A : Finset R.data.incidence.Atom) : PortsComplete (R.peel A) := by
  intro q a owner
  obtain ⟨p, hp⟩ := complete q (P818.outputAtomEmbedding R.data R.wf A true a) owner
  have pAtom : R.data.incidence.portAtom p = P818.outputAtomEmbedding R.data R.wf A true a := by
    apply R.atom.injective
    rw [R.portAtom, hp]
    exact owner
  have selected : decide (R.data.incidence.portAtom p ∈ A) = true := by
    rw [pAtom]
    exact (generalCutOutputAtomEquiv R.data R.wf A true a).property
  refine ⟨(generalCutOutputPortEquiv R.data R.wf A true).symm ⟨p, selected⟩, ?_⟩
  change R.port ((generalCutOutputPortEquiv R.data R.wf A true)
    ((generalCutOutputPortEquiv R.data R.wf A true).symm ⟨p, selected⟩)).val = q
  rw [Equiv.apply_symm_apply]
  exact hp

/-- A target bond read on the remainder. -/
private theorem remainder_sees (R : FreeRemainder T) (faithful : SeesFaithful R)
    (complete : PortsComplete R) {pT : T.incidence.Port} {mR nR : R.data.incidence.Atom}
    (owner : T.incidence.portAtom pT = R.atom mR) (sees : T.incidence.SeesAtom pT (R.atom nR)) :
    ∃ pR : R.data.incidence.Port, R.data.incidence.portAtom pR = mR ∧
      R.data.incidence.SeesAtom pR nR := by
  obtain ⟨pR, hp⟩ := complete pT mR owner
  refine ⟨pR, ?_, ?_⟩
  · apply R.atom.injective
    rw [R.portAtom, hp]
    exact owner
  · rw [faithful, hp]
    exact sees

/-! ## The literal leaves of a built co-spine -/

/-- The literal shape of a degree-4 block on the target: one atom, or two
atoms joined by an original bond with its literal ports. -/
def IsolatedWitness {M : RawIncidence} (B : Block M) : Prop :=
  (∃ x, B.atoms = {x}) ∨
    ∃ (m n : M.Atom) (p q : M.Port), m ≠ n ∧ B.atoms = {m, n} ∧
      M.portAtom p = m ∧ M.portAtom q = n ∧ M.SeesAtom p n ∧ M.SeesAtom q m

/-- **The fixed leaf of a degree-4 block** is a whole `{4}` or `{44}`. -/
private theorem isolatedLeaf_leafShape (R : FreeRemainder T)
    (faithful : SeesFaithful R) (complete : PortsComplete R)
    (B : Block T.incidence) (rest : Finset T.incidence.Atom)
    (four : ∀ x ∈ B.atoms, T.incidence.degreeIn (Finset.univ \ rest) x = 4)
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom)
    (witness : IsolatedWitness B) :
    LeafShape (generalCutOutputData R.data R.wf
      (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false) := by
  let sel := Finset.univ.filter (fun a : R.data.incidence.Atom => R.atom a ∉ B.atoms)
  let S : Finset R.data.incidence.Atom := Finset.univ \ sel
  have memS (a : R.data.incidence.Atom) : a ∈ S ↔ R.atom a ∈ B.atoms := by
    simp only [S, sel, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_not]
  have hsel : sel = Sᶜ := by
    ext a
    simp only [S, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  have regularR := R.data.incidence.isRegular_of_isFull R.full
  have degreeS (a : R.data.incidence.Atom) (member : R.atom a ∈ B.atoms) :
      R.data.incidence.degreeIn S a = 4 := by
    have key := R.degree sel a
    rw [FreeRemainder.map_filter_not_mem R B.atoms rest disjoint image] at key
    exact key.trans (four _ member)
  show LeafShape (generalCutOutputData R.data R.wf sel false)
  rw [hsel]
  let F := generalCutOutputData R.data R.wf Sᶜ false
  let wfF := generalCutOutputData_wellFormed R.data R.wf Sᶜ false
  have regF : F.incidence.IsRegular := generalCutOutputData_isRegular R.data R.wf Sᶜ regularR false
  let atomsF := generalCutOutputAtomEquiv R.data R.wf Sᶜ false
  let portsF := generalCutOutputPortEquiv R.data R.wf Sᶜ false
  let decode := fun a : F.incidence.Atom => (atomsF a).val
  have injective : Function.Injective decode :=
    fun _ _ h => atomsF.injective (Subtype.ext h)
  have decodeS (a : F.incidence.Atom) : decode a ∈ S := by
    have retained := (atomsF a).property
    simpa only [Finset.mem_compl, decide_eq_false_iff_not, not_not] using retained
  have lift (x : R.data.incidence.Atom) (member : x ∈ S) : ∃ a : F.incidence.Atom, decode a = x :=
    ⟨atomsF.symm ⟨x, by simpa only [Finset.mem_compl, decide_eq_false_iff_not, not_not] using member⟩,
      congrArg Subtype.val (atomsF.apply_symm_apply _)⟩
  have stateV : (Finset.univ.filter (fun b : F.incidence.Atom =>
      (atomsF b).val ∉ (∅ : Finset R.data.incidence.Atom))) = Finset.univ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, not_false_eq_true,
      and_self]
  have degreeF (a : F.incidence.Atom) : F.incidence.pieceDegree Finset.univ Finset.univ a = 4 := by
    rw [F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF (Finset.mem_univ a)]
    have key := p1218_actual_fixed_degree_sdiff R.data R.wf regularR S ∅ a
      (Finset.notMem_empty _)
    rw [Finset.sdiff_empty] at key
    change F.incidence.degreeIn (Finset.univ.filter (fun b : F.incidence.Atom =>
      (atomsF b).val ∉ (∅ : Finset R.data.incidence.Atom))) a = _ at key
    rw [stateV] at key
    rw [key]
    exact degreeS _ ((memS _).mp (decodeS a))
  have inRange (y : T.incidence.Atom) (member : y ∈ B.atoms) :
      ∃ a : R.data.incidence.Atom, R.atom a = y :=
    (image y).mp (Finset.mem_union_left _ member)
  rcases witness with ⟨x, hx⟩ | ⟨m, n, pT, qT, different, hatoms, pOwner, qOwner, pSees, qSees⟩
  · -- one atom: a whole `{4}`
    obtain ⟨s, hs⟩ := inRange x (by rw [hx]; exact Finset.mem_singleton_self x)
    obtain ⟨sF, sDecoded⟩ := lift s ((memS s).mpr (by rw [hs, hx]; exact Finset.mem_singleton_self x))
    have only (b : F.incidence.Atom) : b = sF := by
      apply injective
      apply R.atom.injective
      have member := (memS _).mp (decodeS b)
      rw [hx] at member
      rw [Finset.mem_singleton.mp member, sDecoded, hs]
    have univF : (Finset.univ : Finset F.incidence.Atom) = {sF} := by
      ext b
      simp only [Finset.mem_univ, Finset.mem_singleton, only b]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨sF, univF, degreeF sF⟩)))
  · -- two atoms joined by the original bond: a whole `{44}`
    obtain ⟨mR, hmR⟩ := inRange m (by rw [hatoms]; exact Finset.mem_insert_self m {n})
    obtain ⟨nR, hnR⟩ := inRange n (by rw [hatoms]; simp)
    have mInS : mR ∈ S := (memS mR).mpr (by rw [hmR, hatoms]; exact Finset.mem_insert_self m {n})
    have nInS : nR ∈ S := (memS nR).mpr (by rw [hnR, hatoms]; simp)
    obtain ⟨mF, mDecoded⟩ := lift mR mInS
    obtain ⟨nF, nDecoded⟩ := lift nR nInS
    have nativeDifferent : mF ≠ nF := by
      intro same
      apply different
      rw [← hmR, ← hnR, ← mDecoded, ← nDecoded, same]
    obtain ⟨pR, pROwner, pRSees⟩ := remainder_sees R faithful complete
      (pOwner.trans hmR.symm) (by rw [hnR]; exact pSees)
    obtain ⟨qR, qROwner, qRSees⟩ := remainder_sees R faithful complete
      (qOwner.trans hnR.symm) (by rw [hmR]; exact qSees)
    obtain ⟨_, owners, _, _, _⟩ := p1218_actual_output_literal_decoders R.data R.wf Sᶜ false
    have liftPort (r : R.data.incidence.Port) (rOwner : R.data.incidence.portAtom r ∈ S) :
        ∃ rF : F.incidence.Port, (portsF rF).val = r :=
      ⟨portsF.symm ⟨r, by
          simpa only [Finset.mem_compl, decide_eq_false_iff_not, not_not] using rOwner⟩,
        congrArg Subtype.val (portsF.apply_symm_apply _)⟩
    obtain ⟨pF, pFDecoded⟩ := liftPort pR (by rw [pROwner]; exact mInS)
    obtain ⟨qF, qFDecoded⟩ := liftPort qR (by rw [qROwner]; exact nInS)
    have pFOwner : F.incidence.portAtom pF = mF := by
      apply injective
      change (atomsF (F.incidence.portAtom pF)).val = decode mF
      rw [← owners pF, pFDecoded, pROwner, mDecoded]
    have qFOwner : F.incidence.portAtom qF = nF := by
      apply injective
      change (atomsF (F.incidence.portAtom qF)).val = decode nF
      rw [← owners qF, qFDecoded, qROwner, nDecoded]
    have intact (r : R.data.incidence.Port) (rOwner : R.data.incidence.portAtom r ∈ S) :
        R.data.incidence.SegmentIntact S (R.data.incidence.portEdge r) :=
      segmentIntact_of_degreeIn_eq_four R.data.incidence R.wf.linePathWellFormed
        R.wf.atomsHaveTwoTopPorts R.wf.atomsHaveTwoBottomPorts
        (degreeS _ ((memS _).mp rOwner)) r rfl
    have pFSees : F.incidence.SeesAtom pF nF := by
      apply (p1218_stageFour_fixed_state_intact_sees_iff R.data R.wf S pF nF
        (by rw [pFDecoded]; exact intact pR (by rw [pROwner]; exact mInS))).mpr
      change R.data.incidence.SeesAtom (portsF pF).val (decode nF)
      rw [pFDecoded, nDecoded]
      exact pRSees
    have qFSees : F.incidence.SeesAtom qF mF := by
      apply (p1218_stageFour_fixed_state_intact_sees_iff R.data R.wf S qF mF
        (by rw [qFDecoded]; exact intact qR (by rw [qROwner]; exact nInS))).mpr
      change R.data.incidence.SeesAtom (portsF qF).val (decode mF)
      rw [qFDecoded, mDecoded]
      exact qRSees
    have bond : F.incidence.PieceBondBetween Finset.univ Finset.univ mF nF :=
      ⟨pF, qF, pFOwner, qFOwner,
        F.incidence.piecePortForm_eq_bond_of_seesAtom wfF.linePathWellFormed
          (F.incidence.segmentIntact_univ _) (Finset.mem_univ nF)
          (by rw [pFOwner]; exact nativeDifferent.symm) pFSees,
        F.incidence.piecePortForm_eq_bond_of_seesAtom wfF.linePathWellFormed
          (F.incidence.segmentIntact_univ _) (Finset.mem_univ mF)
          (by rw [qFOwner]; exact nativeDifferent) qFSees,
        pFSees, qFSees⟩
    have univF : (Finset.univ : Finset F.incidence.Atom) = {mF, nF} := by
      ext b
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have member := (memS _).mp (decodeS b)
      rw [hatoms, Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with isM | isN
      · left
        apply injective
        apply R.atom.injective
        rw [isM, mDecoded, hmR]
      · right
        apply injective
        apply R.atom.injective
        rw [isN, nDecoded, hnR]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨mF, nF, nativeDifferent, univF, bond, degreeF mF, degreeF nF⟩))))

/-- **The fixed leaf of a peeled block** has a whole shape. -/
private theorem fixedLeaf_leafShape (twf : T.WellFormed) (R : FreeRemainder T)
    (faithful : SeesFaithful R) (complete : PortsComplete R)
    (B : Block T.incidence) (rest : Finset T.incidence.Atom)
    (valid : B.Valid (Finset.univ \ rest)) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom)
    (witness : B.tag = .isolated → IsolatedWitness B) :
    LeafShape (generalCutOutputData R.data R.wf
      (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false) := by
  have regularR := R.data.incidence.isRegular_of_isFull R.full
  cases htag : B.tag with
  | two =>
      have v : TwoValid B rest := by
        unfold Block.Valid at valid
        rw [htag] at valid
        exact valid
      obtain ⟨x, hx, deg, sides⟩ := v
      let s := blockAtom R hx image
      have hs : R.atom s = x := blockAtom_spec R hx image
      obtain ⟨notRest, image'⟩ := singleton_context R hx disjoint image hs
      have shape := (fixedLeaf_shapes R.data R.wf regularR s).1
        (remainder_pieceIsTwo twf R rest s notRest image' (by rw [hs]; exact deg)
          (by rw [hs]; exact sides))
      rw [← erase_eq_filter R hx hs]
      exact Or.inr (Or.inl shape)
  | three =>
      have v : ThreeValid B rest := by
        unfold Block.Valid at valid
        rw [htag] at valid
        exact valid
      obtain ⟨x, hx, deg⟩ := v
      let s := blockAtom R hx image
      have hs : R.atom s = x := blockAtom_spec R hx image
      obtain ⟨notRest, image'⟩ := singleton_context R hx disjoint image hs
      have shape := (fixedLeaf_shapes R.data R.wf regularR s).2
        (remainder_pieceIsThree R rest s notRest image' (by rw [hs]; exact deg))
      rw [← erase_eq_filter R hx hs]
      exact Or.inr (Or.inr (Or.inl shape))
  | isolated =>
      have four : ∀ x ∈ B.atoms, T.incidence.degreeIn (Finset.univ \ rest) x = 4 := by
        unfold Block.Valid at valid
        rw [htag] at valid
        exact valid.2
      exact isolatedLeaf_leafShape R faithful complete B rest four disjoint image (witness htag)

/-- **The base leaf of a built co-spine** has a whole shape. -/
private theorem baseLeaf_leafShape (twf : T.WellFormed) (full : T.IsFull) (R : FreeRemainder T)
    (faithful : SeesFaithful R) (complete : PortsComplete R) (B : Block T.incidence)
    (valid : B.Valid (Finset.univ \ (∅ ∪ atomsOf ([] : List (Block T.incidence)))))
    (image : ∀ x, x ∈ atomsOf [B] ↔ x ∈ Set.range R.atom)
    (witness : B.tag = .isolated → IsolatedWitness B) : LeafShape R.data := by
  have state : (Finset.univ \ (∅ ∪ atomsOf ([] : List (Block T.incidence)))) = Finset.univ := by
    simp [atomsOf]
  have fourT (x : T.incidence.Atom) : T.incidence.degreeIn Finset.univ x = 4 :=
    degreeIn_univ_of_isFull twf.atomsHaveTwoTopPorts twf.atomsHaveTwoBottomPorts full x
  have regularR := R.data.incidence.isRegular_of_isFull R.full
  have degreeR (a : R.data.incidence.Atom) :
      R.data.incidence.pieceDegree Finset.univ Finset.univ a = 4 := by
    rw [R.data.incidence.pieceDegree_eq_degreeIn R.wf.linePathWellFormed regularR
      (Finset.mem_univ a)]
    exact degreeIn_univ_of_isFull R.wf.atomsHaveTwoTopPorts R.wf.atomsHaveTwoBottomPorts R.full a
  have imageB (y : T.incidence.Atom) : y ∈ B.atoms ↔ y ∈ Set.range R.atom := by
    rw [← atomsOf_singleton B]
    exact image y
  cases htag : B.tag with
  | two =>
      exfalso
      unfold Block.Valid at valid
      rw [htag] at valid
      obtain ⟨x, _, deg, _⟩ := valid
      rw [state, fourT] at deg
      exact absurd deg (by norm_num)
  | three =>
      exfalso
      unfold Block.Valid at valid
      rw [htag] at valid
      obtain ⟨x, _, deg⟩ := valid
      rw [state, fourT] at deg
      exact absurd deg (by norm_num)
  | isolated =>
      rcases witness htag with ⟨x, hx⟩ |
          ⟨m, n, pT, qT, different, hatoms, pOwner, qOwner, pSees, qSees⟩
      · obtain ⟨s, hs⟩ := (imageB x).mp (by rw [hx]; exact Finset.mem_singleton_self x)
        have univR : (Finset.univ : Finset R.data.incidence.Atom) = {s} := by
          ext b
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          apply R.atom.injective
          have member := (imageB (R.atom b)).mpr ⟨b, rfl⟩
          rw [hx] at member
          rw [Finset.mem_singleton.mp member, hs]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, univR, degreeR s⟩)))
      · obtain ⟨mR, hmR⟩ := (imageB m).mp (by rw [hatoms]; exact Finset.mem_insert_self m {n})
        obtain ⟨nR, hnR⟩ := (imageB n).mp (by rw [hatoms]; simp)
        have nativeDifferent : mR ≠ nR := by
          intro same
          apply different
          rw [← hmR, ← hnR, same]
        obtain ⟨pR, pROwner, pRSees⟩ := remainder_sees R faithful complete
          (pOwner.trans hmR.symm) (by rw [hnR]; exact pSees)
        obtain ⟨qR, qROwner, qRSees⟩ := remainder_sees R faithful complete
          (qOwner.trans hnR.symm) (by rw [hmR]; exact qSees)
        have bond : R.data.incidence.PieceBondBetween Finset.univ Finset.univ mR nR :=
          ⟨pR, qR, pROwner, qROwner,
            R.data.incidence.piecePortForm_eq_bond_of_seesAtom R.wf.linePathWellFormed
              (R.data.incidence.segmentIntact_univ _) (Finset.mem_univ nR)
              (by rw [pROwner]; exact nativeDifferent.symm) pRSees,
            R.data.incidence.piecePortForm_eq_bond_of_seesAtom R.wf.linePathWellFormed
              (R.data.incidence.segmentIntact_univ _) (Finset.mem_univ mR)
              (by rw [qROwner]; exact nativeDifferent) qRSees,
            pRSees, qRSees⟩
        have univR : (Finset.univ : Finset R.data.incidence.Atom) = {mR, nR} := by
          ext b
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          have member := (imageB (R.atom b)).mpr ⟨b, rfl⟩
          rw [hatoms, Finset.mem_insert, Finset.mem_singleton] at member
          rcases member with isM | isN
          · left
            apply R.atom.injective
            rw [isM, hmR]
          · right
            apply R.atom.injective
            rw [isN, hnR]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨mR, nR, nativeDifferent, univR, bond, degreeR mR, degreeR nR⟩))))

/-- **Every literal leaf of a built co-spine has a whole shape.** -/
theorem build_allLeafShapes (twf : T.WellFormed) (full : T.IsFull) :
    ∀ (R : FreeRemainder T) (rev : List (Block T.incidence)) (valid : RevValid ∅ rev)
      (image : ∀ x, x ∈ atomsOf rev ↔ x ∈ Set.range R.atom),
      SeesFaithful R → PortsComplete R →
      (∀ B ∈ rev, B.tag = .isolated → IsolatedWitness B) →
      AllLeafShapes (build twf R rev valid image).1
  | R, [], valid, image, _, _, _ => by
      rw [build_nil]
      left
      ext a
      simp only [Finset.mem_univ, Finset.notMem_empty, iff_false]
      intro _
      have member := (image (R.atom a)).mpr ⟨a, rfl⟩
      simp [atomsOf] at member
  | R, [B], valid, image, faithful, complete, witness => by
      rw [build_singleton]
      exact baseLeaf_leafShape twf full R faithful complete B valid.1 image
        (witness B List.mem_cons_self)
  | R, B :: B' :: rest, valid, image, faithful, complete, witness => by
      rw [build_cons_cons]
      refine ⟨build_allLeafShapes twf full _ (B' :: rest) valid.2.2
        (image_next twf R B (B' :: rest) valid.1 valid.2.1 image) (faithful.peel _)
        (complete.peel _) (fun C member => witness C (List.mem_cons_of_mem _ member)), ?_⟩
      change LeafShape (generalCutOutputData R.data R.wf
        (peelNode twf R B (∅ ∪ atomsOf (B' :: rest)) valid.1 valid.2.1
          (image_head image)).selection false)
      rw [peelNode_selection twf R B _ valid.1 valid.2.1 (image_head image)]
      exact fixedLeaf_leafShape twf R faithful complete B _ valid.1 valid.2.1 (image_head image)
        (witness B List.mem_cons_self)

end Remainder

/-! ## The refined blocks of a run output -/

/-- A degree-4 block of a component is its whole `{4}` atom or its whole
`{44}` pair with the component's original bond. -/
theorem isolatedWitness_of_mem_refineComponent {M : RawIncidence} (select : Bool) (k : ℕ)
    (X : M.CutComponent) (B : Block M) (member : B ∈ refineComponent select k X)
    (isolated : B.tag = .isolated) : IsolatedWitness B := by
  unfold refineComponent at member
  by_cases htwo : X.IsTwo
  · rw [ite_eq_left htwo, List.mem_singleton] at member
    subst member
    exact Tag.noConfusion isolated
  rw [ite_eq_right htwo] at member
  by_cases hthree : X.IsThree
  · rw [ite_eq_left hthree, List.mem_singleton] at member
    subst member
    exact Tag.noConfusion isolated
  rw [ite_eq_right hthree] at member
  by_cases hiso : X.IsFour ∨ X.IsFortyFour
  · rw [ite_eq_left hiso, List.mem_singleton] at member
    subst member
    rcases hiso with ⟨n, hn, _⟩ | ⟨m, n, different, hatoms, bond, _, _⟩
    · exact Or.inl ⟨n, hn⟩
    · obtain ⟨p, q, pOwner, qOwner, _, _, pSees, qSees⟩ := bond
      exact Or.inr ⟨m, n, p, q, different, hatoms, pOwner, qOwner, pSees, qSees⟩
  rw [ite_eq_right hiso] at member
  by_cases hA : X.IsThirtyThreeA
  · rw [dite_eq_left hA] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with same | same
    · subst same
      exact Tag.noConfusion isolated
    · subst same
      exact Tag.noConfusion isolated
  · rw [dite_eq_right hA] at member
    exact absurd member List.not_mem_nil

theorem isolatedWitness_of_mem_refinePlan {M : RawIncidence} (select : ℕ → Bool)
    (mol : M.CutMolecule) (B : Block M) (member : B ∈ refinePlan select mol)
    (isolated : B.tag = .isolated) : IsolatedWitness B := by
  obtain ⟨k, X, _, inComponent⟩ := (mem_refinePlanFrom select 0 mol B).mp member
  exact isolatedWitness_of_mem_refineComponent _ _ X B inComponent isolated

/-! ## The word -/

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **Every complete terminal component of a word leaf's refined co-spine is
elementary or atom-free.** -/
theorem wordTerminalShapes (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) :
    ∀ terminal : TerminalComponent (wordSpine output leaf no33B).1,
      (terminalData (wordSpine output leaf no33B).1 terminal).incidence.PieceIsElementary
          Finset.univ Finset.univ ∨
        (terminalData (wordSpine output leaf no33B).1 terminal).incidence.atomCount = 0 := by
  let twf := (output.word.trace leaf.1).target_wellFormed
  let full := targetFull output leaf
  have regular := (output.word.target leaf.1).incidence.isRegular_of_isFull full
  have chrono := chronoValid_refinePlan_run twf.linePathWellFormed twf.parentAcyclic regular
    (normalThreeSelect output leaf) leaf.2 Set.univ (output.legal leaf)
    (Blocks.output_shapes output leaf (no33B leaf))
  apply terminal_shapes_of_allLeafShapes _ regular
  exact build_allLeafShapes twf full (FreeRemainder.root _ twf full)
    (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).reverse
    (revValid_reverse_of_chronoValid ∅ _ chrono.1) (image_root twf full chrono.2)
    (seesFaithful_root twf full) (portsComplete_root twf full)
    (fun B member isolated => isolatedWitness_of_mem_refinePlan _ _ B
      (List.mem_reverse.mp member) isolated)

/-- **The shape hypothesis of the velocity-image consumer** on a word leaf:
every unselected terminal is elementary or atom-free. -/
theorem wordShapes (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) :
    ∀ terminal : TerminalComponent (wordSpine output leaf no33B).1,
      terminal ∉ selectedTerminalComponents (wordSpine output leaf no33B).2 →
      (terminalData (wordSpine output leaf no33B).1 terminal).incidence.PieceIsElementary
          Finset.univ Finset.univ ∨
        (terminalData (wordSpine output leaf no33B).1 terminal).incidence.atomCount = 0 :=
  fun terminal _ => wordTerminalShapes output leaf no33B terminal

end

end Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word
