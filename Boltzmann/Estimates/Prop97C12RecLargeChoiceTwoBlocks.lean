module

public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoNative
public import Boltzmann.Estimates.Prop97C12CurrentChoiceTwoGoodnessReferences
public import Boltzmann.Molecule.Cutting.Prop1215ActualCurrentFreeDownRun
public import Boltzmann.Molecule.Cutting.Prop133DownCountedReplay
public import Boltzmann.Molecule.Cutting.MultigraphCycle

/-!
# Choice 2 on one layer component: the cluster blocks (cc, P12.11)

Locked arXiv:2408.07818v3, proof of Proposition 12.5, Choice 2 (printed
pp. 133-134): "when we cut each `Q_j ∪ {p_j}`, it always contains at most one
deg 3 atom [...] so by Proposition 12.2 (4), we can subsequently cut it into
elementary molecules using UP or DOWN [...] and get a good molecule for each
`Q_j` that is cyclic."

For the piece of every cluster, at the state of its rank:
* `cyclic_block`: a cyclic non-root cluster.  The standalone native piece is
  connected, has no C-bottom fixed end, one degree-three atom and positive
  recollision number; a complete native DOWN execution has no Four piece and
  a positive pair count (Proposition 12.2(2)-(3), `downProposition1223_first`);
  its recording is replayed by NATIVE's current Definition 9.4 reader
  `prop97_current_choice_two_native_block_original_witnesses`, which supplies the original
  block, its two free references and one good piece in each of the two
  near/far subcases of Proposition 12.2(4);
* `plain_block`: any cluster.  The published current-state DOWN block, with
  no Four piece off the root and at most one Four piece at the root (the root
  piece is full; Proposition 12.2(2)).

The support condition `contacts` (every state of the support is a regular
contact state) is the explicit physical eligibility used by the far subcase.

Nonclaims: no count over the component, no tree and no Word statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Combinatorics
open Boltzmann.Molecule.MoleculeData.GeneralCutComponents Boltzmann.Molecule.GeneralCutOutputRegular

noncomputable section

namespace C12ChoiceTwo

-- Copied from `Section14ClusterNativeNoFour.no_four_of_three`.
theorem no_four_of_three (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (connected : data.incidence.IsOvConnected Finset.univ)
    (noBottom : data.incidence.NoCBottomFixedEnd)
    (three : ∃ a : data.incidence.Atom, data.incidence.degreeIn Finset.univ a = 3)
    {fin : DownState data.incidence} {t f pair : ℕ}
    (run : data.incidence.DownCountedRun data.incidence.initialDownState fin t f pair) : f = 0 := by
  let M := data.incidence
  have invariant : M.DownInvariant M.initialDownState :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  by_contra positive
  have full := M.downIsFull_of_countFour_pos wf.linePathWellFormed wf.parentAcyclic regular
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts connected run invariant
    (M.monoDownProperty_initialDownState noBottom) (Nat.pos_of_ne_zero positive)
  obtain ⟨a, degree⟩ := three
  have four := (M.forall_degree_eq_four_iff_isFull wf.linePathWellFormed wf.parentAcyclic
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts).mpr full a
  rw [M.degreeIn_univ_eq_degree wf.linePathWellFormed wf.parentAcyclic, four] at degree
  omega

-- Copied from `Section14ClusterNativePair.pair_positive`.
theorem pair_positive (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (connected : data.incidence.IsOvConnected Finset.univ)
    (noBottom : data.incidence.NoCBottomFixedEnd)
    (degrees : ∃ joining : data.incidence.Atom, data.incidence.degreeIn Finset.univ joining = 3 ∧
      ∀ a : data.incidence.Atom, data.incidence.degreeIn Finset.univ a = 3 ∨
        data.incidence.degreeIn Finset.univ a = 4)
    (positive : 0 < data.incidence.recollisionNumber wf.bondOrientation Finset.univ)
    {fin : DownState data.incidence} {t f pair : ℕ}
    (run : data.incidence.DownCountedRun data.incidence.initialDownState fin t f pair)
    (finished : fin.remaining = ∅) : 1 ≤ pair := by
  obtain ⟨joining, _, degrees⟩ := degrees
  have notTree : ¬ data.incidence.IsTreeMolecule := by
    intro tree
    exact ((RawIncidence.mgcNoBondCycle_iff_not_isCyclic wf.linePathWellFormed wf.bondOrientation
      ⟨joining⟩ connected).mp tree.2.2) positive
  exact data.incidence.downProposition1223_first wf.linePathWellFormed wf.parentAcyclic regular
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo connected noBottom
    ⟨joining, Finset.mem_univ _⟩ run finished degrees (Or.inl notTree)

namespace Setup

variable {data : MoleculeData} (X : Setup data)

/-- **The block of a cyclic non-root cluster**, with its two free references
and one good piece in each near/far subcase. -/
theorem cyclic_block (full : data.IsFull) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments) {S : Finset data.incidence.Atom}
    (fresh : X.Fresh S) (inside : X.atoms ⊆ S)
    {c : data.ExactLayerCluster X.layer} (cMem : c ∈ X.D.clusters) (notRoot : c ≠ X.root)
    (cyclic : 0 < data.exactLayerClusterRecollisionNumber X.wf X.layer c)
    {d : ℕ} (epsilon : ℝ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d data.incidence))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∃ R : data.incidence.proposition1217Run,
      ∃ first second : Section14FreeReference data.incidence R.steps,
      ∃ _pair : Section14FirstPairWitness data.incidence R.steps first.port second.port,
      R.start = X.state S (X.order c) ∧
      R.remaining = X.state S (X.order c) \ X.piece (X.order c) ∧ R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨
          data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge first.port)
        (data.incidence.portEdge second.port) ∧
      ∀ (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (index : Fin 2),
        let ctx : GoodnessContext d data.incidence := ⟨epsilon,
          support ∩ nearFarCases d data.incidence epsilon
            (data.incidence.portEdge first.port) (data.incidence.portEdge second.port) index,
          links, layers⟩
        1 ≤ ctx.goodCount (data.incidence.section14RecordedPieces R.steps) := by
  let S' := X.state S (X.order c)
  let A := X.piece (X.order c)
  let fixed := generalCutOutputData data X.wf S'ᶜ false
  let wfFixed := generalCutOutputData_wellFormed data X.wf S'ᶜ false
  let atomsF := generalCutOutputAtomEquiv data X.wf S'ᶜ false
  let B := Finset.univ.filter (fun a => (atomsF a).val ∈ A)
  let free := generalCutOutputData fixed wfFixed B true
  let wfFree := generalCutOutputData_wellFormed fixed wfFixed B true
  have pieceInside : A ⊆ S' := X.piece_subset_state inside _
  have regFixed := generalCutOutputData_isRegular data X.wf S'ᶜ regular false
  have regFree := generalCutOutputData_isRegular fixed wfFixed B regFixed true
  have noTwoFixed := p1218_actual_output_noTwoOvSegments data X.wf noTwo S'ᶜ false
  have noTwoFree := p1218_actual_output_noTwoOvSegments fixed wfFixed noTwoFixed B true
  obtain ⟨joining, three, others⟩ := X.native_nonroot_degrees full regular fresh inside cMem notRoot
  have noBottom : free.incidence.NoCBottomFixedEnd := X.native_noCBottom full fresh (X.order c)
  have connected : free.incidence.IsOvConnected Finset.univ := X.native_connected regular fresh inside cMem
  have rank := X.native_rank regular noTwo fresh inside cMem
  have nativePositive : 0 < free.incidence.recollisionNumber wfFree.bondOrientation Finset.univ :=
    lt_of_lt_of_le cyclic rank
  let F := free.incidence
  have invariant : F.DownInvariant F.initialDownState :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have mono := F.monoDownProperty_initialDownState noBottom
  obtain ⟨fin, t, f, p, run, finished⟩ := F.downExists_countedRun wfFree.linePathWellFormed
    wfFree.parentAcyclic regFree wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts
    F.initialDownState invariant mono
  have noFour : f = 0 := no_four_of_three free wfFree regFree connected noBottom ⟨joining, three⟩ run
  have degrees : ∃ joining : F.Atom, F.degreeIn Finset.univ joining = 3 ∧
      ∀ a : F.Atom, F.degreeIn Finset.univ a = 3 ∨ F.degreeIn Finset.univ a = 4 := by
    refine ⟨joining, three, fun a => ?_⟩
    by_cases equal : a = joining
    · rw [equal]; exact Or.inl three
    · exact Or.inr (others a equal)
  have pairs : 1 ≤ p := pair_positive free wfFree regFree noTwoFree connected noBottom degrees
    nativePositive run finished
  obtain ⟨R0, start0, remaining0, recorded, four0, pairCount, excluded0⟩ :=
    F.p133_downCountedRun_elementary_replay wfFree.linePathWellFormed wfFree.parentAcyclic regFree
      noTwoFree wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts run invariant mono
  let T : F.proposition1217Tally := { toproposition1217Run := R0, complete := remaining0.trans finished }
  have excluded : ∀ entry ∈ T.steps, ¬ F.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ F.PieceIsFour entry.1 entry.2 ∧ ¬ F.PieceIsFortyFour entry.1 entry.2 := by
    intro entry member
    refine ⟨(excluded0 entry member).1, ?_, (excluded0 entry member).2⟩
    have zero : R0.fourCount = 0 := four0.trans noFour
    intro four
    exact List.countP_eq_zero.mp zero entry member (decide_eq_true four)
  have positive : 0 < (T.steps.countP fun entry => decide (F.PieceIsThirtyThreeA entry.1 entry.2)) := by
    change 0 < (R0.steps.countP fun entry => decide (F.PieceIsThirtyThreeA entry.1 entry.2))
    rw [pairCount]
    omega
  exact prop97_current_choice_two_native_block_original_witnesses data X.wf regular noTwo S' A pieceInside epsilon
    presentations support contacts joining three others noBottom T fin start0 recorded excluded positive

/-- **The block of any cluster**, by the published current-state DOWN block:
no Four piece off the root, at most one at the root. -/
theorem plain_block (full : data.IsFull) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments) {S : Finset data.incidence.Atom}
    (fresh : X.Fresh S) (inside : X.atoms ⊆ S)
    {c : data.ExactLayerCluster X.layer} (cMem : c ∈ X.D.clusters) :
    ∃ R : data.incidence.proposition1217Run,
      R.start = X.state S (X.order c) ∧
      R.remaining = X.state S (X.order c) \ X.piece (X.order c) ∧
      R.fourCount ≤ (if c = X.root then 1 else 0) ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsFour entry.1 entry.2 ∨
          data.incidence.PieceIsThirtyThreeA entry.1 entry.2) := by
  let S' := X.state S (X.order c)
  let A := X.piece (X.order c)
  let fixed := generalCutOutputData data X.wf S'ᶜ false
  let wfFixed := generalCutOutputData_wellFormed data X.wf S'ᶜ false
  let atomsF := generalCutOutputAtomEquiv data X.wf S'ᶜ false
  let B := Finset.univ.filter (fun a => (atomsF a).val ∈ A)
  let free := generalCutOutputData fixed wfFixed B true
  let wfFree := generalCutOutputData_wellFormed fixed wfFixed B true
  have pieceInside : A ⊆ S' := X.piece_subset_state inside _
  have regFixed := generalCutOutputData_isRegular data X.wf S'ᶜ regular false
  have regFree := generalCutOutputData_isRegular fixed wfFixed B regFixed true
  obtain ⟨fin, t, f, p, tally, nativeR, R, run, _, _, tallyFour, _, _, _, rStart, rEnd, _, rFour, _,
    shapes⟩ := q1215_actual_current_free_down_original_run data X.wf regular noTwo S' A pieceInside
      (X.noCBottom full fresh (X.order c))
  have noBottom : free.incidence.NoCBottomFixedEnd := X.native_noCBottom full fresh (X.order c)
  have connected : free.incidence.IsOvConnected Finset.univ := X.native_connected regular fresh inside cMem
  refine ⟨R, rStart, rEnd, ?_, shapes⟩
  rw [rFour, tallyFour]
  split_ifs with atRoot
  · let F := free.incidence
    have invariant : F.DownInvariant F.initialDownState :=
      ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
        fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
    exact F.downCountFour_le_one wfFree.linePathWellFormed wfFree.parentAcyclic regFree
      wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts connected run invariant
      (F.monoDownProperty_initialDownState noBottom)
  · obtain ⟨joining, three, _⟩ := X.native_nonroot_degrees full regular fresh inside cMem atRoot
    exact (no_four_of_three free wfFree regFree connected noBottom ⟨joining, three⟩ run).le

end Setup

end C12ChoiceTwo

end

end Boltzmann.HardSphere.Proposition97Qualified
