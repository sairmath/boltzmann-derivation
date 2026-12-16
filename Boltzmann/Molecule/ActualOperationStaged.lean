module

public import Boltzmann.Molecule.ActualOperationWord
public import Boltzmann.Molecule.ActualOperationRefinement

/-!
# actual staged operation sequences and their normal form

Definition 8.10 (arXiv:2408.07818v3, printed p. 70) allows deletions and
splittings in any interleaving, all deletions before all cuttings, and
splittings again during the cutting phase.  `Staged d source` is that
actual staged sequence: a `delete` node performs one certified O-deletion,
a `split` node decomposes `1` into measurable cells of the CURRENT stage's
real associated variables, and `cutPhase` enters the cutting phase with a
certified operation tree of cuts and splittings on the current molecule.

The paper's proof of Proposition 8.18 (p. 74) reduces (8.9) to (8.8) by
writing every sub-case restriction on the ORIGINAL integral,
`I_M(Q) = Σ_j I_M(Q 1_{S_j})`, the restrictions being read in the original
variables through the identifications of Definition 8.12.  This file does
exactly that for the deletion stages: a cell specified after the deletions
`before` is read in the original variables through the actual stage reader
`stageMap before` (`pullbackCell`), and the cumulative cell of a staged
branch is the intersection of the pulled-back cells of the splittings on
it.  The composition identity `stageMap_append` (delete → split → delete)
shows that the reader of a later stage is the reader of the earlier stage
followed by the transport of the deletions in between.

`Staged.toWord` is the normal form `LegalWord`; `Staged.branchEquiv` is the
exact branch correspondence and `cells_toBranch` the equality of every
cumulative cell.  The final identity `literal_indicator_eq_sum_staged`
consumes them in `literal_indicator_eq_sum_word`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTree.P818

open Classical MeasureTheory Set Filter
open ActualProfileCutTree ActualTerminalDistributionRealization
open ActualODeletionPrefixClockBlock NonfullFixedCoordinateTransfer
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818
open scoped ENNReal

noncomputable section

/-! ## 1. Concatenation of deletion prefixes and the stage readers -/

namespace ODeletionPrefixAppend

/-- Concatenate two certified deletion prefixes. -/
def append : {a b c : MoleculeData} → ODeletionPrefix a b → ODeletionPrefix b c →
    ODeletionPrefix a c
  | _, _, _, .done _ _, q => q
  | _, _, _, .step first rest, q => .step first (append rest q)

theorem stateTransport_append {d : ℕ} :
    ∀ {a b c : MoleculeData} (p : ODeletionPrefix a b) (q : ODeletionPrefix b c),
      (append p q).stateTransport (d := d) = q.stateTransport ∘ p.stateTransport
  | _, _, _, .done _ _, _ => rfl
  | _, _, _, .step first rest, q => by
      show (append rest q).stateTransport ∘ first.definition73RealAssociatedStateTransport = _
      rw [stateTransport_append rest q]
      rfl

end ODeletionPrefixAppend

open ODeletionPrefixAppend

section StageMap

variable {a b c : MoleculeData} {d : ℕ}

/-- **Delete → split → delete.**  The original-variable reader of a later
stage is the reader of the earlier stage followed by the reader of the
deletions performed in between. -/
theorem stageMap_append (p : ODeletionPrefix a b) (q : ODeletionPrefix b c) (hfull : a.IsFull) :
    stageMap (d := d) (append p q) hfull =
      stageMap q (p.target_isFull hfull) ∘ stageMap p hfull := by
  funext input
  simp only [stageMap, Function.comp, stateTransport_append, MeasurableEquiv.apply_symm_apply]

/-- Pulling a cell back through a concatenation is the iterated pullback. -/
theorem pullbackCell_append (p : ODeletionPrefix a b) (q : ODeletionPrefix b c) (hfull : a.IsFull)
    (cell : Set (Definition73RealAssociatedVariables d c.incidence)) :
    pullbackCell (append p q) hfull cell =
      pullbackCell p hfull (pullbackCell q (p.target_isFull hfull) cell) := by
  unfold pullbackCell
  rw [stageMap_append, Set.preimage_comp]

/-- The empty before reads the original variables identically. -/
theorem stageMap_done (wf : a.WellFormed) (hfull : a.IsFull) :
    stageMap (d := d) (.done a wf) hfull = id := by
  funext input
  simp only [stageMap, ODeletionPrefix.stateTransport, MeasurableEquiv.symm_apply_apply, id]

theorem pullbackCell_done (wf : a.WellFormed) (hfull : a.IsFull)
    (cell : Set (Definition73RealAssociatedVariables d a.incidence)) :
    pullbackCell (.done a wf) hfull cell = cell := by
  unfold pullbackCell
  rw [stageMap_done, Set.preimage_id]

end StageMap

/-! ## 2. Actual staged sequences -/

/-- An actual staged operation sequence (Definition 8.10): deletions and
splittings interleaved, then the cutting phase. -/
inductive Staged (d : ℕ) : MoleculeData → Type
  | cutPhase {data : MoleculeData} (wf : data.WellFormed)
      (cs : CutStaged d (CutTree.leaf data wf)) : Staged d data
  | delete {source middle : MoleculeData} (first : ODeletion source middle)
      (rest : Staged d middle) : Staged d source
  | split {source : MoleculeData} (n : ℕ)
      (cells : Fin n → Set (Definition73RealAssociatedVariables d source.incidence))
      (hwf : SplitWellFormed cells) (hmeas : ∀ j, MeasurableSet (cells j))
      (next : Fin n → Staged d source) : Staged d source

namespace Staged

variable {d : ℕ}

/-- A branch of a staged sequence: one sub-case at every splitting. -/
inductive Branch : {source : MoleculeData} → Staged d source → Type
  | cutPhase {data : MoleculeData} {wf : data.WellFormed}
      {cs : CutStaged d (CutTree.leaf data wf)} : Branch (Staged.cutPhase wf cs)
  | delete {source middle : MoleculeData} {first : ODeletion source middle}
      {rest : Staged d middle} : Branch rest → Branch (Staged.delete first rest)
  | split {source : MoleculeData} {n : ℕ}
      {cells : Fin n → Set (Definition73RealAssociatedVariables d source.incidence)}
      {hwf : SplitWellFormed cells} {hmeas : ∀ j, MeasurableSet (cells j)}
      {next : Fin n → Staged d source} (j : Fin n) :
      Branch (next j) → Branch (Staged.split n cells hwf hmeas next)

/-- The molecule reached by the deletions of a branch. -/
def target : {source : MoleculeData} → {s : Staged d source} → Branch s → MoleculeData
  | data, .cutPhase _ _, .cutPhase => data
  | _, .delete _ _, .delete β => target β
  | _, .split _ _ _ _ _, .split _ β => target β

theorem target_wellFormed : {source : MoleculeData} → {s : Staged d source} → (β : Branch s) →
    (target β).WellFormed
  | _, .cutPhase wellFormed _, .cutPhase => wellFormed
  | _, .delete _ _, .delete β => target_wellFormed β
  | _, .split _ _ _ _ _, .split _ β => target_wellFormed β

/-- The branches of a staged sequence are finitely many. -/
@[reducible] def branchFintype : {source : MoleculeData} → (s : Staged d source) → Fintype (Branch s)
  | _, .cutPhase _ _ =>
      Fintype.ofEquiv Unit
        ⟨fun _ => Branch.cutPhase, fun _ => (), fun _ => rfl, fun b => by cases b; rfl⟩
  | _, .delete first rest =>
      letI := branchFintype rest
      Fintype.ofEquiv (Branch rest)
        ⟨Branch.delete, fun b => match b with | .delete b => b, fun _ => rfl,
          fun b => by cases b; rfl⟩
  | _, .split n cells hwf hmeas next =>
      letI := fun j => branchFintype (next j)
      Fintype.ofEquiv (Σ j : Fin n, Branch (next j))
        ⟨fun p => Branch.split p.1 p.2, fun b => match b with | .split j b => ⟨j, b⟩,
          fun _ => rfl, fun b => by cases b; rfl⟩

instance instFintypeBranch {source : MoleculeData} (s : Staged d source) : Fintype (Branch s) :=
  branchFintype s

/-- The actual cutting phase of a branch, on the untouched tree of its target. -/
def cutStaged : {source : MoleculeData} → {s : Staged d source} → (β : Branch s) →
    CutStaged d (CutTree.leaf (target β) (target_wellFormed β))
  | _, .cutPhase _ cs, .cutPhase => cs
  | _, .delete _ _, .delete β => cutStaged β
  | _, .split _ _ _ _ _, .split _ β => cutStaged β

/-- The cutting-phase schedule of a branch. -/
def tree {source : MoleculeData} {s : Staged d source} (β : Branch s) :
    OperationTree (target β).incidence
      (Definition73RealAssociatedVariables d (target β).incidence) :=
  CutStaged.normalize (cutStaged β)

theorem tree_certified {source : MoleculeData} {s : Staged d source} (β : Branch s) :
    SplitCertified (tree β) :=
  CutStaged.splitCertified_normalize (cutStaged β)

/-- The deletions of a branch, appended to the deletions performed before
the sequence started. -/
def traceFrom {source : MoleculeData} : {cur : MoleculeData} → {s : Staged d cur} →
    ODeletionPrefix source cur → (β : Branch s) → ODeletionPrefix source (target β)
  | _, .cutPhase _ _, before, .cutPhase => before
  | _, .delete first _, before, .delete β =>
      traceFrom (append before (.step first (.done _ first.targetWellFormed))) β
  | _, .split _ _ _ _ _, before, .split _ β => traceFrom before β

/-- The deletions of a branch. -/
def trace {source : MoleculeData} {s : Staged d source} (wf : source.WellFormed) (β : Branch s) :
    ODeletionPrefix source (target β) :=
  traceFrom (.done source wf) β

/-- **The cumulative cell of a branch, in the original variables.**  A cell
of a splitting performed after the deletions `before` is read through the
actual stage reader `stageMap before`. -/
def cumulativeCell {source : MoleculeData} (hfull : source.IsFull) :
    {cur : MoleculeData} → {s : Staged d cur} → ODeletionPrefix source cur → Branch s →
      Set (Definition73RealAssociatedVariables d source.incidence)
  | _, .cutPhase _ _, _, .cutPhase => Set.univ
  | _, .delete first _, before, .delete β =>
      cumulativeCell hfull (append before (.step first (.done _ first.targetWellFormed))) β
  | _, .split _ cells _ _ _, before, .split j β =>
      pullbackCell before hfull (cells j) ∩ cumulativeCell hfull before β

/-! ## 3. The normal form -/

/-- The splitting tree on the original variables: every cell of a later
stage is pulled back through the actual reader of the deletions before it. -/
def preSplit {source : MoleculeData} (hfull : source.IsFull) :
    {cur : MoleculeData} → Staged d cur → ODeletionPrefix source cur →
      OperationTree source.incidence (Definition73RealAssociatedVariables d source.incidence)
  | _, .cutPhase _ _, _ => .leaf
  | _, .delete first rest, before =>
      preSplit hfull rest (append before (.step first (.done _ first.targetWellFormed)))
  | _, .split n cells _ _ next, before =>
      .split n (fun j => pullbackCell before hfull (cells j))
        (fun j => preSplit hfull (next j) before)

theorem noCut_preSplit {source : MoleculeData} (hfull : source.IsFull) :
    ∀ {cur : MoleculeData} (s : Staged d cur) (before : ODeletionPrefix source cur),
      NoCut (preSplit hfull s before)
  | _, .cutPhase _ _, _ => trivial
  | _, .delete first rest, before =>
      noCut_preSplit hfull rest (append before (.step first (.done _ first.targetWellFormed)))
  | _, .split _ _ _ _ next, before => fun j => noCut_preSplit hfull (next j) before

/-- Pulling a well-formed splitting back through any map keeps it well formed. -/
theorem splitWellFormed_preimage {V W : Type} {n : ℕ} (cells : Fin n → Set W)
    (hwf : SplitWellFormed cells) (f : V → W) : SplitWellFormed (fun j => f ⁻¹' cells j) := by
  intro v
  obtain ⟨j, hj, huniq⟩ := hwf (f v)
  exact ⟨j, hj, fun j' hj' => huniq j' hj'⟩

theorem splitCertified_preSplit {source : MoleculeData} (hfull : source.IsFull) :
    ∀ {cur : MoleculeData} (s : Staged d cur) (before : ODeletionPrefix source cur),
      SplitCertified (preSplit hfull s before)
  | _, .cutPhase _ _, _ => trivial
  | _, .delete first rest, before =>
      splitCertified_preSplit hfull rest
        (append before (.step first (.done _ first.targetWellFormed)))
  | _, .split _ cells hwf hmeas next, before =>
      ⟨splitWellFormed_preimage cells hwf _,
        fun j => measurableSet_pullbackCell before hfull (hmeas j),
        fun j => splitCertified_preSplit hfull (next j) before⟩

/-- The branch of the normal form carried by a staged branch. -/
def toBranch {source : MoleculeData} (hfull : source.IsFull) :
    {cur : MoleculeData} → {s : Staged d cur} → (before : ODeletionPrefix source cur) →
      Branch s → OperationTree.Branch (preSplit hfull s before)
  | _, .cutPhase _ _, _, .cutPhase => OperationTree.Branch.leaf
  | _, .delete first _, before, .delete β =>
      toBranch hfull (append before (.step first (.done _ first.targetWellFormed))) β
  | _, .split _ _ _ _ _, before, .split j β =>
      OperationTree.Branch.split j (toBranch hfull before β)

/-- The staged branch carried by a branch of the normal form. -/
def ofBranch {source : MoleculeData} (hfull : source.IsFull) :
    {cur : MoleculeData} → (s : Staged d cur) → (before : ODeletionPrefix source cur) →
      OperationTree.Branch (preSplit hfull s before) → Branch s
  | _, .cutPhase _ _, _, _ => Branch.cutPhase
  | _, .delete first rest, before, b =>
      Branch.delete (ofBranch hfull rest (append before (.step first (.done _ first.targetWellFormed))) b)
  | _, .split _ _ _ _ next, before, b =>
      match b with
      | OperationTree.Branch.split j b => Branch.split j (ofBranch hfull (next j) before b)

theorem ofBranch_toBranch {source : MoleculeData} (hfull : source.IsFull) :
    ∀ {cur : MoleculeData} {s : Staged d cur} (before : ODeletionPrefix source cur)
      (β : Branch s), ofBranch hfull s before (toBranch hfull before β) = β
  | _, .cutPhase _ _, _, .cutPhase => rfl
  | _, .delete first _, before, .delete β =>
      congrArg Branch.delete
        (ofBranch_toBranch hfull (append before (.step first (.done _ first.targetWellFormed))) β)
  | _, .split _ _ _ _ _, before, .split j β =>
      congrArg (Branch.split j) (ofBranch_toBranch hfull before β)

theorem toBranch_ofBranch {source : MoleculeData} (hfull : source.IsFull) :
    ∀ {cur : MoleculeData} (s : Staged d cur) (before : ODeletionPrefix source cur)
      (b : OperationTree.Branch (preSplit hfull s before)),
      toBranch hfull before (ofBranch hfull s before b) = b
  | _, .cutPhase _ _, _, b => by
      cases b
      rfl
  | _, .delete first rest, before, b =>
      toBranch_ofBranch hfull rest (append before (.step first (.done _ first.targetWellFormed))) b
  | _, .split _ _ _ _ next, before, b => by
      cases b with
      | split j b =>
        exact congrArg (OperationTree.Branch.split j) (toBranch_ofBranch hfull (next j) before b)

/-- **Exact branch correspondence** between the staged sequence and its
normal form. -/
def branchEquiv {source : MoleculeData} (hfull : source.IsFull) {cur : MoleculeData}
    (s : Staged d cur) (before : ODeletionPrefix source cur) :
    Branch s ≃ OperationTree.Branch (preSplit hfull s before) where
  toFun := toBranch hfull before
  invFun := ofBranch hfull s before
  left_inv := ofBranch_toBranch hfull before
  right_inv := toBranch_ofBranch hfull s before

/-- **Every cumulative cell is read exactly by the normal form.** -/
theorem cells_toBranch {source : MoleculeData} (hfull : source.IsFull) :
    ∀ {cur : MoleculeData} {s : Staged d cur} (before : ODeletionPrefix source cur)
      (β : Branch s),
      OperationTree.P818.Branch.cells (toBranch hfull before β) = cumulativeCell hfull before β
  | _, .cutPhase _ _, _, .cutPhase => rfl
  | _, .delete first _, before, .delete β =>
      cells_toBranch hfull (append before (.step first (.done _ first.targetWellFormed))) β
  | _, .split _ _ _ _ _, before, .split j β => by
      show pullbackCell before hfull _ ∩ OperationTree.P818.Branch.cells (toBranch hfull before β) = _
      rw [cells_toBranch hfull before β]
      rfl

theorem cells_ofBranch {source : MoleculeData} (hfull : source.IsFull) {cur : MoleculeData}
    (s : Staged d cur) (before : ODeletionPrefix source cur)
    (b : OperationTree.Branch (preSplit hfull s before)) :
    OperationTree.P818.Branch.cells b = cumulativeCell hfull before (ofBranch hfull s before b) := by
  conv_lhs => rw [← toBranch_ofBranch hfull s before b]
  exact cells_toBranch hfull before _

/-- The target, tree and trace of a staged branch are those of its image. -/
theorem target_ofBranch_toBranch {source : MoleculeData} (hfull : source.IsFull)
    {cur : MoleculeData} {s : Staged d cur} (before : ODeletionPrefix source cur) (β : Branch s) :
    target (ofBranch hfull s before (toBranch hfull before β)) = target β := by
  rw [ofBranch_toBranch]

/-- **The normal form of a staged sequence.** -/
def toWord {source : MoleculeData} (wf : source.WellFormed) (hfull : source.IsFull)
    (s : Staged d source) : LegalWord source d where
  preSplit := preSplit hfull s (.done source wf)
  preSplit_noCut := noCut_preSplit hfull s _
  preSplit_certified := splitCertified_preSplit hfull s _
  target b := target (ofBranch hfull s (.done source wf) b)
  trace b := traceFrom (.done source wf) (ofBranch hfull s (.done source wf) b)
  tree b := tree (ofBranch hfull s (.done source wf) b)
  tree_certified b := tree_certified (ofBranch hfull s (.done source wf) b)

/-! ## 4. (8.9) for an actual staged sequence -/

/-- **(8.9) on an actual staged operation sequence.**  The original full
regular integral of `Q_M 1_P` is the double sum over the staged branches
`β` and the cutting-phase branches `b` of the restored observable of
`Q_M 1_{P ∩ cell β}` on the cell of `b`, against the actual terminal joint
measure of the actual cut tree of `b`, where `cell β` is the cumulative cell
of the splittings on `β`, each read through the actual reader of the
deletions performed before it. -/
theorem literal_indicator_eq_sum_staged {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) (s : Staged d source)
    (choices : ∀ β : Branch s, BranchChoices (target β) d)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event) :
    let literalQ := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input)
    let allEdgeQ := fun (β : Branch s)
      (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) =>
      (cumulativeCell hfull (.done source wf) β ∩ event).indicator literalQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        wf.linePathWellFormed sourcePresentations epsilon (event.indicator literalQ) =
      ∑ β : Branch s, ∑ b : OperationTree.Branch (tree β), ∫⁻ joint,
        {input | input.1 ∈ OperationTree.P818.Branch.cells b}.indicator
          (fun input => restoredObservable (trace wf β) sourceSchedule sourcePresentations epsilon
            (allEdgeQ β)
            ((nonfullFixedCoordinateMeasurableEquiv (d := d)
              (M := (target β).incidence)).symm input))
          joint
          ∂(choices β).measure (Branch.toCutTree (trace wf β).target_wellFormed b) hd hepsilon := by
  intro literalQ allEdgeQ
  have key := literal_indicator_eq_sum_word (toWord wf hfull s)
    (fun b => choices (ofBranch hfull s (.done source wf) b)) hfull wf lowest labels tau fA
    initialLinks sourceSchedule sourcePresentations hd hepsilon event hevent
  refine key.trans ?_
  refine Fintype.sum_equiv (branchEquiv hfull s (.done source wf)).symm _ _ ?_
  intro b
  have hcell := cells_ofBranch hfull s (.done source wf) b
  exact congrArg
    (fun cell : Set (Definition73RealAssociatedVariables d source.incidence) =>
      ∑ b' : OperationTree.Branch (tree (ofBranch hfull s (.done source wf) b)), ∫⁻ joint,
        {input | input.1 ∈ OperationTree.P818.Branch.cells b'}.indicator
          (fun input => restoredObservable (traceFrom (.done source wf)
              (ofBranch hfull s (.done source wf) b)) sourceSchedule sourcePresentations epsilon
            (fun state => (cell ∩ event).indicator literalQ
              ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state))
            ((nonfullFixedCoordinateMeasurableEquiv (d := d)
              (M := (target (ofBranch hfull s (.done source wf) b)).incidence)).symm input))
          joint
          ∂(choices (ofBranch hfull s (.done source wf) b)).measure
            (Branch.toCutTree (traceFrom (.done source wf)
              (ofBranch hfull s (.done source wf) b)).target_wellFormed b') hd hepsilon)
    hcell

end Staged

end

end Boltzmann.Molecule.ActualProfileCutTree.P818
