module

public import Boltzmann.Estimates.Prop97QualifiedInterface

/-!
# Symmetrizing the cells of a Proposition 9.7 word in the empty-end coordinates

Locked arXiv:2408.07818v3: Definitions 8.9 and 8.10 (splitting into sub-cases
and operation sequences, printed pp. 69–71), Definition 3.10 (O-deletion,
pp. 28–29) and Definition 8.1 (p. 68), which copy the empty ends unchanged,
Definition 9.4 (pp. 83–84), Proposition 9.7 (p. 79) and the Section 9.2 payment
of the initial-link gains of the empty ends (pp. 85–90).

The splitting cells of a Proposition 9.7 word are arbitrary measurable
partitions. Here they are made independent of the coordinates of the empty ends
of the SOURCE (its atom-free lines): a donor state `donor` is fixed, `symmSource`
replaces the phase of every empty end of the source by the donor's, and
`symmTarget` does the same on a deletion target at the images of these empty ends
(through the deletion prefix the donor's phases are transported with the state).
`symmWord` pulls every original splitting cell back by `symmSource` and every
target splitting cell back by `symmTarget`; targets, deletion prefixes and cuts
are unchanged.

## What is proved

* Trees: `treePullback f t` (every splitting cell `C` replaced by `f ⁻¹' C`),
  `branchPullbackEquiv f t : Branch (treePullback f t) ≃ Branch t`,
  `cells_treePullback` (`Branch.cells b = f ⁻¹' Branch.cells (equiv b)`),
  `cutList_treePullback`, `run_molecule_treePullback`, `legal_treePullback`,
  `splitCertified_treePullback`, `noCut_treePullback`.
* The graft `graft M P donor z` (the phases on `P` taken from `donor`, all other
  phases and every clock from `z`), `graft_graft`, `measurable_graft`,
  `PortAgree` (same clocks and same phase at every port edge) and
  `portAgree_graft` (a graft on edges without ports).
* Deletion: an empty end is never removed by an O-deletion
  (`not_mem_removedEdges_of_empty`), stays an empty end
  (`edgeForm_edgeMap_of_empty`), and `stateTransport_graft`: the actual prefix
  transport of a graft on empty ends is the graft of the transports on the
  image edges.
* `stageMap_symmSource`: `stageMap trace hfull (symmSource hfull donor s) =
  symmTarget trace hfull donor (stageMap trace hfull s)`.
* The word: `symmWord hfull word donor`, the leaf equivalence
  `symmLeafEquiv : Leaf (symmWord hfull word donor) ≃ Leaf word` (the targets
  and deletion prefixes agree definitionally along it), `card_leaf_symmWord`,
  `outputMolecule_symmWord`, `legal_symmWord`, and
  `originalCell_symmWord`: `originalCell input (symmWord input.full word donor) leaf' =
  symmSource input.full donor ⁻¹' originalCell input word (symmLeafEquiv _ _ _ leaf')`.
* Independence of the empty-end coordinates: `symmSource_symmSource`,
  `mem_originalCell_symmWord_subst` (`symmSource input.full w s` lies in a cell
  of the symmetrized word iff `s` does, for every `w`) and
  `mem_originalCell_symmWord_iff_of_agree` (two states with the same clocks and
  the same phases off the empty ends lie in the same cells).

## Nonclaims

No measure, integral, support or goodness statement is made here (see
`Section92ActualCellSymmetrizationOutput`). The donor is arbitrary in this file.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCellSymmetrization

open Classical MeasureTheory
open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.RawIncidence.OperationTree
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Boltzmann.Molecule.ActualProfileCutTree.P818
open Boltzmann.HardSphere.Proposition97Qualified

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## 1. Pulling back the splitting cells of an operation tree -/

section Trees

variable {M : RawIncidence} {V : Type}

/-- **The pulled-back tree**: every splitting cell `C` becomes `f ⁻¹' C`; the
cuts and the shape of the tree are unchanged. -/
def treePullback (f : V → V) : OperationTree M V → OperationTree M V
  | .leaf => .leaf
  | .cut i A next => .cut i A (treePullback f next)
  | .split n cases next => .split n (fun j => f ⁻¹' cases j) (fun j => treePullback f (next j))

/-- A branch of a tree, read in the pulled-back tree. -/
def branchPullback (f : V → V) : {t : OperationTree M V} → Branch t → Branch (treePullback f t)
  | _, .leaf => .leaf
  | _, .cut b => .cut (branchPullback f b)
  | _, .split j b => .split j (branchPullback f b)

/-- A branch of the pulled-back tree, read in the original tree. -/
def branchUnpullback (f : V → V) : (t : OperationTree M V) → Branch (treePullback f t) → Branch t
  | .leaf, _ => .leaf
  | .cut _ _ next, .cut b => .cut (branchUnpullback f next b)
  | .split _ _ next, .split j b => .split j (branchUnpullback f (next j) b)

theorem branchUnpullback_branchPullback (f : V → V) :
    ∀ {t : OperationTree M V} (b : Branch t), branchUnpullback f t (branchPullback f b) = b
  | _, .leaf => rfl
  | _, .cut b => congrArg Branch.cut (branchUnpullback_branchPullback f b)
  | _, .split j b => congrArg (Branch.split j) (branchUnpullback_branchPullback f b)

theorem branchPullback_branchUnpullback (f : V → V) :
    ∀ (t : OperationTree M V) (b : Branch (treePullback f t)),
      branchPullback f (branchUnpullback f t b) = b
  | .leaf, .leaf => rfl
  | .cut _ _ next, .cut b => congrArg Branch.cut (branchPullback_branchUnpullback f next b)
  | .split _ _ next, .split j b =>
      congrArg (Branch.split j) (branchPullback_branchUnpullback f (next j) b)

/-- **The branches of the pulled-back tree are the branches of the tree.** -/
def branchPullbackEquiv (f : V → V) (t : OperationTree M V) :
    Branch (treePullback f t) ≃ Branch t where
  toFun := branchUnpullback f t
  invFun := branchPullback f
  left_inv := branchPullback_branchUnpullback f t
  right_inv := branchUnpullback_branchPullback f

@[simp] theorem branchPullbackEquiv_apply (f : V → V) (t : OperationTree M V)
    (b : Branch (treePullback f t)) : branchPullbackEquiv f t b = branchUnpullback f t b := rfl

@[simp] theorem branchPullbackEquiv_symm_apply (f : V → V) (t : OperationTree M V)
    (b : Branch t) : (branchPullbackEquiv f t).symm b = branchPullback f b := rfl

theorem cells_branchPullback (f : V → V) :
    ∀ {t : OperationTree M V} (b : Branch t),
      Branch.cells (branchPullback f b) = f ⁻¹' Branch.cells b
  | _, .leaf => rfl
  | _, .cut b => cells_branchPullback f b
  | _, .split j b => by
      change _ ∩ Branch.cells (branchPullback f b) = f ⁻¹' (_ ∩ Branch.cells b)
      rw [cells_branchPullback f b]
      rfl

/-- **The cell of a branch of the pulled-back tree is the preimage of the cell of
the corresponding branch.** -/
theorem cells_treePullback (f : V → V) (t : OperationTree M V) (b : Branch (treePullback f t)) :
    Branch.cells b = f ⁻¹' Branch.cells (branchUnpullback f t b) := by
  have h := cells_branchPullback f (branchUnpullback f t b)
  rwa [branchPullback_branchUnpullback] at h

theorem cutList_branchPullback (f : V → V) :
    ∀ {t : OperationTree M V} (b : Branch t),
      Branch.cutList (branchPullback f b) = Branch.cutList b
  | _, .leaf => rfl
  | _, .cut b => congrArg (List.cons _) (cutList_branchPullback f b)
  | _, .split _ b => cutList_branchPullback f b

/-- The pulled-back tree performs the same cuts. -/
theorem cutList_treePullback (f : V → V) (t : OperationTree M V) (b : Branch (treePullback f t)) :
    Branch.cutList b = Branch.cutList (branchUnpullback f t b) := by
  have h := cutList_branchPullback f (branchUnpullback f t b)
  rwa [branchPullback_branchUnpullback] at h

/-- **The molecule reached along a branch is not changed by the pullback.** -/
theorem run_molecule_treePullback (f : V → V) (t : OperationTree M V)
    (b : Branch (treePullback f t)) (s : State M V) :
    (Branch.run b s).molecule = (Branch.run (branchUnpullback f t b) s).molecule := by
  rw [Branch.run_molecule, Branch.run_molecule, cutList_treePullback]

/-- Preimages of the cells of a splitting decompose `1` again. -/
theorem splitWellFormed_preimage (f : V → V) {n : ℕ} {cases : Fin n → Set V}
    (h : SplitWellFormed cases) : SplitWellFormed (fun j => f ⁻¹' cases j) :=
  fun v => h (f v)

theorem legal_branchPullback (f : V → V) :
    ∀ {t : OperationTree M V} (b : Branch t) (s s' : State M V),
      s'.molecule = s.molecule → Branch.Legal b s → Branch.Legal (branchPullback f b) s'
  | _, .leaf, _, _, _, _ => trivial
  | _, .cut b, s, s', same, legal =>
      ⟨by rw [same]; exact legal.1,
        legal_branchPullback f b _ _ (by rw [same]) legal.2⟩
  | _, .split _ b, _, _, same, legal =>
      ⟨splitWellFormed_preimage f legal.1,
        legal_branchPullback f b _ _ (by exact same) legal.2⟩

/-- **Legality passes to the pulled-back tree.** -/
theorem legal_treePullback (f : V → V) (t : OperationTree M V) (b : Branch (treePullback f t))
    (s : State M V) (legal : Branch.Legal (branchUnpullback f t b) s) : Branch.Legal b s := by
  have h := legal_branchPullback f (branchUnpullback f t b) s s rfl legal
  rwa [branchPullback_branchUnpullback] at h

theorem splitCertified_treePullback [MeasurableSpace V] {f : V → V} (hf : Measurable f) :
    ∀ {t : OperationTree M V}, SplitCertified t → SplitCertified (treePullback f t)
  | .leaf, _ => trivial
  | .cut _ _ next, h => splitCertified_treePullback hf (t := next) h
  | .split _ _ next, h =>
      ⟨splitWellFormed_preimage f h.1, fun j => hf (h.2.1 j),
        fun j => splitCertified_treePullback hf (t := next j) (h.2.2 j)⟩

theorem noCut_treePullback (f : V → V) :
    ∀ {t : OperationTree M V}, NoCut t → NoCut (treePullback f t)
  | .leaf, _ => trivial
  | .cut _ _ _, h => h.elim
  | .split _ _ next, h => fun j => noCut_treePullback f (t := next j) (h j)

end Trees

/-! ## 2. Grafting phases -/

section Graft

variable {d : ℕ}

/-- The empty ends of `M`. -/
def emptyEdges (M : RawIncidence) : Set M.Edge := {e | M.edgeForm e = .emptyEnd}

/-- **The graft**: the phase at every edge of `P` is taken from `donor`; every
other phase and every clock is taken from `z`. -/
def graft (M : RawIncidence) (P : Set M.Edge)
    (donor z : Definition73AllEdgeRealAssociatedVariables d M) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  (fun e => if e ∈ P then donor.1 e else z.1 e, z.2)

variable {M : RawIncidence} {P : Set M.Edge}

@[simp] theorem graft_snd (donor z : Definition73AllEdgeRealAssociatedVariables d M) :
    (graft M P donor z).2 = z.2 := rfl

theorem graft_fst_of_mem (donor z : Definition73AllEdgeRealAssociatedVariables d M)
    {e : M.Edge} (h : e ∈ P) : (graft M P donor z).1 e = donor.1 e := ite_eq_left h

theorem graft_fst_of_not_mem (donor z : Definition73AllEdgeRealAssociatedVariables d M)
    {e : M.Edge} (h : e ∉ P) : (graft M P donor z).1 e = z.1 e := ite_eq_right h

/-- Two grafts on the same edges: the outer donor wins. -/
theorem graft_graft (a b z : Definition73AllEdgeRealAssociatedVariables d M) :
    graft M P a (graft M P b z) = graft M P a z := by
  refine Prod.ext (funext fun e => ?_) rfl
  by_cases h : e ∈ P
  · rw [graft_fst_of_mem _ _ h, graft_fst_of_mem _ _ h]
  · rw [graft_fst_of_not_mem _ _ h, graft_fst_of_not_mem _ _ h, graft_fst_of_not_mem _ _ h]

/-- A graft only reads the phases of `z` off `P` and its clocks. -/
theorem graft_eq_of_agree (donor : Definition73AllEdgeRealAssociatedVariables d M)
    {z z' : Definition73AllEdgeRealAssociatedVariables d M}
    (phases : ∀ e, e ∉ P → z.1 e = z'.1 e) (clocks : z.2 = z'.2) :
    graft M P donor z = graft M P donor z' := by
  refine Prod.ext (funext fun e => ?_) clocks
  by_cases h : e ∈ P
  · rw [graft_fst_of_mem _ _ h, graft_fst_of_mem _ _ h]
  · rw [graft_fst_of_not_mem _ _ h, graft_fst_of_not_mem _ _ h, phases e h]

theorem measurable_graft (donor : Definition73AllEdgeRealAssociatedVariables d M) :
    Measurable (graft M P donor) := by
  refine Measurable.prodMk (Measurable.of_eval fun e => ?_) measurable_snd
  by_cases h : e ∈ P
  · simp only [h, ite_true]
    exact measurable_const
  · simp only [h, ite_false]
    exact (measurable_pi_apply e).comp measurable_fst

/-- **Two states with the same clocks and the same phase at every port edge**
(an edge carried by a port of an atom). -/
def PortAgree (M : RawIncidence) (z z' : Definition73AllEdgeRealAssociatedVariables d M) : Prop :=
  z.2 = z'.2 ∧ ∀ p : M.Port, z.1 (M.portEdge p) = z'.1 (M.portEdge p)

theorem PortAgree.symm {z z' : Definition73AllEdgeRealAssociatedVariables d M}
    (h : PortAgree M z z') : PortAgree M z' z :=
  ⟨h.1.symm, fun p => (h.2 p).symm⟩

theorem PortAgree.trans {z z' z'' : Definition73AllEdgeRealAssociatedVariables d M}
    (h : PortAgree M z z') (h' : PortAgree M z' z'') : PortAgree M z z'' :=
  ⟨h.1.trans h'.1, fun p => (h.2 p).trans (h'.2 p)⟩

/-- **A graft on edges without ports keeps every port edge and every clock.** -/
theorem portAgree_graft (noPort : ∀ e ∈ P, ∀ p : M.Port, M.portEdge p ≠ e)
    (donor z : Definition73AllEdgeRealAssociatedVariables d M) :
    PortAgree M (graft M P donor z) z :=
  ⟨rfl, fun p => graft_fst_of_not_mem _ _ fun h => noPort _ h p rfl⟩

/-- An empty end of a well-formed molecule carries no port. -/
theorem portEdge_ne_of_empty {data : MoleculeData} (wf : data.WellFormed)
    {e : data.incidence.Edge} (he : data.incidence.edgeForm e = .emptyEnd)
    (p : data.incidence.Port) : data.incidence.portEdge p ≠ e := by
  intro hp
  have member : p ∈ data.incidence.portsOfEdge e := (data.incidence.mem_portsOfEdge e p).mpr hp
  rw [data.incidence.portsOfEdge_eq_empty_of_emptyEnd wf.emptyEndsHaveNoPorts he] at member
  exact Finset.notMem_empty p member

end Graft

/-! ## 3. Deletions copy the empty ends -/

section Deletion

variable {d : ℕ}

/-- **An O-deletion never removes an empty end**: the four removed edges carry
ports at the deleted atom. -/
theorem not_mem_removedEdges_of_empty {source target : MoleculeData}
    (deletion : ODeletion source target) {e : source.incidence.Edge}
    (he : source.incidence.edgeForm e = .emptyEnd) : e ∉ deletion.site.removedEdges := by
  have noPort := portEdge_ne_of_empty deletion.sourceWellFormed he
  have port : ∀ {side : Side} {edge : source.incidence.Edge},
      source.incidence.EdgeAtAtomOnSide deletion.site.atom side edge → edge ≠ e := by
    rintro side edge ⟨p, _, hp⟩ rfl
    exact noPort p hp
  rw [ODeletionSite.mem_removedEdges_iff]
  rintro (h | h | h | h)
  · exact port deletion.site.first.serial.1 h.symm
  · exact port deletion.site.first.serial.2.1 h.symm
  · exact port deletion.site.second.serial.1 h.symm
  · exact port deletion.site.second.serial.2.1 h.symm

/-- An O-deletion keeps an empty end an empty end. -/
theorem edgeForm_edgeMap_of_empty_step {source target : MoleculeData}
    (deletion : ODeletion source target) {e : source.incidence.Edge}
    (he : source.incidence.edgeForm e = .emptyEnd) :
    target.incidence.edgeForm (deletion.edgeMap e) = .emptyEnd := by
  rw [deletion.survivingEdgeForm_map ⟨e, not_mem_removedEdges_of_empty deletion he⟩]
  exact he

/-- **A deletion prefix keeps every empty end of the source an empty end.** -/
theorem edgeForm_edgeMap_of_empty :
    ∀ {source target : MoleculeData} (trace : ODeletionPrefix source target)
      {e : source.incidence.Edge}, source.incidence.edgeForm e = .emptyEnd →
        target.incidence.edgeForm (trace.edgeMap e) = .emptyEnd
  | _, _, .done _ _, _, he => he
  | _, _, .step first rest, _, he =>
      edgeForm_edgeMap_of_empty rest (edgeForm_edgeMap_of_empty_step first he)

/-- One deletion step commutes with a graft on empty ends. -/
theorem transport_graft_step {source target : MoleculeData} (deletion : ODeletion source target)
    (P : Set source.incidence.Edge) (hP : ∀ e ∈ P, source.incidence.edgeForm e = .emptyEnd)
    (donor s : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    deletion.definition73RealAssociatedStateTransport (graft _ P donor s) =
      graft _ (deletion.edgeMap '' P) (deletion.definition73RealAssociatedStateTransport donor)
        (deletion.definition73RealAssociatedStateTransport s) := by
  refine Prod.ext (funext fun t => ?_) rfl
  obtain ⟨u, rfl⟩ := deletion.edgeMap_upperRepresentative_surjective t
  have hmem : deletion.edgeMap u.1 ∈ deletion.edgeMap '' P ↔ u.1 ∈ P := by
    constructor
    · rintro ⟨e, he, same⟩
      rwa [deletion.edgeMap_eq_of_retained_left
        (not_mem_removedEdges_of_empty deletion (hP e he)) same] at he
    · intro hu
      exact ⟨u.1, hu, rfl⟩
  change deletion.upperRepresentativePhaseTransport (graft _ P donor s).1 (deletion.edgeMap u.1) =
    (graft _ (deletion.edgeMap '' P) (deletion.definition73RealAssociatedStateTransport donor)
      (deletion.definition73RealAssociatedStateTransport s)).1 (deletion.edgeMap u.1)
  rw [deletion.upperRepresentativePhaseTransport_apply_edgeMap]
  by_cases hu : u.1 ∈ P
  · rw [graft_fst_of_mem _ _ hu, graft_fst_of_mem _ _ (hmem.mpr hu)]
    exact (deletion.upperRepresentativePhaseTransport_apply_edgeMap donor.1 u).symm
  · rw [graft_fst_of_not_mem _ _ hu, graft_fst_of_not_mem _ _ (mt hmem.mp hu)]
    exact (deletion.upperRepresentativePhaseTransport_apply_edgeMap s.1 u).symm

/-- **The actual prefix transport commutes with a graft on empty ends**: the
grafted edges go to their images, the donor is transported with the state. -/
theorem stateTransport_graft :
    ∀ {source target : MoleculeData} (trace : ODeletionPrefix source target)
      (P : Set source.incidence.Edge), (∀ e ∈ P, source.incidence.edgeForm e = .emptyEnd) →
      ∀ donor s : Definition73AllEdgeRealAssociatedVariables d source.incidence,
        trace.stateTransport (graft _ P donor s) =
          graft _ (trace.edgeMap '' P) (trace.stateTransport donor) (trace.stateTransport s)
  | _, _, .done _ _, P, _, donor, s => by
      change graft _ P donor s = graft _ ((fun e => e) '' P) donor s
      rw [Set.image_id']
  | _, _, .step first rest, P, hP, donor, s => by
      change rest.stateTransport (first.definition73RealAssociatedStateTransport (graft _ P donor s)) =
        graft _ ((fun e => rest.edgeMap (first.edgeMap e)) '' P)
          (rest.stateTransport (first.definition73RealAssociatedStateTransport donor))
          (rest.stateTransport (first.definition73RealAssociatedStateTransport s))
      rw [transport_graft_step first P hP, stateTransport_graft rest (first.edgeMap '' P)
        (by
          rintro _ ⟨e, he, rfl⟩
          exact edgeForm_edgeMap_of_empty_step first (hP e he)),
        Set.image_image]

/-- The images of the source empty ends carry no port in the target. -/
theorem portEdge_ne_of_mem_image {source target : MoleculeData}
    (trace : ODeletionPrefix source target) {t : target.incidence.Edge}
    (ht : t ∈ trace.edgeMap '' emptyEdges source.incidence) (p : target.incidence.Port) :
    target.incidence.portEdge p ≠ t := by
  obtain ⟨e, he, rfl⟩ := ht
  exact portEdge_ne_of_empty trace.target_wellFormed (edgeForm_edgeMap_of_empty trace he) p

end Deletion

/-! ## 4. The substitutions on the real associated variables -/

section RealVariables

variable {d : ℕ} {source target : MoleculeData}

/-- **The source substitution**: the phase of every empty end of the full
source is replaced by the donor's; every other phase and every clock is kept. -/
def symmSource (hfull : source.IsFull)
    (donor s : Definition73RealAssociatedVariables d source.incidence) :
    Definition73RealAssociatedVariables d source.incidence :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
    (graft source.incidence (emptyEdges source.incidence)
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull donor)
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull s))

/-- **The target substitution**: on the target of a deletion prefix, the phase
at the image of every empty end of the source is replaced by the transported
donor's (which is the donor's phase at that empty end). -/
def symmTarget (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (donor : Definition73RealAssociatedVariables d source.incidence)
    (z : Definition73RealAssociatedVariables d target.incidence) :
    Definition73RealAssociatedVariables d target.incidence :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (trace.target_isFull hfull)).symm
    (graft target.incidence (trace.edgeMap '' emptyEdges source.incidence)
      (trace.stateTransport (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull donor))
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (trace.target_isFull hfull) z))

theorem measurable_symmSource (hfull : source.IsFull)
    (donor : Definition73RealAssociatedVariables d source.incidence) :
    Measurable (symmSource hfull donor) :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm.measurable.comp
    ((measurable_graft _).comp
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable)

theorem measurable_symmTarget (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (donor : Definition73RealAssociatedVariables d source.incidence) :
    Measurable (symmTarget trace hfull donor) :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (trace.target_isFull hfull)).symm.measurable.comp
    ((measurable_graft _).comp
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (trace.target_isFull hfull)).measurable)

/-- The all-edge chart of the source substitution is a graft. -/
theorem chart_symmSource (hfull : source.IsFull)
    (donor s : Definition73RealAssociatedVariables d source.incidence) :
    definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull (symmSource hfull donor s) =
      graft source.incidence (emptyEdges source.incidence)
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull donor)
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull s) :=
  MeasurableEquiv.apply_symm_apply _ _

/-- The all-edge chart of the target substitution is a graft. -/
theorem chart_symmTarget (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (donor : Definition73RealAssociatedVariables d source.incidence)
    (z : Definition73RealAssociatedVariables d target.incidence) :
    definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (trace.target_isFull hfull)
        (symmTarget trace hfull donor z) =
      graft target.incidence (trace.edgeMap '' emptyEdges source.incidence)
        (trace.stateTransport (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull donor))
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (trace.target_isFull hfull) z) :=
  MeasurableEquiv.apply_symm_apply _ _

/-- **The stage map commutes with the substitutions**: deleting O-atoms copies
the empty ends of the source. -/
theorem stageMap_symmSource (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (donor s : Definition73RealAssociatedVariables d source.incidence) :
    stageMap trace hfull (symmSource hfull donor s) =
      symmTarget trace hfull donor (stageMap trace hfull s) := by
  unfold stageMap symmTarget
  rw [chart_symmSource, MeasurableEquiv.apply_symm_apply,
    stateTransport_graft trace (emptyEdges _) (fun _ h => h)]

/-- Two source substitutions: the outer donor wins. -/
theorem symmSource_symmSource (hfull : source.IsFull)
    (donor w s : Definition73RealAssociatedVariables d source.incidence) :
    symmSource hfull donor (symmSource hfull w s) = symmSource hfull donor s := by
  unfold symmSource
  rw [MeasurableEquiv.apply_symm_apply, graft_graft]

/-- The source substitution only reads the clocks and the phases off the empty
ends. -/
theorem symmSource_eq_of_agree (hfull : source.IsFull)
    (donor : Definition73RealAssociatedVariables d source.incidence)
    {s s' : Definition73RealAssociatedVariables d source.incidence}
    (phases : ∀ e, source.incidence.edgeForm e ≠ .emptyEnd →
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull s).1 e =
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull s').1 e)
    (clocks : s.2 = s'.2) :
    symmSource hfull donor s = symmSource hfull donor s' := by
  unfold symmSource
  rw [graft_eq_of_agree (P := emptyEdges _) _ phases clocks]

end RealVariables

/-! ## 5. The symmetrized word -/

section Word

variable {source : InitialGainMolecule} {d : ℕ}

/-- **The symmetrized word**: every original splitting cell `C` becomes
`symmSource hfull donor ⁻¹' C`, every splitting cell `C` of the target tree of
an original branch becomes `symmTarget (trace) hfull donor ⁻¹' C`; the targets,
deletion prefixes and cuts are unchanged. -/
def symmWord (hfull : source.molecule.data.IsFull) (word : Word source d)
    (donor : Definition73RealAssociatedVariables d source.molecule.data.incidence) :
    Word source d where
  preSplit := treePullback (symmSource hfull donor) word.preSplit
  preSplit_noCut := noCut_treePullback _ word.preSplit_noCut
  preSplit_certified :=
    splitCertified_treePullback (measurable_symmSource hfull donor) word.preSplit_certified
  target β := word.target (branchUnpullback _ word.preSplit β)
  trace β := word.trace (branchUnpullback _ word.preSplit β)
  tree β := treePullback (symmTarget (word.trace (branchUnpullback _ word.preSplit β)) hfull donor)
    (word.tree (branchUnpullback _ word.preSplit β))
  tree_certified β := splitCertified_treePullback (measurable_symmTarget _ hfull donor)
    (word.tree_certified (branchUnpullback _ word.preSplit β))

variable (hfull : source.molecule.data.IsFull) (word : Word source d)
  (donor : Definition73RealAssociatedVariables d source.molecule.data.incidence)

/-- **The leaves of the symmetrized word are the leaves of the word.** Along this
equivalence the targets and the deletion prefixes agree definitionally. -/
def symmLeafEquiv : Leaf (symmWord hfull word donor) ≃ Leaf word :=
  Equiv.sigmaCongr (branchPullbackEquiv _ word.preSplit) fun β =>
    branchPullbackEquiv _ (word.tree (branchUnpullback _ word.preSplit β))

@[simp] theorem symmLeafEquiv_apply (leaf : Leaf (symmWord hfull word donor)) :
    symmLeafEquiv hfull word donor leaf =
      ⟨branchUnpullback _ word.preSplit leaf.1, branchUnpullback _ _ leaf.2⟩ := rfl

theorem symmWord_target (leaf : Leaf (symmWord hfull word donor)) :
    (symmWord hfull word donor).target leaf.1 =
      word.target (symmLeafEquiv hfull word donor leaf).1 := rfl

theorem symmWord_trace (leaf : Leaf (symmWord hfull word donor)) :
    (symmWord hfull word donor).trace leaf.1 = word.trace (symmLeafEquiv hfull word donor leaf).1 :=
  rfl

theorem card_leaf_symmWord :
    Fintype.card (Leaf (symmWord hfull word donor)) = Fintype.card (Leaf word) :=
  Fintype.card_congr (symmLeafEquiv hfull word donor)

/-- The inherited gain is the same. -/
theorem inheritedGain_symmWord (leaf : Leaf (symmWord hfull word donor)) :
    inheritedGain (symmWord hfull word donor) leaf =
      inheritedGain word (symmLeafEquiv hfull word donor leaf) := rfl

/-- **The output molecules are the same.** -/
theorem outputMolecule_symmWord (leaf : Leaf (symmWord hfull word donor)) :
    outputMolecule (symmWord hfull word donor) leaf =
      outputMolecule word (symmLeafEquiv hfull word donor leaf) :=
  run_molecule_treePullback _ _ leaf.2 _

/-- **Legality passes to the symmetrized word.** -/
theorem legal_symmWord (leaf : Leaf (symmWord hfull word donor))
    (legal : (symmLeafEquiv hfull word donor leaf).2.Legal
      (initialState (word.target (symmLeafEquiv hfull word donor leaf).1))) :
    leaf.2.Legal (initialState ((symmWord hfull word donor).target leaf.1)) :=
  legal_treePullback _ _ leaf.2 _ legal

/-- The original cell of a symmetrized pre-split branch. -/
theorem cells_symmWord_fst (leaf : Leaf (symmWord hfull word donor)) :
    Branch.cells leaf.1 =
      symmSource hfull donor ⁻¹' Branch.cells (symmLeafEquiv hfull word donor leaf).1 :=
  cells_treePullback _ _ leaf.1

/-- The target cell of a symmetrized target branch. -/
theorem cells_symmWord_snd (leaf : Leaf (symmWord hfull word donor)) :
    Branch.cells leaf.2 =
      symmTarget (word.trace (symmLeafEquiv hfull word donor leaf).1) hfull donor ⁻¹'
        Branch.cells (symmLeafEquiv hfull word donor leaf).2 :=
  cells_treePullback _ _ leaf.2

end Word

/-! ## 6. The cells of the symmetrized word -/

section Cells

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- **The cell of a leaf of the symmetrized word is the preimage of the cell of the
corresponding leaf under the source substitution.** -/
theorem originalCell_symmWord (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d)
    (donor : Definition73RealAssociatedVariables d source.molecule.data.incidence)
    (leaf : Leaf (symmWord input.full word donor)) :
    originalCell input (symmWord input.full word donor) leaf =
      symmSource input.full donor ⁻¹'
        originalCell input word (symmLeafEquiv input.full word donor leaf) := by
  ext s
  change s ∈ Branch.cells leaf.1 ∧
      stageMap ((symmWord input.full word donor).trace leaf.1) input.full s ∈ Branch.cells leaf.2 ↔
    symmSource input.full donor s ∈
        Branch.cells (symmLeafEquiv input.full word donor leaf).1 ∧
      stageMap (word.trace (symmLeafEquiv input.full word donor leaf).1) input.full
          (symmSource input.full donor s) ∈
        Branch.cells (symmLeafEquiv input.full word donor leaf).2
  rw [cells_symmWord_fst, cells_symmWord_snd, stageMap_symmSource]
  rfl

/-- **The cells of the symmetrized word do not see the empty-end coordinates**:
any substitution of the phases of the empty ends of the source keeps a state in
its cell. -/
theorem mem_originalCell_symmWord_subst (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d)
    (donor : Definition73RealAssociatedVariables d source.molecule.data.incidence)
    (leaf : Leaf (symmWord input.full word donor))
    (w s : Definition73RealAssociatedVariables d source.molecule.data.incidence) :
    symmSource input.full w s ∈ originalCell input (symmWord input.full word donor) leaf ↔
      s ∈ originalCell input (symmWord input.full word donor) leaf := by
  rw [originalCell_symmWord, Set.mem_preimage, Set.mem_preimage, symmSource_symmSource]

/-- **Two states with the same clocks and the same phases off the empty ends of
the source lie in the same cells of the symmetrized word.** -/
theorem mem_originalCell_symmWord_iff_of_agree
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (donor : Definition73RealAssociatedVariables d source.molecule.data.incidence)
    (leaf : Leaf (symmWord input.full word donor))
    {s s' : Definition73RealAssociatedVariables d source.molecule.data.incidence}
    (phases : ∀ e, source.molecule.data.incidence.edgeForm e ≠ .emptyEnd →
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full s).1 e =
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full s').1 e)
    (clocks : s.2 = s'.2) :
    s ∈ originalCell input (symmWord input.full word donor) leaf ↔
      s' ∈ originalCell input (symmWord input.full word donor) leaf := by
  rw [originalCell_symmWord, Set.mem_preimage, Set.mem_preimage,
    symmSource_eq_of_agree input.full donor phases clocks]

end Cells

end

end Boltzmann.Estimates.Section92ActualCellSymmetrization
