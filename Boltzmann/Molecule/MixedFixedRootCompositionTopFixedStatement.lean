module

public import Boltzmann.Molecule.MixedFixedRootCompositionStatement
public import Boltzmann.Molecule.Definition814TerminalCutTopCoordinates
public import Boltzmann.Molecule.Section14RootBoundaryGeometry

/-!
# Fixed-top mixed C/O cut composition (Stage B): statement

Locked arXiv:2408.07818v3: Definition 8.3 (cutting), Definition 8.12
(transformation of associated variables), Proposition 8.14, Definition 8.16
and (8.7), Proposition 8.18 (printed pp. 68--74), and the root convention at
the start of Section 14 (printed p. 169): the root line's top end is fixed,
every other end is free.

Stage A composes the regular source of a FULL molecule along a co-spine. A
molecule `M` of Section 14 is not full: its root top end is fixed. Here the
source is any molecule whose fixed ends are all TOP ends, and its native law
is the retained fixed-top kernel. One genuine cut step removes a single
CHILDLESS atom (no bond at any of its bottom ports) as the fixed output, keeps
every other atom in the free output, and recovers the parent state:

  `K_X(fixed) = ∫ K_A(inheritedFixed fixed)(ds) ∫ K_L(copiedBoundaryAt fixed s)(dl) δ(recover(s, l))`.

* The free output `A` keeps all original atoms but the site. Its fixed
  input `inheritedFixed` is the restriction of the whole-cut parameter block
  `generalCutAnchoredParameters` to `A` (`generalCutOutputFixedParameters`);
  only inherited original fixed ends occur there.
* The fixed output `L` is the single childless atom. Its fixed input
  `copiedBoundaryAt` is the SAME whole-cut block restricted to `L`: every new
  copy reads its Definition 8.12 anchor from the complete free state `s`,
  and every inherited original fixed end keeps the supplied value.
* The leaf law is Stage A's one-sided native kernel `fixedSideKernel … .top`;
  the last remaining molecule uses the same kernel (`TopSpine.leaf`).

A childless atom is the lowest atom of every maximal ov-segment through it,
so the cut creates exactly one fixed copy per broken segment, always at a top
port of the site, and no simple pair. Every leaf is therefore a single atom
whose fixed ends are top ends: the one-sided shapes `{2}`, `{3}`, `{4}` (C or
O atoms). A spine never needs mixed-side O `{2}`, `{33A}`, `{44}` or `{33B}`
leaves: every nonempty parent-acyclic molecule has a childless atom, so
`maximalTopSpine` peels any molecule down to one atom. (Peeling from the top
instead would give an intermediate O atom of a broken segment a simple pair,
whose fixed copy sits at a BOTTOM port in the ordered cut, so the fixed
remainder would need a two-sided law.) The root atom may be peeled: its leaf
then carries the inherited root top as an original fixed end, and the free
remainder is full. For a molecule with one atom the spine has no step and
the composition kernel is the canonical native top kernel itself.

This file contains definitions and the target statements only. The
statements `MixedFixedRootCompositionTopFixedStatement` and
`Section14TopFixedStatement` are propositions to be proved; neither is
assumed anywhere. No signed, `L¹`, positive/negative or forest/class
statement is made, and no estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootCompositionTopFixed

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open MoleculeData.GeneralCutAnchorFree RawIncidence.OvSegment.GeneralCutFixedData
open ActualProfileCutTree ActualNativeFreeSpine GeneralCutRawStateRecovery
open RetainedFixedTopDisintegration TerminalCutTopCoordinates
open MixedFixedRootComposition
open scoped ENNReal

noncomputable section

/-! ## The two geometric predicates -/

/-- Every original fixed end is a top end (the Section 14 root convention). -/
def FixedEndsAreTop (data : MoleculeData) : Prop :=
  ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
    data.incidence.IsTopEnd edge

/-- A childless site: every bond at the site is at one of its TOP ports, so
the site is the parent of no atom. -/
def Childless (data : MoleculeData) (site : data.incidence.Atom) : Prop :=
  ∀ port : data.incidence.Port, data.incidence.portAtom port = site →
    data.incidence.edgeForm (data.incidence.portEdge port) = .bond →
      data.incidence.portSide port = .top

/-! ## The Definition 8.12 parameter blocks of the two outputs -/

section Blocks

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom) (d : ℕ)

local notation "Out" side => generalCutOutputData data wf selection side

/-- The whole-cut fixed block is jointly measurable in the supplied
original fixed tuple and the free phases. -/
theorem measurable_generalCutFixedPhaseFromFree_pair :
    Measurable (fun pair : Definition73FixedPhaseConfiguration d data.incidence ×
        Definition73StarPhaseConfiguration d (Out true).incidence =>
      generalCutFixedPhaseFromFree data wf selection d pair.1 pair.2) := by
  apply measurable_pi_lambda
  intro edge
  unfold generalCutFixedPhaseFromFree
  cases generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic selection edge with
  | inl original => exact (measurable_pi_apply original).comp measurable_fst
  | inr block => exact (measurable_pi_apply _).comp measurable_snd

/-- The fixed input of the FREE output: the whole-cut parameter block of
Definition 8.12, built from the supplied original fixed tuple, restricted to
the free output. Every fixed end of the free output is an inherited
original fixed end, so the free phases are never read (they are set to 0). -/
def inheritedFixed (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    Definition73FixedPhaseConfiguration d (Out true).incidence :=
  generalCutOutputFixedParameters data wf selection d true
    (generalCutAnchoredParameters data wf selection d fixed (fun _ => 0, fun _ => 0))

theorem measurable_inheritedFixed : Measurable (inheritedFixed data wf selection d) := by
  have pair := measurable_generalCutFixedPhaseFromFree_pair data wf selection d
  exact (measurable_generalCutOutputFixedParameters data wf selection d true).comp
    (pair.comp (measurable_id.prodMk measurable_const))

/-- The fixed input of the FIXED output: the SAME whole-cut parameter block,
built from the supplied original fixed tuple and the complete free state,
restricted to the fixed output. New copies read their same-class anchors;
inherited original fixed ends keep their supplied values. -/
def copiedBoundaryAt (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d (Out true).incidence) :
    Definition73FixedPhaseConfiguration d (Out false).incidence :=
  generalCutOutputFixedParameters data wf selection d false
    (generalCutAnchoredParameters data wf selection d fixed
      (definition73RestrictStarPhase d _ state.1, state.2))

theorem measurable_copiedBoundaryAt_pair :
    Measurable (fun pair : Definition73FixedPhaseConfiguration d data.incidence ×
        Definition73AllEdgeRealAssociatedVariables d (Out true).incidence =>
      copiedBoundaryAt data wf selection d pair.1 pair.2) := by
  have pair := measurable_generalCutFixedPhaseFromFree_pair data wf selection d
  exact (measurable_generalCutOutputFixedParameters data wf selection d false).comp
    (pair.comp (measurable_fst.prodMk
      ((measurable_definition73RestrictStarPhase d _).comp (measurable_fst.comp measurable_snd))))

/-- **One fixed-top cut step** (Definition 8.16, free before fixed): the
free output's law at its inherited fixed input, then the fixed output's law at
the copied boundary of the SAME free state, then recovery of the complete
parent state (Definition 8.12). -/
def topStepKernel
    (freeKernel : Kernel (Definition73FixedPhaseConfiguration d (Out true).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (Out true).incidence))
    (native : Kernel (Definition73FixedPhaseConfiguration d (Out false).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (Out false).incidence)) :
    Kernel (Definition73FixedPhaseConfiguration d data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  ((freeKernel.comap (inheritedFixed data wf selection d)
      (measurable_inheritedFixed data wf selection d)) ⊗ₖ
    (native.comap (fun pair => copiedBoundaryAt data wf selection d pair.1 pair.2)
      (measurable_copiedBoundaryAt_pair data wf selection d))).map
    (recoverOriginalCutPair data wf selection d)

instance isSFiniteKernel_topStepKernel
    (freeKernel : Kernel (Definition73FixedPhaseConfiguration d (Out true).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (Out true).incidence))
    (native : Kernel (Definition73FixedPhaseConfiguration d (Out false).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (Out false).incidence))
    [IsSFiniteKernel freeKernel] [IsSFiniteKernel native] :
    IsSFiniteKernel (topStepKernel data wf selection d freeKernel native) := by
  unfold topStepKernel
  infer_instance

/-- The step integral: free outer, fixed inner at the copied boundary of the
SAME free state, complete parent state recovered before `Q`. -/
theorem lintegral_topStepKernel
    (freeKernel : Kernel (Definition73FixedPhaseConfiguration d (Out true).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (Out true).incidence))
    (native : Kernel (Definition73FixedPhaseConfiguration d (Out false).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (Out false).incidence))
    [IsSFiniteKernel freeKernel] [IsSFiniteKernel native]
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂topStepKernel data wf selection d freeKernel native fixed) =
      ∫⁻ free, ∫⁻ leaf, Q (recoverOriginalCutPair data wf selection d (free, leaf))
          ∂native (copiedBoundaryAt data wf selection d fixed free)
        ∂freeKernel (inheritedFixed data wf selection d fixed) := by
  unfold topStepKernel
  rw [Kernel.lintegral_map _ (measurable_recoverOriginalCutPair data wf selection d) fixed hQ]
  exact Kernel.lintegral_compProd _ _ fixed
    (f := fun pair => Q (recoverOriginalCutPair data wf selection d pair))
    (hQ.comp (measurable_recoverOriginalCutPair data wf selection d))

end Blocks

/-! ## Fixed-top spines -/

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-- A fixed-top spine on an EXISTING actual cut tree: every cut takes one
childless atom as the fixed output (a leaf) and keeps every other atom in
the free output, which continues. Only geometry is recorded. -/
inductive TopSpine : {data : MoleculeData} → {wf : data.WellFormed} →
    CutTree data wf → Type
  | leaf (data : MoleculeData) (wf : data.WellFormed) : TopSpine (.leaf data wf)
  | peel {data : MoleculeData} {wf : data.WellFormed} (site : data.incidence.Atom)
      (childless : Childless data site)
      (free : CutTree (Out data wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true))
      (next : TopSpine free) :
      TopSpine (CutTree.cut (data := data) (wellFormed := wf) (Finset.univ.erase site) free
        (.leaf _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)))

/-- The composition kernel of a fixed-top spine: the last free molecule and
every single-atom leaf use Stage A's one-sided native top kernel; every node
is the genuine cut step `topStepKernel`. -/
def topSpineKernel {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : TopSpine tree) (d : ℕ) (epsilon : ℝ) :
    Kernel (Definition73FixedPhaseConfiguration d data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  match spine with
  | .leaf data wf => fixedSideKernel data wf (canonicalFamily wf) .top d epsilon
  | .peel site _ _ next =>
      topStepKernel _ _ (Finset.univ.erase site) d (topSpineKernel next d epsilon)
        (fixedSideKernel _ (generalCutOutputData_wellFormed _ _ (Finset.univ.erase site) false)
          (canonicalFamily (generalCutOutputData_wellFormed _ _ (Finset.univ.erase site) false))
          .top d epsilon)

instance isSFiniteKernel_topSpineKernel {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : TopSpine tree) (d : ℕ) (epsilon : ℝ) :
    IsSFiniteKernel (topSpineKernel spine d epsilon) := by
  induction spine with
  | leaf data wf =>
      change IsSFiniteKernel (fixedSideKernel data wf (canonicalFamily wf) .top d epsilon)
      infer_instance
  | peel site childless free next ih =>
      letI := ih
      dsimp only [topSpineKernel]
      infer_instance

/-- The spine has peeled the molecule down to at most one atom. -/
def TopSpine.Complete {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : TopSpine tree) : Prop :=
  match spine with
  | .leaf data _ => data.incidence.atomCount ≤ 1
  | .peel _ _ _ next => TopSpine.Complete next

/-- The number of genuine cut steps of the spine. -/
def TopSpine.steps {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : TopSpine tree) : ℕ :=
  match spine with
  | .leaf _ _ => 0
  | .peel _ _ _ next => TopSpine.steps next + 1

/-! ## The maximal spine of every molecule -/

/-- The first atom of the canonical schedule is childless: a bond at one of
its bottom ports would make it the parent of an earlier atom. -/
theorem canonicalFirst_childless (data : MoleculeData) (wf : data.WellFormed)
    (positive : 0 < data.incidence.atomCount) :
    Childless data ((canonicalSchedule wf).atomAt ⟨0, positive⟩) := by
  intro port atSite bond
  cases side : data.incidence.portSide port with
  | top => rfl
  | bottom =>
      exfalso
      let edge : data.incidence.BondEdge := ⟨data.incidence.portEdge port, bond⟩
      let upper := wf.linePathWellFormed.bondOrientation.portOnSide edge .top
      have parent : data.incidence.Parent ((canonicalSchedule wf).atomAt ⟨0, positive⟩)
          (data.incidence.portAtom upper) :=
        ⟨data.incidence.portEdge port, bond,
          (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, atSite, side, rfl⟩,
          (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨upper, rfl,
            wf.linePathWellFormed.bondOrientation.portSide_portOnSide edge .top,
            wf.linePathWellFormed.bondOrientation.portEdge_portOnSide edge .top⟩⟩
      have earlier := (canonicalSchedule wf).indexOf_lt_of_parent parent
      rw [RawIncidence.Definition73AtomLinearization.indexOf_atomAt] at earlier
      exact Nat.not_lt_zero _ (Fin.lt_def.mp earlier)

/-- Cutting one atom as fixed leaves exactly one atom fewer in the free output. -/
theorem erase_free_atomCount (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom) :
    (Out data wf (Finset.univ.erase site) true).incidence.atomCount + 1 =
      data.incidence.atomCount := by
  have card := Fintype.card_congr
    (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true)
  rw [Identity.card, Fintype.card_subtype] at card
  have filtered : (Finset.univ.filter fun atom : data.incidence.Atom =>
      decide (atom ∈ Finset.univ.erase site) = true) = Finset.univ.erase site := by
    ext atom
    simp
  rw [filtered, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Identity.card] at card
  have positive : 0 < data.incidence.atomCount :=
    (Nat.zero_le site.val.val).trans_lt site.val.isLt
  omega

/-- The maximal fixed-top spine: repeatedly cut the first atom of the
canonical schedule of the current free molecule, until one atom is left. -/
def maximalTopSpine (data : MoleculeData) (wf : data.WellFormed) :
    Σ tree : CutTree data wf, TopSpine tree :=
  if large : 2 ≤ data.incidence.atomCount then
    ⟨CutTree.cut (Finset.univ.erase ((canonicalSchedule wf).atomAt ⟨0, by omega⟩))
        (maximalTopSpine
          (Out data wf (Finset.univ.erase ((canonicalSchedule wf).atomAt ⟨0, by omega⟩)) true)
          (generalCutOutputData_wellFormed data wf
            (Finset.univ.erase ((canonicalSchedule wf).atomAt ⟨0, by omega⟩)) true)).1
        (.leaf _ (generalCutOutputData_wellFormed data wf
          (Finset.univ.erase ((canonicalSchedule wf).atomAt ⟨0, by omega⟩)) false)),
      TopSpine.peel ((canonicalSchedule wf).atomAt ⟨0, by omega⟩)
        (canonicalFirst_childless data wf (by omega)) _
        (maximalTopSpine
          (Out data wf (Finset.univ.erase ((canonicalSchedule wf).atomAt ⟨0, by omega⟩)) true)
          (generalCutOutputData_wellFormed data wf
            (Finset.univ.erase ((canonicalSchedule wf).atomAt ⟨0, by omega⟩)) true)).2⟩
  else ⟨.leaf data wf, .leaf data wf⟩
termination_by data.incidence.atomCount
decreasing_by
  all_goals
    have := erase_free_atomCount data wf ((canonicalSchedule wf).atomAt ⟨0, by omega⟩)
    omega

/-! ## The Section 14 root boundary -/

section Section14

variable (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

/-- The only fixed end of the Section 14 molecule is the root top end. -/
theorem section14RootBoundary_fixedEndsAreTop :
    FixedEndsAreTop (M.section14RootBoundary uniqueRoot connected hasAtom).data := by
  intro edge fixed
  have root := (M.section14RootBoundary_fixed_iff uniqueRoot connected hasAtom edge).mp
    (((M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.mem_fixedEndEdges
      edge).mp fixed)
  apply (M.section14RootBoundary_isEndOnSide_iff uniqueRoot connected hasAtom .top edge).mpr
  rw [root]
  exact (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).2

/-- **The Section 14 composition kernel** `K_B`, on the literal fixed-top
tuple of the root boundary: the maximal fixed-top spine's genuine cut steps,
single-atom one-sided leaves and recovery maps. It is not defined through the
retained fixed-top kernel of the root boundary itself. -/
def section14TopFixedKernel (d : ℕ) (epsilon : ℝ) :
    Kernel (FixedTopPhase d (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d
        (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence) :=
  (topSpineKernel (maximalTopSpine _
      (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed).2 d epsilon).comap
    (fixedTopToAllFixed _ (section14RootBoundary_fixedEndsAreTop M uniqueRoot connected hasAtom))
    (measurable_fixedTopToAllFixed _ _)

instance isSFiniteKernel_section14TopFixedKernel (d : ℕ) (epsilon : ℝ) :
    IsSFiniteKernel (section14TopFixedKernel M uniqueRoot connected hasAtom d epsilon) := by
  unfold section14TopFixedKernel
  infer_instance

end Section14

/-! ## The target statements -/

/-- **Target (Propositions 8.14 and 8.18 for a fixed-top source, every fixed
tuple).** For every fixed-top spine of a molecule whose fixed ends are all
top ends, at every dimension, positive epsilon, schedule and presentation
family of the source, and EVERY supplied fixed tuple, the spine's
composition kernel equals the source's retained fixed-top kernel. This is the
proposition to be proved; it is not assumed by any declaration. -/
def MixedFixedRootCompositionTopFixedStatement : Prop :=
  ∀ {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : TopSpine tree), FixedEndsAreTop data →
    ∀ (d : ℕ) (epsilon : ℝ), 0 < epsilon →
    ∀ (schedule : data.incidence.Definition73AtomLinearization)
      (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (fixed : Definition73FixedPhaseConfiguration d data.incidence),
      topSpineKernel spine d epsilon fixed =
        retainedFixedTopKernel schedule wf.linePathWellFormed presentations epsilon
          (fun edge => fixed ⟨edge.1.1, edge.2⟩)

/-- **Target for the Section 14 row.** For every root boundary of Section 14,
the maximal spine is complete, and the composition kernel `K_B` equals the
retained fixed-top kernel of the root boundary for EVERY schedule and
presentation family (in particular the canonical last schedule and the
canonical presentations), at every positive epsilon. The whole joint
measures with native fixed-top volume then agree. -/
def Section14TopFixedStatement : Prop :=
  ∀ (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom),
    (maximalTopSpine _ (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed).2.Complete ∧
    ∀ (d : ℕ) (epsilon : ℝ), 0 < epsilon →
    ∀ (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
      (presentations :
        (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily),
      section14TopFixedKernel M uniqueRoot connected hasAtom d epsilon =
        retainedFixedTopKernel schedule
          (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.linePathWellFormed
          presentations epsilon

end

end Boltzmann.Molecule.MixedFixedRootCompositionTopFixed
