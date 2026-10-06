module

public import Boltzmann.Molecule.Definition75SmallestOAtomRemovalBoundary

/-!
# Proposition 7.5: the inherited schedule after deleting the smallest O atom

Locked source: arXiv:2408.07818v3, Proposition 7.5, proof part 3,
printed pages 65--67.

This module continues the exact smallest-O deletion boundary.  It
removes the zero source-schedule coordinate, transports every retained atom
through the canonical O-deletion equivalence, and proves that the resulting
target enumeration is still a Definition-7.3 atom linearization.  The key
local point is stronger than general O-deletion parent reflection: because
the deleted atom is the smallest scheduled atom, its two lower edges are
free, so a target parent bond cannot be one of the two splice replacements.
Consequently every single target parent step reflects to one single retained
source parent step.

The final API freezes the target `atomAt`, `indexOf`, chronological `Before`,
and layer-compatibility formulas.  It does not construct a C-atom deletion,
transport real atom times, split or reindex the integration domain, compare
trajectory indicators, prove equations (7.13)/(7.15), or prove Proposition
7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace Definition75SmallestOAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestOAtomRemovalInput source)

local notation "target" => input.deletionResult.target
local notation "deletion" => input.deletionResult.deletion

/-- The source atom count is literally the successor of the deletion target
atom count.  This is the non-truncated form of the one-atom count law. -/
theorem deletionTarget_atomCount_add_one :
    (target).incidence.atomCount + 1 = source.incidence.atomCount := by
  rw [input.deletionTarget_atomCount]
  have hpositive : 0 < source.incidence.atomCount := by
    exact Nat.zero_lt_of_lt input.index.isLt
  omega

/-- The exact order isomorphism from target indices to source indices other
than the deleted zero coordinate.  Its underlying numerical formula is
`i |-> i + 1`; the subtype remembers exclusion of the literal source index
stored by the input. -/
def positiveSourceIndexOrderIso :
    Fin (target).incidence.atomCount ≃o
      {index : Fin source.incidence.atomCount // index ≠ input.index} where
  toFun index :=
    ⟨⟨index.1 + 1, by
        rw [← input.deletionTarget_atomCount_add_one]
        exact Nat.succ_lt_succ index.isLt⟩,
      by
        intro heq
        have hval := congrArg Fin.val heq
        simp only at hval
        rw [input.index_zero] at hval
        omega⟩
  invFun index :=
    ⟨index.1.1 - 1, by
      have hlt := index.1.isLt
      have hcount := input.deletionTarget_atomCount_add_one
      have hne : index.1.1 ≠ 0 := by
        intro hzero
        have hval : index.1.1 = input.index.1 :=
          hzero.trans input.index_zero.symm
        exact index.2 (Fin.ext hval)
      omega⟩
  left_inv index := by
    apply Fin.ext
    simp only
    omega
  right_inv index := by
    apply Subtype.ext
    apply Fin.ext
    have hne : index.1.1 ≠ 0 := by
      intro hzero
      have hval : index.1.1 = input.index.1 :=
        hzero.trans input.index_zero.symm
      exact index.2 (Fin.ext hval)
    simp only
    omega
  map_rel_iff' := by
    intro first second
    change first.1 + 1 ≤ second.1 + 1 ↔ first.1 ≤ second.1
    omega

@[simp]
theorem positiveSourceIndexOrderIso_apply_val
    (index : Fin (target).incidence.atomCount) :
    ((input.positiveSourceIndexOrderIso index).1).1 = index.1 + 1 :=
  rfl

@[simp]
theorem positiveSourceIndexOrderIso_symm_apply_val
    (index : {index : Fin source.incidence.atomCount //
      index ≠ input.index}) :
    (input.positiveSourceIndexOrderIso.symm index).1 = index.1.1 - 1 :=
  rfl

/-- The deletion certificate's removed atom is exactly the source schedule
atom at the stored zero coordinate. -/
@[simp]
theorem deletionResult_deletedAtom :
    (deletion).site.atom = input.schedule.atomAt input.index := by
  rw [input.deletionResult_site, input.site_atom,
    input.currentAtom_eq_atomAt]

/-- Source schedule indices other than zero are exactly the retained source
atom carrier of the canonical deletion. -/
def scheduledRetainedAtomEquiv :
    {index : Fin source.incidence.atomCount // index ≠ input.index} ≃
      RetainedODeletionAtom (deletion).site :=
  input.schedule.atomAt.subtypeEquiv (fun index => by
    constructor
    · intro hindex hatom
      apply hindex
      apply input.schedule.atomAt.injective
      simpa only [input.deletionResult_deletedAtom] using hatom
    · intro hatom hindex
      apply hatom
      rw [hindex, input.deletionResult_deletedAtom])

@[simp]
theorem scheduledRetainedAtomEquiv_apply_val
    (index : {index : Fin source.incidence.atomCount //
      index ≠ input.index}) :
    (input.scheduledRetainedAtomEquiv index).1 =
      input.schedule.atomAt index.1 :=
  rfl

@[simp]
theorem scheduledRetainedAtomEquiv_symm_apply_val
    (atom : RetainedODeletionAtom (deletion).site) :
    ((input.scheduledRetainedAtomEquiv.symm atom).1).1 =
      (input.schedule.indexOf atom.1).1 :=
  rfl

/-- The retained source index of a target atom, before deleting the zero
coordinate from its numerical schedule. -/
def retainedSourceIndex (atom : (target).incidence.Atom) :
    {index : Fin source.incidence.atomCount // index ≠ input.index} :=
  input.scheduledRetainedAtomEquiv.symm ((deletion).atomEquiv.symm atom)

@[simp]
theorem retainedSourceIndex_val (atom : (target).incidence.Atom) :
    (input.retainedSourceIndex atom).1 =
      input.schedule.indexOf ((deletion).atomEquiv.symm atom).1 :=
  rfl

/-- The exact target atom enumeration obtained by deleting the source zero
coordinate and applying the canonical retained-atom equivalence. -/
def inheritedTargetAtomEquiv :
    Fin (target).incidence.atomCount ≃ (target).incidence.Atom :=
  input.positiveSourceIndexOrderIso.toEquiv |>.trans
    input.scheduledRetainedAtomEquiv |>.trans (deletion).atomEquiv

@[simp]
theorem inheritedTargetAtomEquiv_apply
    (index : Fin (target).incidence.atomCount) :
    input.inheritedTargetAtomEquiv index =
      (deletion).atomEquiv
        (input.scheduledRetainedAtomEquiv
          (input.positiveSourceIndexOrderIso index)) :=
  rfl

@[simp]
theorem positiveSourceIndexOrderIso_inheritedTargetAtomEquiv_symm
    (atom : (target).incidence.Atom) :
    input.positiveSourceIndexOrderIso
        (input.inheritedTargetAtomEquiv.symm atom) =
      input.retainedSourceIndex atom := by
  change input.positiveSourceIndexOrderIso
      (input.positiveSourceIndexOrderIso.symm
        (input.retainedSourceIndex atom)) = input.retainedSourceIndex atom
  exact input.positiveSourceIndexOrderIso.apply_symm_apply _

/-- Every target atom-side incidence has an exact source incidence over the
retained preimage atom and a source edge mapping to the target edge. -/
private theorem exists_source_edgeAtAtomOnSide
    (atom : (target).incidence.Atom) (side : Side)
    (edge : (target).incidence.Edge)
    (hincidence : (target).incidence.EdgeAtAtomOnSide atom side edge) :
    ∃ sourceEdge : source.incidence.Edge,
      source.incidence.EdgeAtAtomOnSide
          ((deletion).atomEquiv.symm atom).1 side sourceEdge ∧
        (deletion).edgeMap sourceEdge = edge := by
  rw [(target).incidence.edgeAtAtomOnSide_iff] at hincidence
  rcases hincidence with
    ⟨targetPort, hPortAtom, hPortSide, hPortEdge⟩
  let retainedPort : RetainedODeletionPort (deletion).site :=
    (deletion).portEquiv.symm targetPort
  refine ⟨source.incidence.portEdge retainedPort.1, ?_, ?_⟩
  · rw [source.incidence.edgeAtAtomOnSide_iff]
    refine ⟨retainedPort.1, ?_, ?_, rfl⟩
    · have hSubtype :
          (⟨source.incidence.portAtom retainedPort.1, retainedPort.2⟩ :
            RetainedODeletionAtom (deletion).site) =
              (deletion).atomEquiv.symm atom := by
        apply (deletion).atomEquiv.injective
        calc
          (deletion).atomEquiv
                ⟨source.incidence.portAtom retainedPort.1,
                  retainedPort.2⟩ =
              (target).incidence.portAtom
                ((deletion).portEquiv retainedPort) :=
            ((deletion).portAtom_map retainedPort).symm
          _ = (target).incidence.portAtom targetPort := by
            simp [retainedPort]
          _ = atom := hPortAtom
          _ = (deletion).atomEquiv ((deletion).atomEquiv.symm atom) := by
            simp
      exact congrArg Subtype.val hSubtype
    · calc
        source.incidence.portSide retainedPort.1 =
            (target).incidence.portSide
              ((deletion).portEquiv retainedPort) :=
          ((deletion).portSide_map retainedPort).symm
        _ = (target).incidence.portSide targetPort := by
          simp [retainedPort]
        _ = side := hPortSide
  · calc
      (deletion).edgeMap (source.incidence.portEdge retainedPort.1) =
          (target).incidence.portEdge
            ((deletion).portEquiv retainedPort) :=
        ((deletion).portEdge_map retainedPort).symm
      _ = (target).incidence.portEdge targetPort := by
        simp [retainedPort]
      _ = edge := hPortEdge

/-- For the smallest-O deletion, one target parent step reflects to one
retained source parent step.  General O-deletion only reflects a replacement
bond to a two-step path through the deleted atom; here both lower splice
edges are already proved free, so neither replacement can be a bond. -/
theorem deletionTarget_parent_reflects
    {targetParent targetChild : (target).incidence.Atom}
    (hparent : (target).incidence.Parent targetParent targetChild) :
    source.incidence.Parent
      ((deletion).atomEquiv.symm targetParent).1
      ((deletion).atomEquiv.symm targetChild).1 := by
  rcases hparent with ⟨targetEdge, htargetVia⟩
  obtain ⟨bottomLift, hbottom, hbottomMap⟩ :=
    input.exists_source_edgeAtAtomOnSide targetParent .bottom targetEdge
      htargetVia.2.1
  obtain ⟨topLift, htop, htopMap⟩ :=
    input.exists_source_edgeAtAtomOnSide targetChild .top targetEdge
      htargetVia.2.2
  rcases ((deletion).edgeMap_eq_iff bottomLift topLift).mp
      (hbottomMap.trans htopMap.symm) with
    hsame | hfirst | hsecond
  · subst topLift
    exact ⟨bottomLift,
      input.wellFormed.linePathWellFormed
        |>.edgeForm_eq_bond_of_bottom_top_incidence hbottom htop,
      hbottom, htop⟩
  · have hmap : (deletion).edgeMap bottomLift =
        (deletion).firstReplacement := by
      have hcases : bottomLift = (deletion).site.first.lower ∨
          bottomLift = (deletion).site.first.upper := by
        simpa [OStrandAt.edges] using hfirst.1
      rcases hcases with hcases | hcases
      · simpa only [hcases] using (deletion).edgeMap_first_lower
      · simpa only [hcases] using (deletion).edgeMap_first_upper
    have hreplacementBond :
        (target).incidence.edgeForm (deletion).firstReplacement = .bond := by
      rw [← hmap, hbottomMap]
      exact htargetVia.1
    have hlowerBond :=
      ((deletion).firstReplacement_isBond_iff.mp hreplacementBond).1
    rw [input.deletionResult_site] at hlowerBond
    rw [input.site_first_lower_is_free] at hlowerBond
    contradiction
  · have hmap : (deletion).edgeMap bottomLift =
        (deletion).secondReplacement := by
      have hcases : bottomLift = (deletion).site.second.lower ∨
          bottomLift = (deletion).site.second.upper := by
        simpa [OStrandAt.edges] using hsecond.1
      rcases hcases with hcases | hcases
      · simpa only [hcases] using (deletion).edgeMap_second_lower
      · simpa only [hcases] using (deletion).edgeMap_second_upper
    have hreplacementBond :
        (target).incidence.edgeForm (deletion).secondReplacement = .bond := by
      rw [← hmap, hbottomMap]
      exact htargetVia.1
    have hlowerBond :=
      ((deletion).secondReplacement_isBond_iff.mp hreplacementBond).1
    rw [input.deletionResult_site] at hlowerBond
    rw [input.site_second_lower_is_free] at hlowerBond
    contradiction

/-- Every nonempty target ancestor path reflects, step for step, to a
nonempty source ancestor path between the retained preimages. -/
theorem deletionTarget_precedes_reflects
    {targetChild targetParent : (target).incidence.Atom}
    (hprecedes : (target).incidence.Precedes targetChild targetParent) :
    source.incidence.Precedes
      ((deletion).atomEquiv.symm targetChild).1
      ((deletion).atomEquiv.symm targetParent).1 := by
  change Relation.TransGen (target).incidence.Parent
      targetParent targetChild at hprecedes
  change Relation.TransGen source.incidence.Parent
      ((deletion).atomEquiv.symm targetParent).1
      ((deletion).atomEquiv.symm targetChild).1
  induction hprecedes using Relation.TransGen.trans_induction_on with
  | single hparent =>
      exact Relation.TransGen.single
        (input.deletionTarget_parent_reflects hparent)
  | trans _ _ ihFirst ihSecond =>
      exact ihFirst.trans ihSecond

/-- The literal inherited target Definition-7.3 schedule. -/
def inheritedTargetSchedule :
    (target).incidence.Definition73AtomLinearization where
  atomAt := input.inheritedTargetAtomEquiv
  index_lt_of_precedes := by
    intro child parent hprecedes
    apply (input.positiveSourceIndexOrderIso.lt_iff_lt).mp
    rw [input.positiveSourceIndexOrderIso_inheritedTargetAtomEquiv_symm,
      input.positiveSourceIndexOrderIso_inheritedTargetAtomEquiv_symm]
    change (input.retainedSourceIndex child).1 <
      (input.retainedSourceIndex parent).1
    rw [input.retainedSourceIndex_val, input.retainedSourceIndex_val]
    exact input.schedule.indexOf_lt_of_precedes
      (input.deletionTarget_precedes_reflects hprecedes)

@[simp]
theorem inheritedTargetSchedule_atomAt
    (index : Fin (target).incidence.atomCount) :
    input.inheritedTargetSchedule.atomAt index =
      (deletion).atomEquiv
        (input.scheduledRetainedAtomEquiv
          (input.positiveSourceIndexOrderIso index)) :=
  rfl

/-- Pulling an inherited target atom back through deletion recovers exactly
the source-schedule atom at the corresponding positive source index. -/
@[simp]
theorem atomEquiv_symm_inheritedTargetSchedule_atomAt
    (index : Fin (target).incidence.atomCount) :
    ((deletion).atomEquiv.symm
      (input.inheritedTargetSchedule.atomAt index)).1 =
        input.schedule.atomAt
          (input.positiveSourceIndexOrderIso index).1 := by
  simp only [input.inheritedTargetSchedule_atomAt,
    Equiv.symm_apply_apply, input.scheduledRetainedAtomEquiv_apply_val]

/-- Exact inverse-coordinate formula before forgetting the retained-index
subtype. -/
@[simp]
theorem positiveSourceIndexOrderIso_inheritedTargetSchedule_indexOf
    (atom : (target).incidence.Atom) :
    input.positiveSourceIndexOrderIso
        (input.inheritedTargetSchedule.indexOf atom) =
      input.retainedSourceIndex atom :=
  input.positiveSourceIndexOrderIso_inheritedTargetAtomEquiv_symm atom

/-- Exact numerical inverse-coordinate formula: each target coordinate is
the corresponding source coordinate minus its deleted zero coordinate. -/
@[simp]
theorem inheritedTargetSchedule_indexOf_add_one
    (atom : (target).incidence.Atom) :
    (input.inheritedTargetSchedule.indexOf atom).1 + 1 =
      (input.schedule.indexOf ((deletion).atomEquiv.symm atom).1).1 := by
  have h := congrArg (fun index => index.1.1)
    (input.positiveSourceIndexOrderIso_inheritedTargetSchedule_indexOf atom)
  simpa only [input.positiveSourceIndexOrderIso_apply_val,
    input.retainedSourceIndex_val] using h

/-- The inherited target chronological order is exactly the source order
restricted to retained atoms. -/
theorem inheritedTargetSchedule_before_iff
    (first second : (target).incidence.Atom) :
    input.inheritedTargetSchedule.Before first second ↔
      input.schedule.Before
        ((deletion).atomEquiv.symm first).1
        ((deletion).atomEquiv.symm second).1 := by
  change input.inheritedTargetSchedule.indexOf first <
      input.inheritedTargetSchedule.indexOf second ↔
    input.schedule.indexOf ((deletion).atomEquiv.symm first).1 <
      input.schedule.indexOf ((deletion).atomEquiv.symm second).1
  rw [← input.positiveSourceIndexOrderIso.lt_iff_lt]
  rw [input.positiveSourceIndexOrderIso_inheritedTargetSchedule_indexOf,
    input.positiveSourceIndexOrderIso_inheritedTargetSchedule_indexOf]
  rfl

/-- Source layer compatibility descends exactly to the inherited target
schedule, using the canonical deletion's atom-layer transport law. -/
theorem inheritedTargetSchedule_layerCompatible
    (hsource : input.schedule.LayerCompatible source.layers) :
    input.inheritedTargetSchedule.LayerCompatible (target).layers := by
  intro first second hindex
  have hpositive :
      (input.positiveSourceIndexOrderIso first).1 ≤
        (input.positiveSourceIndexOrderIso second).1 := by
    exact input.positiveSourceIndexOrderIso.monotone hindex
  have hsourceLayer := hsource hpositive
  let firstRetained : RetainedODeletionAtom (deletion).site :=
    input.scheduledRetainedAtomEquiv
      (input.positiveSourceIndexOrderIso first)
  let secondRetained : RetainedODeletionAtom (deletion).site :=
    input.scheduledRetainedAtomEquiv
      (input.positiveSourceIndexOrderIso second)
  have hfirstLayer :
      ((target).layers.atomLayer
        ((deletion).atomEquiv firstRetained)).1 =
          (source.layers.atomLayer firstRetained.1).1 := by
    simpa only [AtomLayer.val_cast] using congrArg Subtype.val
      ((deletion).atomLayer_map firstRetained)
  have hsecondLayer :
      ((target).layers.atomLayer
        ((deletion).atomEquiv secondRetained)).1 =
          (source.layers.atomLayer secondRetained.1).1 := by
    simpa only [AtomLayer.val_cast] using congrArg Subtype.val
      ((deletion).atomLayer_map secondRetained)
  change ((target).layers.atomLayer
      (input.inheritedTargetSchedule.atomAt first)).1 ≤
    ((target).layers.atomLayer
      (input.inheritedTargetSchedule.atomAt second)).1
  rw [input.inheritedTargetSchedule_atomAt,
    input.inheritedTargetSchedule_atomAt, hfirstLayer, hsecondLayer]
  simpa only [firstRetained, secondRetained,
    input.scheduledRetainedAtomEquiv_apply_val] using hsourceLayer

end Definition75SmallestOAtomRemovalInput

end

end Boltzmann.Molecule
