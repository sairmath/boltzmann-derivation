module

public import Boltzmann.Estimates.Section14NextCutInheritedOther

/-!
# Actual coverage of the continued ALL-fixed Other coordinates

Free inherited tops cannot share a source fixed BOTTOM's frozen owner.
Conversely an unpinned next native line cannot descend from any source
fixed owner: the inherited fixed BOTTOM survives and its literal true TOP
decoder would pin that line. These are the two coverage facts required by
the physical14.28/P6.1/Theorem1 scalar-one complementary-volume chart.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutOtherCoverage

open Classical Definition812OrderedCut
open RawIncidence.OvSegment GeneralCutRaw GeneralCutLinePath GeneralCutFixedData GeneralCutInheritedEnds
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates
open TerminalOutputComplementTop Section14FirstCutComplementLines
open Section14FirstCutFrozenLines Section14NextCutFixedReadbackGeometry

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)

local notation "S" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf S)
local notation "Out" => MoleculeData.incidence (generalCutOutputData data wf S false)

private theorem free_top_unpinned
    (frozen : ∀ edge : Definition73FixedEdge data.incidence,
      data.incidence.IsBottomEnd edge.val → ∀ port : data.incidence.Port,
        data.incidence.atomKind (data.incidence.portAtom port) = .C →
          data.incidence.lineOfEdge (data.incidence.portEdge port) ≠ data.incidence.lineOfEdge edge.val)
    (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C)
    (original : data.incidence.TopEnd) (nonfixed : original.val ∉ data.incidence.fixedEndEdges)
    (allocated : decide (GeneralCutEdgeFree data wf S
      (generalCutTopEndEmbedding hp ha S original).val) = true) :
    data.incidence.lineOfEdge original.val ∉
      Set.range (fun edge : Definition73FixedEdge data.incidence => data.incidence.lineOfEdge edge.val) := by
  rintro ⟨edge, equal⟩
  change data.incidence.lineOfEdge edge.val = data.incidence.lineOfEdge original.val at equal
  have member := (data.incidence.mem_endEdges edge.val).mpr
    (Or.inr (Or.inl ((data.incidence.mem_fixedEndEdges edge.val).mp edge.property)))
  rw [← data.incidence.bottomEndEdges_union_topEndEdges hp] at member
  rcases Finset.mem_union.mp member with bottom | top
  · have form := (data.incidence.mem_fixedEndEdges edge.val).mp edge.property
    have bottomNonempty : data.incidence.edgeForm
        ((hp).lineEnds.bottomEndOf (data.incidence.lineOfEdge edge.val)).val ≠ .emptyEnd := by
      rw [(hp).lineEnds.bottomEndOf_lineOfEdge ⟨edge.val, bottom⟩, form]
      simp
    have topNonempty := ((hp).exists_traversal_of_bottom_not_emptyEnd _ bottomNonempty).1
    rw [equal, (hp).lineEnds.topEndOf_lineOfEdge original] at topNonempty
    obtain ⟨q, qMember, _qSide⟩ : ∃ q : data.incidence.Port,
        q ∈ data.incidence.portsOfEdge original.val ∧ data.incidence.portSide q = .top := by
      rcases (data.incidence.isTopEnd_iff _).mp original.property with ⟨_, empty | port⟩
      · exact False.elim (topNonempty empty)
      · exact port
    have qEdge := (data.incidence.mem_portsOfEdge _ _).mp qMember
    have qRead : (Whole).portEdge q = (generalCutTopEndEmbedding hp ha S original).val :=
      (generalCutRetainedEnd_portEdge_iff hp ha S
        ⟨original.val, ((data.incidence.isTopEnd_iff _).mp original.property).1⟩ q).mpr qEdge
    have chosen := (of_decide_eq_true allocated) q qRead
    have kind : data.incidence.atomKind (data.incidence.portAtom q) = .C := by
      rw [Finset.mem_singleton.mp chosen]
      exact selectedC
    exact frozen edge bottom q kind (by rw [qEdge]; exact equal.symm)
  · have read := (hp).lineEnds.topEndOf_lineOfEdge ⟨edge.val, top⟩
    rw [equal, (hp).lineEnds.topEndOf_lineOfEdge original] at read
    have literal := congrArg (fun top : data.incidence.TopEnd => top.val) read
    exact nonfixed (literal.symm ▸ edge.property)

private theorem inherited_bottom_survives
    (frozen : ∀ edge : Definition73FixedEdge data.incidence,
      data.incidence.IsBottomEnd edge.val → ∀ port : data.incidence.Port,
        data.incidence.atomKind (data.incidence.portAtom port) = .C →
          data.incidence.lineOfEdge (data.incidence.portEdge port) ≠ data.incidence.lineOfEdge edge.val)
    (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C)
    (original : Definition73FixedEdge data.incidence) (bottom : data.incidence.IsBottomEnd original.val) :
    ∃ edge : Definition73FixedEdge Out,
      generalCutFixedEdgeEquiv hp ha S (generalCutOutputFixedEdge data wf S false edge) = Sum.inl original := by
  let whole := (generalCutFixedEdgeEquiv hp ha S).symm (Sum.inl original)
  have named := generalCutFixedEdgeEquiv_symm_original_val hp ha S original
  have form := (data.incidence.mem_fixedEndEdges original.val).mp original.property
  obtain ⟨p, pMember, _pSide⟩ : ∃ p : data.incidence.Port,
      p ∈ data.incidence.portsOfEdge original.val ∧ data.incidence.portSide p = .bottom := by
    rcases (data.incidence.isBottomEnd_iff _).mp bottom with ⟨_, empty | port⟩
    · rw [form] at empty
      cases empty
    · exact port
  have pEdge := (data.incidence.mem_portsOfEdge _ _).mp pMember
  have retained := (generalCutRetainedEnd_portEdge_iff hp ha S
    ⟨original.val, ((data.incidence.isBottomEnd_iff _).mp bottom).1⟩ p).mpr pEdge
  have pRead : (Whole).portEdge p = whole.val := by
    rw [named]
    exact retained
  have nonfree : ¬ GeneralCutEdgeFree data wf S whole.val := by
    intro free
    have chosen := free p pRead
    have kind : data.incidence.atomKind (data.incidence.portAtom p) = .C := by
      rw [Finset.mem_singleton.mp chosen]
      exact selectedC
    exact frozen original bottom p kind (by rw [pEdge])
  have wholeMem := (generalCutOutput_edge_mem_iff data wf S false whole.val).mpr (decide_eq_false nonfree)
  let r := generalCutOutputRealization data wf S false
  let retainedEdge : ComponentRestrictionEdge (generalCutData data wf S)
      (generalCutOutputComponents data wf S false) := ⟨whole.val, wholeMem⟩
  have fixed : r.edgeEquiv retainedEdge ∈ (Out).fixedEndEdges := by
    rw [RawIncidence.mem_fixedEndEdges, r.edgeForm_map]
    exact ((Whole).mem_fixedEndEdges whole.val).mp whole.property
  let edge : Definition73FixedEdge Out := ⟨r.edgeEquiv retainedEdge, fixed⟩
  have read : generalCutOutputFixedEdge data wf S false edge = whole := by
    apply Subtype.ext
    change (r.edgeEquiv.symm (r.edgeEquiv retainedEdge)).val = whole.val
    rw [Equiv.symm_apply_apply]
  refine ⟨edge, ?_⟩
  rw [read]
  exact (generalCutFixedEdgeEquiv hp ha S).apply_symm_apply (Sum.inl original)

/-- Every free-allocated complementary TOP comes from the actual source
ALL-fixed Other carrier, including the unchanged empty-line convention. -/
theorem next_free_original_top_unpinned
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (nextSchedule : (generalCutOutputData data wf S false).incidence.Definition73AtomLinearization)
    (nextLast : Fin (generalCutOutputData data wf S false).incidence.atomCount)
    (selectedC : (generalCutOutputData data wf S false).incidence.atomKind (nextSchedule.atomAt nextLast) = .C) :
    let source := generalCutOutputData data wf S false
    let sourceWf := generalCutOutputData_wellFormed data wf S false
    ∀ original : source.incidence.TopEnd,
      original.val ∉ source.incidence.fixedEndEdges →
      decide (GeneralCutEdgeFree source sourceWf {nextSchedule.atomAt nextLast}
        (generalCutTopEndEmbedding sourceWf.linePathWellFormed sourceWf.parentAcyclic
          {nextSchedule.atomAt nextLast} original).val) = true →
      source.incidence.lineOfEdge original.val ∉
        Set.range (fun edge : Definition73FixedEdge source.incidence => source.incidence.lineOfEdge edge.val) := by
  dsimp only
  exact free_top_unpinned (generalCutOutputData data wf S false)
    (generalCutOutputData_wellFormed data wf S false) nextSchedule nextLast
    (actual_collision_port_avoids_fixed_bottom data wf schedule last hlast fixedAreTop) selectedC

/-- Every OWN next unpinned native line inherits a source ALL-fixed
unpinned TOP. Literal fixed-BOTTOM survival proves coverage, not cardinality. -/
theorem next_other_top_inherited_unpinned
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (nextSchedule : (generalCutOutputData data wf S false).incidence.Definition73AtomLinearization)
    (nextLast : Fin (generalCutOutputData data wf S false).incidence.atomCount)
    (selectedC : (generalCutOutputData data wf S false).incidence.atomKind (nextSchedule.atomAt nextLast) = .C) :
    let source := generalCutOutputData data wf S false
    let sourceWf := generalCutOutputData_wellFormed data wf S false
    let target := generalCutOutputData source sourceWf {nextSchedule.atomAt nextLast} false
    let targetWf := generalCutOutputData_wellFormed source sourceWf {nextSchedule.atomAt nextLast} false
    ∀ line : {line : target.incidence.Line //
      line ∉ Set.range (fun edge : Definition73FixedEdge target.incidence => target.incidence.lineOfEdge edge.val)},
    ∃ original : source.incidence.TopEnd,
      source.incidence.lineOfEdge original.val ∉
        Set.range (fun edge : Definition73FixedEdge source.incidence => source.incidence.lineOfEdge edge.val) ∧
      ((generalCutOutputRealization source sourceWf {nextSchedule.atomAt nextLast} false).topEndEquiv.symm
        (targetWf.linePathWellFormed.lineEnds.topEndOf line.val)).val =
          generalCutTopEndEmbedding sourceWf.linePathWellFormed sourceWf.parentAcyclic
            {nextSchedule.atomAt nextLast} original ∧
      decide (GeneralCutEdgeFree source sourceWf {nextSchedule.atomAt nextLast}
        (generalCutTopEndEmbedding sourceWf.linePathWellFormed sourceWf.parentAcyclic
          {nextSchedule.atomAt nextLast} original).val) = false := by
  dsimp only
  intro line
  let source := generalCutOutputData data wf S false
  let sourceWf := generalCutOutputData_wellFormed data wf S false
  let target := generalCutOutputData source sourceWf {nextSchedule.atomAt nextLast} false
  let targetWf := generalCutOutputData_wellFormed source sourceWf {nextSchedule.atomAt nextLast} false
  let r := generalCutOutputRealization source sourceWf {nextSchedule.atomAt nextLast} false
  obtain ⟨original, nonfixed, inherited, allocated⟩ :=
    remainder_other_top_inherited source sourceWf nextSchedule nextLast line
  refine ⟨original, ?_, inherited, allocated⟩
  rintro ⟨oldFixed, equal⟩
  change source.incidence.lineOfEdge oldFixed.val = source.incidence.lineOfEdge original.val at equal
  have member := (source.incidence.mem_endEdges oldFixed.val).mpr
    (Or.inr (Or.inl ((source.incidence.mem_fixedEndEdges oldFixed.val).mp oldFixed.property)))
  rw [← source.incidence.bottomEndEdges_union_topEndEdges sourceWf.linePathWellFormed] at member
  rcases Finset.mem_union.mp member with bottom | top
  · obtain ⟨edge, tag⟩ := inherited_bottom_survives source sourceWf nextSchedule nextLast
      (actual_collision_port_avoids_fixed_bottom data wf schedule last hlast fixedAreTop)
      selectedC oldFixed bottom
    have decoder := next_inherited_fixed_bottom_top_readback data wf schedule last hlast fixedAreTop
      nextSchedule nextLast selectedC edge oldFixed bottom tag
    rw [equal, sourceWf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge original] at decoder
    have sameTop : targetWf.linePathWellFormed.lineEnds.topEndOf (target.incidence.lineOfEdge edge.val) =
        targetWf.linePathWellFormed.lineEnds.topEndOf line.val := by
      apply r.topEndEquiv.symm.injective
      apply Subtype.ext
      exact decoder.trans inherited.symm
    have sameLine := congrArg (fun top : target.incidence.TopEnd => target.incidence.lineOfEdge top.val) sameTop
    simp only [RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] at sameLine
    exact line.property ⟨edge, sameLine⟩
  · have read := sourceWf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge ⟨oldFixed.val, top⟩
    rw [equal, sourceWf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge original] at read
    have literal := congrArg (fun top : source.incidence.TopEnd => top.val) read
    exact nonfixed (literal.symm ▸ oldFixed.property)

end
end Boltzmann.Molecule.Section14NextCutOtherCoverage
