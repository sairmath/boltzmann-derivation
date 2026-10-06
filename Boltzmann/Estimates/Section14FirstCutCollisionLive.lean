module

public import Boltzmann.Estimates.Section14FirstCutHistoryCoordinates
public import Boltzmann.Estimates.Section14FirstCutFrozenLines
public import Boltzmann.Molecule.Definition814TerminalFixedLineEmbedding

/-!
# Actual C update through the first mixed-cut live reader

Only the lines whose actual bottom is nonfixed project injectively to the
original lines. Every actual C owner lies in this principal block. All
other lines retain their supplied copied bottom phase independently of
original live changes. Thus the actual C two-coordinate update commutes
with the same first-cut reader, without a global old-line injection.
Consumer: the C reverse step in the SAME physical14.28 source comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutCollisionLive

open Classical MeasureTheory
open RawIncidence.OvSegment GeneralCutRaw GeneralCutInheritedEnds
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open Section14FirstCutHistoryCoordinates Section14FirstCutFrozenLines
open TerminalFixedLine TerminalFixedLineEmbedding

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection false)

private theorem inherited_bottom_projection
    (bottom : (Fixed).BottomEnd) (original : data.incidence.BottomEnd)
    (inherited : ((generalCutOutputRealization data wf selection false).bottomEndEquiv.symm bottom).val =
      generalCutBottomEndEmbedding hp ha selection original) :
    outputOldLine data wf selection false ((Fixed).lineOfEdge bottom.val) =
      data.incidence.lineOfEdge original.val := by
  let r := generalCutOutputRealization data wf selection false
  have edgeDecode : (r.edgeEquiv.symm bottom.val).val = (r.bottomEndEquiv.symm bottom).val.val := by
    have mapped := r.bottomEndEquiv_edge (r.bottomEndEquiv.symm bottom)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
  rw [outputOldLine_lineOfEdge]
  change (generalCutRaw hp ha selection).lineOfEdge (r.edgeEquiv.symm bottom.val).val = _
  rw [edgeDecode, inherited]
  exact generalCutRaw_untouched_lineOfEdge hp ha selection
    (generalCutEndUntouched hp selection
      ⟨original.val, ((data.incidence.isBottomEnd_iff original.val).mp original.property).1⟩)

private theorem principal_projection_injective
    (first second : (Fixed).Line)
    (firstPrincipal : ((fixedPath).lineEnds.bottomEndOf first).val ∉ (Fixed).fixedEndEdges)
    (secondPrincipal : ((fixedPath).lineEnds.bottomEndOf second).val ∉ (Fixed).fixedEndEdges)
    (equal : outputOldLine data wf selection false first = outputOldLine data wf selection false second) :
    first = second := by
  let ends := (fixedPath).lineEnds
  let r := generalCutOutputRealization data wf selection false
  obtain ⟨firstOriginal, _, firstInherited⟩ := nonfixed_remainder_bottom_inherited
    data wf schedule last (ends.bottomEndOf first) firstPrincipal
  obtain ⟨secondOriginal, _, secondInherited⟩ := nonfixed_remainder_bottom_inherited
    data wf schedule last (ends.bottomEndOf second) secondPrincipal
  have firstOwner : outputOldLine data wf selection false first = data.incidence.lineOfEdge firstOriginal.val := by
    simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf] using
      inherited_bottom_projection data wf schedule last (ends.bottomEndOf first) firstOriginal firstInherited
  have secondOwner : outputOldLine data wf selection false second = data.incidence.lineOfEdge secondOriginal.val := by
    simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf] using
      inherited_bottom_projection data wf schedule last (ends.bottomEndOf second) secondOriginal secondInherited
  have originalOwner := firstOwner.symm.trans (equal.trans secondOwner)
  have sameOriginal : firstOriginal = secondOriginal := by
    have read := (hp).lineEnds.bottomEndOf_lineOfEdge firstOriginal
    rw [originalOwner] at read
    exact read.symm.trans ((hp).lineEnds.bottomEndOf_lineOfEdge secondOriginal)
  have sameBottom : ends.bottomEndOf first = ends.bottomEndOf second := by
    apply r.bottomEndEquiv.symm.injective
    apply Subtype.ext
    exact firstInherited.trans ((congrArg (generalCutBottomEndEmbedding hp ha selection)
      sameOriginal).trans secondInherited.symm)
  have owners := congrArg (fun bottom : (Fixed).BottomEnd => (Fixed).lineOfEdge bottom.val) sameBottom
  simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf] using owners

variable {d : ℕ}

/-- Frozen actual bottoms use the same phi; principal lines read original nu. -/
def firstCutLive (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence) :
    Definition73LinePhaseConfiguration d (Fixed) := fun line =>
  firstCutBottomReader data wf schedule last fixed
    (fun bottom : data.incidence.BottomEnd => live (data.incidence.lineOfEdge bottom.val))
    ((fixedPath).lineEnds.bottomEndOf line)

/-- Joint measurable reader, before any source or observable. -/
theorem measurable_firstCutLive : Measurable (fun pair : Definition73FixedPhaseConfiguration d (Fixed) ×
    Definition73LinePhaseConfiguration d data.incidence => firstCutLive data wf schedule last pair.1 pair.2) := by
  have input : Measurable (fun pair : Definition73FixedPhaseConfiguration d (Fixed) ×
      Definition73LinePhaseConfiguration d data.incidence =>
        (pair.1, ((fun bottom : data.incidence.BottomEnd => pair.2 (data.incidence.lineOfEdge bottom.val)),
          fun index : Fin 0 => (Fin.elim0 index : Definition73LocalPhaseTimeOutput d)))) :=
    measurable_fst.prodMk ((measurable_pi_lambda _ fun bottom =>
      (measurable_pi_apply (data.incidence.lineOfEdge bottom.val)).comp measurable_snd).prodMk measurable_const)
  have history := (measurable_firstCutHistory (d := d) data wf schedule last 0).comp input
  apply measurable_pi_lambda
  intro line
  exact (measurable_pi_apply ((fixedPath).lineEnds.bottomEndOf line)).comp
    (measurable_fst.comp history)

private theorem firstCutLive_frozen
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence) (line : (Fixed).Line)
    (member : ((fixedPath).lineEnds.bottomEndOf line).val ∈ (Fixed).fixedEndEdges) :
    firstCutLive data wf schedule last fixed live line =
      fixed ⟨((fixedPath).lineEnds.bottomEndOf line).val, member⟩ := by
  simp only [firstCutLive, firstCutBottomReader, dif_pos member]

private theorem firstCutLive_principal
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence) (line : (Fixed).Line)
    (principal : ((fixedPath).lineEnds.bottomEndOf line).val ∉ (Fixed).fixedEndEdges) :
    firstCutLive data wf schedule last fixed live line = live (outputOldLine data wf selection false line) := by
  obtain ⟨original, _, inherited⟩ := nonfixed_remainder_bottom_inherited
    data wf schedule last ((fixedPath).lineEnds.bottomEndOf line) principal
  let history : Definition73GrowingHistoryPrefix d data.incidence 0 :=
    ((fun bottom => live (data.incidence.lineOfEdge bottom.val)), fun index => Fin.elim0 index)
  have read := first_cut_history_inherited_bottom_readback data wf schedule last 0 fixed history
    ((fixedPath).lineEnds.bottomEndOf line) principal original inherited
  change firstCutLive data wf schedule last fixed live line = live (data.incidence.lineOfEdge original.val) at read
  have owner := inherited_bottom_projection data wf schedule last
    ((fixedPath).lineEnds.bottomEndOf line) original inherited
  rw [(fixedPath).lineEnds.lineOfEdge_bottomEndOf] at owner
  exact read.trans (congrArg live owner.symm)

variable (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)

include hlast fixedAreTop

omit fixedAreTop in
private theorem collision_owner_principal_of_inherited
    (inheritedFrozen : ∀ original : Definition73FixedEdge data.incidence,
      data.incidence.IsBottomEnd original.val → ∀ originalPort : data.incidence.Port,
      data.incidence.atomKind (data.incidence.portAtom originalPort) = .C →
      data.incidence.lineOfEdge (data.incidence.portEdge originalPort) ≠
        data.incidence.lineOfEdge original.val)
    (port : (Fixed).Port)
    (collision : (Fixed).atomKind ((Fixed).portAtom port) = .C) :
    ((fixedPath).lineEnds.bottomEndOf ((Fixed).lineOfEdge ((Fixed).portEdge port))).val ∉ (Fixed).fixedEndEdges := by
  intro member
  let bottom := (fixedPath).lineEnds.bottomEndOf ((Fixed).lineOfEdge ((Fixed).portEdge port))
  have avoid := actual_collision_port_avoids_fixed_bottom_of_inherited data wf schedule last hlast inheritedFrozen
    ⟨bottom.val, member⟩ bottom.property port collision
  exact avoid ((fixedPath).lineEnds.lineOfEdge_bottomEndOf _).symm

omit fixedAreTop in
/-- EACH phi/nu and the actual original-order C presentation commute with
its genuine two-owner update. Frozen fragments are exact spectators. -/
theorem first_cut_live_collision_two_update_of_inherited
    (inheritedFrozen : ∀ original : Definition73FixedEdge data.incidence,
      data.incidence.IsBottomEnd original.val → ∀ originalPort : data.incidence.Port,
      data.incidence.atomKind (data.incidence.portAtom originalPort) = .C →
      data.incidence.lineOfEdge (data.incidence.portEdge originalPort) ≠
        data.incidence.lineOfEdge original.val)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (atom : (Fixed).Atom) (collision : (Fixed).atomKind atom = .C)
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence) (a b : PhasePoint d) :
    let p := terminalFixedPresentations data wf schedule last presentations atom
    let first := (Fixed).lineOfEdge ((Fixed).portEdge p.bottomFirst)
    let second := (Fixed).lineOfEdge ((Fixed).portEdge p.bottomSecond)
    firstCutLive data wf schedule last fixed
        (Function.update (Function.update live (outputOldLine data wf selection false first) a)
          (outputOldLine data wf selection false second) b) =
      Function.update (Function.update (firstCutLive data wf schedule last fixed live) first a) second b := by
  dsimp only
  let p := terminalFixedPresentations data wf schedule last presentations atom
  let first := (Fixed).lineOfEdge ((Fixed).portEdge p.bottomFirst)
  let second := (Fixed).lineOfEdge ((Fixed).portEdge p.bottomSecond)
  have firstC : (Fixed).atomKind ((Fixed).portAtom p.bottomFirst) = .C :=
    (congrArg (Fixed).atomKind (((Fixed).mem_bottomPortsAt atom p.bottomFirst).mp p.bottomFirst_mem).1).trans collision
  have secondC : (Fixed).atomKind ((Fixed).portAtom p.bottomSecond) = .C :=
    (congrArg (Fixed).atomKind (((Fixed).mem_bottomPortsAt atom p.bottomSecond).mp p.bottomSecond_mem).1).trans collision
  have firstPrincipal := collision_owner_principal_of_inherited data wf schedule last hlast inheritedFrozen p.bottomFirst firstC
  have secondPrincipal := collision_owner_principal_of_inherited data wf schedule last hlast inheritedFrozen p.bottomSecond secondC
  have projectionNe (line other : (Fixed).Line)
      (hline : ((fixedPath).lineEnds.bottomEndOf line).val ∉ (Fixed).fixedEndEdges)
      (hother : ((fixedPath).lineEnds.bottomEndOf other).val ∉ (Fixed).fixedEndEdges)
      (ne : line ≠ other) : outputOldLine data wf selection false line ≠ outputOldLine data wf selection false other :=
    fun eq => ne (principal_projection_injective data wf schedule last line other hline hother eq)
  funext line
  by_cases member : ((fixedPath).lineEnds.bottomEndOf line).val ∈ (Fixed).fixedEndEdges
  · have nf : line ≠ first := by intro equal; rw [equal] at member; exact firstPrincipal member
    have ns : line ≠ second := by intro equal; rw [equal] at member; exact secondPrincipal member
    rw [Function.update_of_ne ns, Function.update_of_ne nf]
    exact (firstCutLive_frozen data wf schedule last fixed _ line member).trans
      (firstCutLive_frozen data wf schedule last fixed live line member).symm
  · by_cases ns : line = second
    · subst line
      rw [Function.update_self, firstCutLive_principal data wf schedule last fixed _ second secondPrincipal,
        Function.update_self]
    · by_cases nf : line = first
      · subst line
        have oldNe := projectionNe first second firstPrincipal secondPrincipal ns
        rw [Function.update_of_ne ns, Function.update_self,
          firstCutLive_principal data wf schedule last fixed _ first firstPrincipal,
          Function.update_of_ne oldNe, Function.update_self]
      · have oldFirstNe := projectionNe line first member firstPrincipal nf
        have oldSecondNe := projectionNe line second member secondPrincipal ns
        rw [Function.update_of_ne ns, Function.update_of_ne nf,
          firstCutLive_principal data wf schedule last fixed _ line member,
          firstCutLive_principal data wf schedule last fixed live line member,
          Function.update_of_ne oldSecondNe, Function.update_of_ne oldFirstNe]

/-- EACH phi/nu and the actual original-order C presentation commute with
its genuine two-owner update. Frozen fragments are exact spectators. -/
theorem first_cut_live_collision_two_update
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (atom : (Fixed).Atom) (collision : (Fixed).atomKind atom = .C)
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence) (a b : PhasePoint d) :
    let p := terminalFixedPresentations data wf schedule last presentations atom
    let first := (Fixed).lineOfEdge ((Fixed).portEdge p.bottomFirst)
    let second := (Fixed).lineOfEdge ((Fixed).portEdge p.bottomSecond)
    firstCutLive data wf schedule last fixed
        (Function.update (Function.update live (outputOldLine data wf selection false first) a)
          (outputOldLine data wf selection false second) b) =
      Function.update (Function.update (firstCutLive data wf schedule last fixed live) first a) second b := by
  apply first_cut_live_collision_two_update_of_inherited data wf schedule last hlast
    _ presentations atom collision fixed live a b
  intro original originalBottom _originalPort _collision
  have originalTop := fixedAreTop original.val original.property
  exact False.elim (data.incidence.not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd
    wf.linePathWellFormed.nonemptyEndArity
    (by rw [(data.incidence.mem_fixedEndEdges _).mp original.property]; simp)
    ⟨originalBottom, originalTop⟩)

end
end Boltzmann.Molecule.Section14FirstCutCollisionLive
