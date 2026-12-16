module

public import Boltzmann.Molecule.ActualSingleORetainedMeasure
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback
public import Boltzmann.Molecule.Definition73InputSignIsolation
public import Boltzmann.Molecule.Section14InputTwist
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The original Section 14 input in the single-atom retained raw decoder

Read the actual complete terminal chart used by the retained single-O
measure. Its appended clock is the sole original atom clock, and its
original bottom tuple is precisely the backward-zero reconstruction of
the actual serial line phases. The literal top shape identifies every
original line with one of the two actual branch owners; it excludes empty
spectators without deleting any bottom coordinate.

The complete signed Section 14 input therefore reads the original open
associated clock window times the two shifted serial phase factors. The
original ellLo shift is kept. No atom-kind, contact, measure, integrability
or input-regularity assumption is needed by this pointwise reader.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleOInputReadback

open Classical
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open TerminalRawAppendReadback RetainedFixedTopDisintegration ActualSingleORetainedMeasure
open scoped BigOperators

noncomputable section

/-- The same all-edge/time decoder used by both retained fixed-top source
laws reads the literal signed Q, with every original bottom end included.
Its window is the sole atom's actual layer, and the density factors retain
the original ellLo clock origin. -/
theorem section14InputQ_singleORetainedRawDecode
    {d : ℕ} (data : MoleculeData)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (one : data.incidence.atomCount = 1)
    (top_shape : ∀ edge : data.incidence.Edge, data.incidence.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin data.incidence.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin data.incidence.atomCount))).topEdgeAtSlot 1)
    (fixed : FixedTopPhase d data.incidence)
    (orderedPair : PhasePoint d → PhasePoint d × PhasePoint d)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (point : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d))) :
    let index : Fin data.incidence.atomCount := ⟨0, by omega⟩
    let atom := schedule.atomAt index
    let origin := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    let window := Set.Ioo
      ((((data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ))
      (((data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ))
    data.section14InputQ tau g
        (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair point) =
      window.indicator (fun _ : ℝ => (1 : ℝ)) point.2.1 *
        g (Kinetic.freeTransport origin point.2.2.1) *
        g (Kinetic.freeTransport origin point.2.2.2) := by
  classical
  let M := data.incidence
  let index : Fin M.atomCount := ⟨0, by
    change 0 < data.incidence.atomCount
    omega⟩
  let atom := schedule.atomAt index
  let presentation := presentations atom
  let owners := actualBottomOwnerPair schedule presentations index
  let top := (topSplit hpath).symm
    (fixed, fun _ : ComplementTopLine hpath => point.1)
  let live := Function.update (Function.update top owners.1 point.2.2.1)
    owners.2 point.2.2.2
  let decode := singleORetainedRawDecode schedule hpath presentations one fixed orderedPair point
  let origin := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let window := Set.Ioo
    ((((data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ))
    (((data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ))
  have index_eq (other : M.Atom) : schedule.indexOf other = index := by
    apply Fin.ext
    change (schedule.indexOf other).val = 0
    have bound := (schedule.indexOf other).isLt
    omega
  have soleAtom (other : M.Atom) : other = atom :=
    (schedule.atomAt_indexOf other).symm.trans (congrArg schedule.atomAt (index_eq other))
  have noParent (parent child : M.Atom) (related : M.Parent parent child) : False := by
    have order := schedule.indexOf_lt_of_parent related
    rw [index_eq child, index_eq parent] at order
    exact lt_irrefl index order
  have output := terminalRawChart_append_output schedule hpath presentations index one.symm
    (backwardZeroHistory hpath live) (orderedPair point.1, point.2.1)
  have soleClock : decode.2 atom = point.2.1 := by
    have read := congrArg Prod.snd output
    change decode.2 atom = point.2.1 at read
    exact read
  have domain : decode.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ↔
      point.2.1 ∈ window := by
    rw [mem_definition73RealAssociatedTimeDomain_iff]
    constructor
    · intro member
      change ((((data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) < point.2.1 ∧
        point.2.1 < ((data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ))
      simpa only [soleClock] using member.1 atom
    · intro member
      refine ⟨?_, ?_⟩
      · intro other
        rw [soleAtom other, soleClock]
        exact member
      · intro parent child related
        exact (noParent parent child related).elim
  have bottom := terminalRawChart_append_bottom schedule hpath presentations index one.symm
    (backwardZeroHistory hpath live) (orderedPair point.1, point.2.1)
  change definition73BottomEndPhaseRestriction decode.1 = (backwardZeroHistory hpath live).1 at bottom
  have initialLive := actualZeroLive_backwardZeroHistory schedule hpath presentations (Nat.zero_le _) live
  rw [schedule.definition73GrowingLivePhaseReader_zero] at initialLive
  have bottomRead (line : M.Line) :
      decode.1 (hpath.lineEnds.bottomEndOf line).1 = live line := by
    have read := congrFun bottom (hpath.lineEnds.bottomEndOf line)
    change decode.1 (hpath.lineEnds.bottomEndOf line).1 =
      (backwardZeroHistory hpath live).1 (hpath.lineEnds.bottomEndOf line) at read
    exact read.trans (congrFun initialLive line)
  have firstTop : presentation.topEdgeAtSlot 0 = (hpath.lineEnds.topEndOf owners.1).1 :=
    terminal_topFirst_eq_originalTop schedule hpath presentations index one.symm
  have secondTop : presentation.topEdgeAtSlot 1 = (hpath.lineEnds.topEndOf owners.2).1 :=
    terminal_topSecond_eq_originalTop schedule hpath presentations index one.symm
  have topShape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = presentation.topEdgeAtSlot 0 ∨ edge = presentation.topEdgeAtSlot 1 := top_shape
  have lineCases (line : M.Line) : line = owners.1 ∨ line = owners.2 := by
    rcases (topShape _).mp (hpath.lineEnds.topEndOf line).2 with first | second
    · left
      exact (hpath.lineEnds.lineOfEdge_topEndOf line).symm.trans
        ((congrArg M.lineOfEdge (first.trans firstTop)).trans
          (hpath.lineEnds.lineOfEdge_topEndOf owners.1))
    · right
      exact (hpath.lineEnds.lineOfEdge_topEndOf line).symm.trans
        ((congrArg M.lineOfEdge (second.trans secondTop)).trans
          (hpath.lineEnds.lineOfEdge_topEndOf owners.2))
  have distinct : owners.1 ≠ owners.2 := actualBottomOwnerPair_distinct schedule hpath presentations index
  let ownerAt : Fin 2 → M.Line := fun slot => if slot = 0 then owners.1 else owners.2
  have ownerAtInjective : Function.Injective ownerAt := by
    intro first second equal
    fin_cases first <;> fin_cases second
    · rfl
    · have wrong : owners.1 = owners.2 := by simpa [ownerAt] using equal
      exact (distinct wrong).elim
    · have wrong : owners.2 = owners.1 := by simpa [ownerAt] using equal
      exact (distinct wrong.symm).elim
    · rfl
  have ownerAtSurjective : Function.Surjective ownerAt := by
    intro line
    rcases lineCases line with first | second
    · exact ⟨0, by simpa only [ownerAt, ite_eq_left rfl] using first.symm⟩
    · exact ⟨1, by simpa [ownerAt] using second.symm⟩
  let ownersEquiv : Fin 2 ≃ M.Line := Equiv.ofBijective ownerAt ⟨ownerAtInjective, ownerAtSurjective⟩
  have firstLive : live owners.1 = point.2.2.1 := by
    dsimp only [live]
    rw [Function.update_of_ne distinct, Function.update_self]
  have secondLive : live owners.2 = point.2.2.2 := by
    dsimp only [live]
    exact Function.update_self _ _ _
  have product :
      (∏ edge : M.BottomEnd,
        g ((decode.1 edge.1).1 + origin • (decode.1 edge.1).2, (decode.1 edge.1).2)) =
      g (Kinetic.freeTransport origin point.2.2.1) *
        g (Kinetic.freeTransport origin point.2.2.2) := by
    calc
      _ = ∏ line : M.Line, g (Kinetic.freeTransport origin (live line)) := by
        rw [← hpath.lineEnds.lineEquivBottomEnd.prod_comp]
        apply Fintype.prod_congr
        intro line
        rw [definition73LineEquivBottomEnd_apply, bottomRead]
        rfl
      _ = ∏ slot : Fin 2, g (Kinetic.freeTransport origin (live (ownersEquiv slot))) :=
        (ownersEquiv.prod_comp (fun line => g (Kinetic.freeTransport origin (live line)))).symm
      _ = g (Kinetic.freeTransport origin (live owners.1)) *
          g (Kinetic.freeTransport origin (live owners.2)) := by
        rw [Fin.prod_univ_two]
        simp [ownersEquiv, ownerAt]
      _ = _ := by rw [firstLive, secondLive]
  change data.section14InputQ tau g decode =
    window.indicator (fun _ : ℝ => (1 : ℝ)) point.2.1 *
      g (Kinetic.freeTransport origin point.2.2.1) *
      g (Kinetic.freeTransport origin point.2.2.2)
  rw [MoleculeData.section14InputQ, product]
  by_cases member : point.2.1 ∈ window
  · rw [ite_eq_left (domain.mpr member), Set.indicator_of_mem member]
    simp only [one_mul]
  · rw [ite_eq_right (fun inside => member (domain.mp inside)), Set.indicator_of_notMem member]
    simp only [zero_mul]

end
end Boltzmann.Molecule.ActualSingleOInputReadback
