module

public import Boltzmann.Molecule.ActualOriginalSourceNativeCopies
public import Boltzmann.Molecule.ActualSelectedSingletonSlots

/-!
# The remaining actual `{3}` STARs read owned or untouched coordinates

This is the finite original-coordinate producer needed before the native
one-atom contact pairing. For a specified actual nonowner copied strand,
the sole fixed edge of the actual whole-{3} terminal is its own fixed edge.
Any other nonowner STAR would have a simple pair with that same fixed end;
line-path uniqueness forces it to be the already specified copied STAR.

Consequently every other literal terminal STAR belongs either to this
terminal's untouched original coordinates or to a class owned HERE. The
exact original labels and phase readers after C2010's copy override are
proved, not supplied as an alignment premise. These are precisely the
native volume/root coordinates of the existing grouped ancestor source.

No claim is made that the remaining unconsumed vector row has already been
integrated, or that signed-clock Lebesgue volume equals radial contact law.
The native contact/flux pairing and its common profile limit remain separate.
Ignored draft; ROOT alone compiles and promotes it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThreeNativePairing

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin ActualTerminalAtomPartition ActualTerminalOwnedChain
open ActualTerminalClassStarSource ActualTerminalRootGrouping ActualTerminalStarBlocks
open ActualNonownerNativeCopyFactor ActualOriginalSourceNativeCopies
open RawIncidence.OvSegment AffectedSegmentPorts

noncomputable section

private theorem opposite_sides_impossible {M : RawIncidence}
    (path : M.LinePathWellFormed) {edge : M.Edge}
    (fixed : M.edgeForm edge = .nonemptyEnd .fixed) {first second : M.Atom}
    (bottom : M.EdgeAtAtomOnSide first .bottom edge)
    (top : M.EdgeAtAtomOnSide second .top edge) : False := by
  obtain ⟨p, _pa, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp bottom
  obtain ⟨q, _qa, qs, qe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp top
  have same := M.nonemptyEnd_unique_port path fixed pe qe
  have sides := congrArg M.portSide same
  rw [ps, qs] at sides
  cases sides

private theorem simple_pair_partner_unique {M : RawIncidence}
    (path : M.LinePathWellFormed) {firstAtom secondAtom : M.Atom}
    {fixed first second : M.Edge}
    (firstKind : M.atomKind firstAtom = .O) (secondKind : M.atomKind secondAtom = .O)
    (firstPair : M.SimplePairAt firstAtom fixed first)
    (secondPair : M.SimplePairAt secondAtom fixed second) : first = second := by
  rcases firstPair.2.2 with firstSerial | firstSerial <;>
    rcases secondPair.2.2 with secondSerial | secondSerial
  · exact path.oSerialNext_right_unique
      ⟨firstAtom, firstKind, firstSerial⟩ ⟨secondAtom, secondKind, secondSerial⟩
  · exact False.elim (opposite_sides_impossible path firstPair.1
      firstSerial.1 secondSerial.2.1)
  · exact False.elim (opposite_sides_impossible path firstPair.1
      secondSerial.1 firstSerial.2.1)
  · exact path.oSerialNext_left_unique
      ⟨firstAtom, firstKind, firstSerial⟩ ⟨secondAtom, secondKind, secondSerial⟩

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (terminal : TerminalComponent tree)

private theorem fixed_unique
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (first second : Definition73FixedEdge (terminalData tree terminal).incidence) :
    first = second := by
  let selected : Finset (TerminalComponent tree) := {terminal}
  have three : ∀ t ∈ selected,
      (terminalData tree t).incidence.PieceIsThree Finset.univ Finset.univ := by
    intro t member
    have equal : t = terminal := Finset.mem_singleton.mp member
    subst t
    exact shape
  obtain ⟨_atom, _p, _side, _H, _F, _R, _one, fixedShape,
    _slots, _forms, _injectiveF, _injectiveR, _disjoint⟩ :=
    ActualSelectedSingletonSlots.exists_selected_singleton_slots tree selected three
  let here : ↥selected := ⟨terminal, Finset.mem_singleton_self terminal⟩
  apply Subtype.ext
  exact ((fixedShape here first.val).mp first.property).trans
    ((fixedShape here second.val).mp second.property).symm

private theorem nonowner_star_unique
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (first second : NonOwnerBondAt tree terminal) :
    nativeStar tree terminal first = nativeStar tree terminal second := by
  obtain ⟨_firstEvent, firstAtom, _firstClass, _firstLocation, firstKind,
    firstPair, _firstNative⟩ := nativeFixed_spec tree terminal first
  obtain ⟨_secondEvent, secondAtom, _secondClass, _secondLocation, secondKind,
    secondPair, _secondNative⟩ := nativeFixed_spec tree terminal second
  have fixedEq := fixed_unique tree terminal shape
    (nativeFixed tree terminal first) (nativeFixed tree terminal second)
  rw [← fixedEq] at secondPair
  apply Subtype.ext
  exact simple_pair_partner_unique (terminalWellFormed tree terminal).linePathWellFormed
    firstKind secondKind firstPair secondPair

/-- Apart from the specified copied serial mate, every actual STAR of this
whole-{3} terminal reads either its own untouched native coordinate or its
own terminal's original class root. Exact original labels and actual C2010
override readback are supplied simultaneously, for arbitrary phase values.
No remaining-source equality, regularity or ownership premise is assumed. -/
theorem remaining_star_original_source
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (star : Definition73StarEdge (terminalData tree terminal).incidence)
    (different : star ≠ nativeStar tree terminal copy) :
    (∃ untouched : UntouchedOwned tree terminal,
      terminalStarBlocksEquiv tree terminal (Sum.inl untouched) = star ∧
      terminalStarSigmaEquiv tree ⟨terminal, star⟩ = untouched.val.val ∧
      ∀ (d : ℕ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (grouped : GroupedRootBlocks tree d)
        (copies : NonOwnerBondAt tree terminal → PhasePoint d),
        allEdgeReader tree d originalFixed
          (overrideBlocks tree terminal d (groupedBlockReader tree d grouped) copies)
          (terminalStarSigmaEquiv tree ⟨terminal, star⟩).val =
          grouped.1 terminal untouched) ∨
    (∃ (c : OwnedClass tree terminal) (bond : BondAt tree terminal c.val),
      terminalStarBlocksEquiv tree terminal (Sum.inr ⟨c.val, bond⟩) = star ∧
      terminalStarSigmaEquiv tree ⟨terminal, star⟩ =
        starBlockEquiv tree (Sum.inr ⟨c.val, bond.val⟩) ∧
      ∀ (d : ℕ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (grouped : GroupedRootBlocks tree d)
        (copies : NonOwnerBondAt tree terminal → PhasePoint d),
        allEdgeReader tree d originalFixed
          (overrideBlocks tree terminal d (groupedBlockReader tree d grouped) copies)
          (terminalStarSigmaEquiv tree ⟨terminal, star⟩).val =
          grouped.2 terminal c) := by
  obtain ⟨entry, readback⟩ := (terminalStarBlocksEquiv tree terminal).surjective star
  cases entry with
  | inl untouched =>
      have original : terminalStarSigmaEquiv tree ⟨terminal, star⟩ = untouched.val.val := by
        rw [← readback]
        exact terminalStarBlocks_untouched tree terminal untouched
      refine Or.inl ⟨untouched, readback, original, ?_⟩
      intro d originalFixed grouped copies
      rw [original, allEdgeReader_untouched, overrideBlocks_untouched]
      change (untouchedGrouping tree d).symm grouped.1 untouched.val =
        grouped.1 terminal untouched
      have read := congrFun
        (congrFun ((untouchedGrouping tree d).apply_symm_apply grouped.1) terminal) untouched
      exact read
  | inr block =>
      rcases block with ⟨c, bond⟩
      have ownerHere : classOwner tree c = terminal := by
        by_contra nonowner
        let entry : NonOwnerBondAt tree terminal := ⟨⟨c, nonowner⟩, bond⟩
        have equal := nonowner_star_unique tree terminal shape entry copy
        exact different (readback.symm.trans equal)
      let owned : OwnedClass tree terminal := ⟨c, ownerHere⟩
      have original : terminalStarSigmaEquiv tree ⟨terminal, star⟩ =
          starBlockEquiv tree (Sum.inr ⟨c, bond.val⟩) := by
        rw [← readback]
        exact terminalStarBlocks_bond tree terminal c bond
      refine Or.inr ⟨owned, bond, readback, original, ?_⟩
      intro d originalFixed grouped copies
      rw [original]
      change allEdgeReader tree d originalFixed
        (overrideBlocks tree terminal d (groupedBlockReader tree d grouped) copies)
        bond.val.val.val = grouped.2 terminal owned
      rw [allEdgeReader_bond, overrideBlocks_outside tree terminal d
        (groupedBlockReader tree d grouped) copies c bond.val
        (fun member => member.1 ownerHere)]
      change (rootGrouping tree d).symm grouped.2 c = grouped.2 terminal owned
      exact rootGrouping_symm_owned tree d grouped.2 terminal owned

end

end Boltzmann.Molecule.ActualThreeNativePairing
