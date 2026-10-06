module

public import Boltzmann.Molecule.ActualSingleFixedComponentPresentation
public import Boltzmann.Molecule.Definition818ActualTerminalStarOrigin

/-!
# Literal selected singleton slots in an actual cutting tree


Proposition9.9, printed94--95. The selected family consists of actual
whole-{3} terminal components. Its unique atom, original fixed side and
anchored presentation are derived at canonical leaves and transported
through the existing terminal sum carrier. No positive-atom, singleton,
fixed-shape, no-empty or orientation assumption is supplied separately.

H is the fixed slot0; F is slot1 on the SAME original side. R is the two
opposite-side slots, for both C and O. All three nonfixed slots are literal
nonempty free ends. The existing terminal-star equivalence places F and R
at their original star labels, injectively and with disjoint ranges. This
does not identify fixed copies with star coordinates or assert injectivity
of the shared anchor map. For the minimal O exploration, its serial-copy
equations can later replace this uniform opposite pair by F and H's mate.

All choices precede dimension, normals and velocity assignments. Energy
equalities, exploration/cancellation, the contraction and analytic cover
are separate consumers; no desired ledger is assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSingletonSlots

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin

noncomputable section

private theorem terminal_single_fixed_presentation
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ →
      ∃ (atom : (terminalData tree terminal).incidence.Atom)
        (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)
        (side : Side),
        (terminalData tree terminal).incidence.atomCount = 1 ∧
        (∀ edge : (terminalData tree terminal).incidence.Edge,
          edge ∈ (terminalData tree terminal).incidence.fixedEndEdges ↔
            edge = if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0) ∧
        (∀ edge : (terminalData tree terminal).incidence.Edge,
          (terminalData tree terminal).incidence.IsBottomEnd edge ↔
            edge = p.bottomEdgeAtSlot 0 ∨ edge = p.bottomEdgeAtSlot 1) ∧
        (∀ edge : (terminalData tree terminal).incidence.Edge,
          (terminalData tree terminal).incidence.IsTopEnd edge ↔
            edge = p.topEdgeAtSlot 0 ∨ edge = p.topEdgeAtSlot 1) := by
  induction tree with
  | leaf source wellFormed =>
      intro component shape
      let targetWellFormed := ComponentRestrictionConstruction.canonicalRestrictionWellFormed
        wellFormed {component}
      let schedule := targetWellFormed.parentAcyclic.definition73AtomLinearization
      obtain ⟨one, _port, presentations, _atAtom, _form, _unique, sides, bottom, top⟩ :=
        ActualSingleFixedComponentPresentation.exists_original_single_fixed_family_and_carriers
          source wellFormed component schedule shape
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      rcases sides with ⟨_side, _anchor, fixed⟩ | ⟨_side, _anchor, fixed⟩
      · refine ⟨atom, presentations atom, .top, one, ?_, bottom, top⟩
        intro edge
        simp only [reduceCtorEq, ite_false]
        exact fixed edge
      · refine ⟨atom, presentations atom, .bottom, one, ?_, bottom, top⟩
        intro edge
        simp only [ite_true]
        exact fixed edge
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal
      cases terminal with
      | inl terminal => exact ihFree terminal
      | inr terminal => exact ihFixed terminal

private theorem incident_end_free_of_not_fixed
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {atom : M.Atom} {side : Side} {edge : M.Edge}
    (atAtom : M.EdgeAtAtomOnSide atom side edge) (atEnd : edge ∈ M.endEdges)
    (notFixed : edge ∉ M.fixedEndEdges) : M.edgeForm edge = .nonemptyEnd .free := by
  rcases (M.mem_endEdges edge).mp atEnd with free | fixed | empty
  · exact free
  · exact False.elim (notFixed ((M.mem_fixedEndEdges edge).mpr fixed))
  · exact False.elim (hpath.not_edgeAtAtomOnSide_of_emptyEnd empty atom side atAtom)

private theorem free_opposite_slots
    {M : RawIncidence} (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) (side : Side)
    (fixed : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0)
    (bottom : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = p.bottomEdgeAtSlot 0 ∨ edge = p.bottomEdgeAtSlot 1)
    (top : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = p.topEdgeAtSlot 0 ∨ edge = p.topEdgeAtSlot 1) :
    let f := if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1
    let r := fun j => if side = .bottom then p.topEdgeAtSlot j else p.bottomEdgeAtSlot j
    M.edgeForm f = .nonemptyEnd .free ∧
      (∀ j : Fin 2, M.edgeForm (r j) = .nonemptyEnd .free) ∧
      (∀ j : Fin 2, f ≠ r j) ∧ Function.Injective r := by
  have bottomEnd (j : Fin 2) : M.IsBottomEnd (p.bottomEdgeAtSlot j) := by
    fin_cases j
    · exact (bottom _).mpr (Or.inl rfl)
    · exact (bottom _).mpr (Or.inr rfl)
  have topEnd (j : Fin 2) : M.IsTopEnd (p.topEdgeAtSlot j) := by
    fin_cases j
    · exact (top _).mpr (Or.inl rfl)
    · exact (top _).mpr (Or.inr rfl)
  have different (i j : Fin 2) : p.bottomEdgeAtSlot i ≠ p.topEdgeAtSlot j := by
    intro same
    exact p.not_isBottomEnd_topEdgeAtSlot hpath j (same ▸ bottomEnd i)
  cases side with
  | bottom =>
      simp only [ite_true] at fixed ⊢
      refine ⟨?_, ?_, different 1, p.topEdgeAtSlot_injective hpath⟩
      · apply incident_end_free_of_not_fixed hpath (p.bottomEdgeAtSlot_incidence 1)
          ((M.isBottomEnd_iff _).mp (bottomEnd 1)).1
        intro member
        exact (by decide : (1 : Fin 2) ≠ 0)
          (p.bottomEdgeAtSlot_injective hpath ((fixed _).mp member))
      · intro j
        apply incident_end_free_of_not_fixed hpath (p.topEdgeAtSlot_incidence j)
          ((M.isTopEnd_iff _).mp (topEnd j)).1
        intro member
        exact different 0 j (((fixed _).mp member).symm)
  | top =>
      simp only [reduceCtorEq, ite_false] at fixed ⊢
      refine ⟨?_, ?_, (fun j => (different j 1).symm), p.bottomEdgeAtSlot_injective hpath⟩
      · apply incident_end_free_of_not_fixed hpath (p.topEdgeAtSlot_incidence 1)
          ((M.isTopEnd_iff _).mp (topEnd 1)).1
        intro member
        exact (by decide : (1 : Fin 2) ≠ 0)
          (p.topEdgeAtSlot_injective hpath ((fixed _).mp member))
      · intro j
        apply incident_end_free_of_not_fixed hpath (p.bottomEdgeAtSlot_incidence j)
          ((M.isBottomEnd_iff _).mp (bottomEnd j)).1
        intro member
        exact different j 0 ((fixed _).mp member)

/-- Actual selected whole-{3} components supply the unique fixed H, its
same-side free F and the two opposite free R slots. Their literal original
star labels are distinct, globally over the selected family. Atom count
one (hence positivity) and the fixed-side choice are derived, not inputs. -/
theorem exists_selected_singleton_slots
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))
    (three : ∀ terminal ∈ selected,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    ∃ (atom : (t : ↥selected) → (terminalData tree t.1).incidence.Atom)
      (p : (t : ↥selected) →
        (terminalData tree t.1).incidence.Definition73AtomBranchPresentation (atom t))
      (side : ↥selected → Side)
      (H : (t : ↥selected) → Definition73FixedEdge (terminalData tree t.1).incidence)
      (F : (t : ↥selected) → Definition73StarEdge (terminalData tree t.1).incidence)
      (R : (t : ↥selected) → Fin 2 → Definition73StarEdge (terminalData tree t.1).incidence),
      (∀ t : ↥selected, (terminalData tree t.1).incidence.atomCount = 1) ∧
      (∀ (t : ↥selected) (edge : (terminalData tree t.1).incidence.Edge),
        edge ∈ (terminalData tree t.1).incidence.fixedEndEdges ↔ edge = (H t).1) ∧
      (∀ t : ↥selected,
        (H t).1 = (if side t = .bottom then (p t).bottomEdgeAtSlot 0 else (p t).topEdgeAtSlot 0) ∧
        (F t).1 = (if side t = .bottom then (p t).bottomEdgeAtSlot 1 else (p t).topEdgeAtSlot 1) ∧
        ∀ j : Fin 2, (R t j).1 =
          (if side t = .bottom then (p t).topEdgeAtSlot j else (p t).bottomEdgeAtSlot j)) ∧
      (∀ t : ↥selected,
        (terminalData tree t.1).incidence.edgeForm (F t).1 = .nonemptyEnd .free ∧
        ∀ j : Fin 2, (terminalData tree t.1).incidence.edgeForm (R t j).1 = .nonemptyEnd .free) ∧
      Function.Injective (fun t : ↥selected => terminalStarSigmaEquiv tree ⟨t.1, F t⟩) ∧
      Function.Injective (fun z : ↥selected × Fin 2 =>
        terminalStarSigmaEquiv tree ⟨z.1.1, R z.1 z.2⟩) ∧
      Disjoint (Set.range (fun t : ↥selected => terminalStarSigmaEquiv tree ⟨t.1, F t⟩))
        (Set.range (fun z : ↥selected × Fin 2 =>
          terminalStarSigmaEquiv tree ⟨z.1.1, R z.1 z.2⟩)) := by
  have existsPresentation (t : ↥selected) :=
    terminal_single_fixed_presentation tree t.1 (three t.1 t.2)
  choose atom p side facts using existsPresentation
  let h (t : ↥selected) :=
    if side t = .bottom then (p t).bottomEdgeAtSlot 0 else (p t).topEdgeAtSlot 0
  let f (t : ↥selected) :=
    if side t = .bottom then (p t).bottomEdgeAtSlot 1 else (p t).topEdgeAtSlot 1
  let r (t : ↥selected) (j : Fin 2) :=
    if side t = .bottom then (p t).topEdgeAtSlot j else (p t).bottomEdgeAtSlot j
  have geometry (t : ↥selected) := free_opposite_slots
    (terminalWellFormed tree t.1).linePathWellFormed (p t) (side t)
      (facts t).2.1 (facts t).2.2.1 (facts t).2.2.2
  let H (t : ↥selected) : Definition73FixedEdge (terminalData tree t.1).incidence :=
    ⟨h t, ((facts t).2.1 (h t)).mpr rfl⟩
  let F (t : ↥selected) : Definition73StarEdge (terminalData tree t.1).incidence :=
    ⟨f t, ((terminalData tree t.1).incidence.mem_starEdges (f t)).mpr
      (Or.inr (Or.inl (geometry t).1))⟩
  let R (t : ↥selected) (j : Fin 2) :
      Definition73StarEdge (terminalData tree t.1).incidence :=
    ⟨r t j, ((terminalData tree t.1).incidence.mem_starEdges (r t j)).mpr
      (Or.inr (Or.inl ((geometry t).2.1 j)))⟩
  refine ⟨atom, p, side, H, F, R, (fun t => (facts t).1),
    (fun t => (facts t).2.1), (fun _ => ⟨rfl, rfl, fun _ => rfl⟩),
    (fun t => ⟨(geometry t).1, (geometry t).2.1⟩), ?_, ?_, ?_⟩
  · intro first second same
    exact Subtype.ext (congrArg Sigma.fst ((terminalStarSigmaEquiv tree).injective same))
  · rintro ⟨first, i⟩ ⟨second, j⟩ same
    have tagged := (terminalStarSigmaEquiv tree).injective same
    have sameTerminal : first = second := Subtype.ext (congrArg Sigma.fst tagged)
    subst second
    have sameStar : R first i = R first j := eq_of_heq (Sigma.mk.inj tagged).2
    have sameSlot : i = j := (geometry first).2.2.2 (congrArg Subtype.val sameStar)
    subst j
    rfl
  · apply Set.disjoint_left.mpr
    rintro edge ⟨first, firstRead⟩ ⟨⟨second, j⟩, secondRead⟩
    have tagged := (terminalStarSigmaEquiv tree).injective (firstRead.trans secondRead.symm)
    have sameTerminal : first = second := Subtype.ext (congrArg Sigma.fst tagged)
    subst second
    have sameStar : F first = R first j := eq_of_heq (Sigma.mk.inj tagged).2
    exact (geometry first).2.2.1 j (congrArg Subtype.val sameStar)

end

end Boltzmann.Molecule.ActualSelectedSingletonSlots
