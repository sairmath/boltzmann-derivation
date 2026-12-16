module

public import Boltzmann.Molecule.Cutting.Definition94Toy

/-!
# Definition 9.4's good 33A witness supplies the native separation event

The two fixed ports selected by an actual 33A kernel factory need not be
listed in the same order as the good-piece witness. Degree three makes
each atom's fixed port unique, so the exact same separation clause holds
for the factory ports, with the paper's unchanged thresholds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

/-- A whole good 33A component satisfies the kernel's separation event at
ANY prescribed fixed ports on its two distinct exhaustive atoms. -/
theorem section14_good_pair_separation {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {d : ℕ} (ctx : GoodnessContext d M)
    (F G : M.Atom) (different : F ≠ G) (exhaustive : ∀ atom, atom = F ∨ atom = G)
    (first second : M.Port) (ownerFirst : M.portAtom first = F) (ownerSecond : M.portAtom second = G)
    (fixedFirst : M.edgeForm (M.portEdge first) = .nonemptyEnd .fixed)
    (fixedSecond : M.edgeForm (M.portEdge second) = .nonemptyEnd .fixed)
    (good : ctx.IsGoodThirtyThreeA ((CutComponent.remainderOf M Finset.univ).piece Finset.univ)) :
    ctx.layers.atomLayer F ≠ ctx.layers.atomLayer G ∨
      ∀ state ∈ ctx.restriction,
        nearThreshold d ctx.epsilon ≤
          max (dist (state.1 (M.portEdge first)).1 (state.1 (M.portEdge second)).1)
            (dist (state.1 (M.portEdge first)).2 (state.1 (M.portEdge second)).2) ∨
        farThreshold d ctx.epsilon ≤ |state.2 F - state.2 G| := by
  have shape := (CutComponent.piece_remainderOf_isThirtyThreeA_iff M path acyclic regular
    Finset.univ Finset.univ).mp good.1
  have unique (p q : M.Port) (owner : M.portAtom p = M.portAtom q)
      (hp : M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed)
      (hq : M.edgeForm (M.portEdge q) = .nonemptyEnd .fixed) : p = q := by
    have degree := M.pieceDegree_eq_three_of_pieceIsThirtyThree shape.1 (M.portAtom p) (Finset.mem_univ _)
    rw [M.pieceDegree_eq_degreeIn path regular (Finset.mem_univ _)] at degree
    have count := M.degreeIn_add_card_fixedPortsIn top bottom Finset.univ (M.portAtom p)
    have one : (M.fixedPortsIn Finset.univ (M.portAtom p)).card ≤ 1 := by omega
    exact Finset.card_le_one.mp one p
      ((M.mem_fixedPortsIn _ _ _).mpr ⟨rfl, (M.portForm_univ p).trans hp⟩) q
      ((M.mem_fixedPortsIn _ _ _).mpr ⟨owner.symm, (M.portForm_univ q).trans hq⟩)
  have fixed (p : M.Port)
      (hp : ((CutComponent.remainderOf M Finset.univ).piece Finset.univ).IsFixedPort p) :
      M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed := by
    have form := hp.2
    rw [CutComponent.piece_remainderOf_portForm M path acyclic regular
      Finset.univ Finset.univ (Finset.mem_univ _),
      M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)] at form
    exact form
  obtain ⟨_, x, y, xy, _, e1, e2, fix1, at1, fix2, at2, alternatives⟩ := good
  have event : ctx.layers.atomLayer x ≠ ctx.layers.atomLayer y ∨
      ∀ state ∈ ctx.restriction,
        nearThreshold d ctx.epsilon ≤
          max (dist (state.1 (M.portEdge e1)).1 (state.1 (M.portEdge e2)).1)
            (dist (state.1 (M.portEdge e1)).2 (state.1 (M.portEdge e2)).2) ∨
          farThreshold d ctx.epsilon ≤ |state.2 x - state.2 y| := by
    rcases alternatives with positions | velocities | times | layers
    · exact Or.inr (fun state member => Or.inl ((positions state member).trans (le_max_left _ _)))
    · exact Or.inr (fun state member => Or.inl ((velocities state member).trans (le_max_right _ _)))
    · exact Or.inr (fun state member => Or.inr (times state member))
    · exact Or.inl layers
  rcases exhaustive x with rfl | rfl <;> rcases exhaustive y with rfl | rfl
  · exact False.elim (xy rfl)
  · have one : e1 = first := unique e1 first (at1.trans ownerFirst.symm) (fixed e1 fix1) fixedFirst
    have two : e2 = second := unique e2 second (at2.trans ownerSecond.symm) (fixed e2 fix2) fixedSecond
    simpa only [one, two] using event
  · have one : e1 = second := unique e1 second (at1.trans ownerSecond.symm) (fixed e1 fix1) fixedSecond
    have two : e2 = first := unique e2 first (at2.trans ownerFirst.symm) (fixed e2 fix2) fixedFirst
    rw [one, two] at event
    rcases event with layers | separation
    · exact Or.inl (Ne.symm layers)
    · exact Or.inr (fun state member => by simpa only [dist_comm, abs_sub_comm] using separation state member)
  · exact False.elim (xy rfl)

end
end Boltzmann.Molecule.RawIncidence
