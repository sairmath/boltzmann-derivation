module

public import Boltzmann.Estimates.Prop1217ActualNonprimitiveTimeRefinement
public import Boltzmann.Molecule.Cutting.InitialGainAllocation

/-!
# Later witnesses survive the actual nonprimitive refinement

Lemma 12.6 replaces one recorded 33A by its free Three and fixed Two.
A positional or linked witness whose port becomes fixed is transferred
through the same original OV-segment to the free piece. A time witness
retains its original atom and chooses a live port at that atom instead.
The initial-gain branch keeps the very same bottom-end identity and mark.
This is a local cut transport, not a new integral or a whole-tally estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem piece_live_of_live {M : RawIncidence} (full : M.IsFull)
    {X : M.CutComponent} {A : Finset M.Atom} {p : M.Port}
    (member : M.portAtom p ∈ A) (live : X.IsLivePort p) :
    (X.piece A).IsLivePort p := by
  refine ⟨member, ?_⟩
  by_cases dead : X.dead (M.portEdge p)
  · rw [(X.piece A).portForm_of_dead dead, ← X.portForm_of_dead dead]
    exact live.2
  · exact CutComponent.portForm_ne_fixed_of_not_dead M full (X.piece A) dead

private theorem split_live_segment {M : RawIncidence} (full : M.IsFull)
    {X : M.CutComponent} {A : Finset M.Atom} {p : M.Port}
    (live : X.IsLivePort p) :
    ∃ Y ∈ ([X.piece A, X.remainder A] : M.CutMolecule), ∃ q : M.Port,
      Y.IsLivePort q ∧ M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) := by
  by_cases selected : M.portAtom p ∈ A
  · exact ⟨X.piece A, by simp, p, piece_live_of_live full selected live,
      M.sameMaximalOvSegment_refl _⟩
  by_cases remainderLive : (X.remainder A).portForm p ≠ .nonemptyEnd .fixed
  · exact ⟨X.remainder A, by simp, p,
      ⟨Finset.mem_sdiff.mpr ⟨live.1, selected⟩, remainderLive⟩,
      M.sameMaximalOvSegment_refl _⟩
  have fixed : (X.remainder A).portForm p = .nonemptyEnd .fixed := not_not.mp remainderLive
  have deadNew := CutComponent.dead_of_portForm_eq_fixed M full (X.remainder A) fixed
  have deadOld : ¬ X.dead (M.portEdge p) := by
    intro dead
    rw [(X.remainder A).portForm_of_dead (Or.inl dead), ← X.portForm_of_dead dead] at fixed
    exact live.2 fixed
  obtain ⟨a, selectedAtom, segment⟩ := deadNew.resolve_left deadOld
  obtain ⟨q, owner, same⟩ := (M.mem_segmentAtoms _ _).mp segment
  have qNotDead : ¬ X.dead (M.portEdge q) :=
    fun dead => deadOld (X.dead_congr (M.sameMaximalOvSegment_symm same) dead)
  exact ⟨X.piece A, by simp, q, ⟨owner ▸ selectedAtom,
    CutComponent.portForm_ne_fixed_of_not_dead M full (X.piece A) qNotDead⟩, same⟩

private theorem live_at_positive_degree {M : RawIncidence} {X : M.CutComponent}
    {n : M.Atom} (member : n ∈ X.atoms) (positive : 0 < X.degree n) :
    ∃ p : M.Port, M.portAtom p = n ∧ X.IsLivePort p := by
  obtain ⟨p, belongs⟩ := Finset.card_pos.mp positive
  obtain ⟨atAtom, notFixed⟩ := Finset.mem_filter.mp belongs
  have owner := (M.mem_portsAtAtom _ _).mp atAtom
  exact ⟨p, owner, owner ▸ member, notFixed⟩

private theorem split_live_atom {M : RawIncidence} (full : M.IsFull)
    {X : M.CutComponent} {m : M.Atom} {p : M.Port}
    (live : X.IsLivePort p) (two : (X.remainder {m}).IsTwo) :
    ∃ Y ∈ ([X.piece {m}, X.remainder {m}] : M.CutMolecule), ∃ q : M.Port,
      M.portAtom q = M.portAtom p ∧ Y.IsLivePort q := by
  by_cases selected : M.portAtom p ∈ ({m} : Finset M.Atom)
  · exact ⟨X.piece {m}, by simp, p, rfl, piece_live_of_live full selected live⟩
  have member : M.portAtom p ∈ (X.remainder {m}).atoms :=
    Finset.mem_sdiff.mpr ⟨live.1, selected⟩
  obtain ⟨n, atoms, degree, _⟩ := two
  have same : M.portAtom p = n := by simpa only [atoms, Finset.mem_singleton] using member
  have positive : 0 < (X.remainder {m}).degree (M.portAtom p) := by rw [same, degree]; omega
  obtain ⟨q, owner, qLive⟩ := live_at_positive_degree member positive
  exact ⟨X.remainder {m}, by simp, q, owner, qLive⟩

private theorem earlier_segment {M : RawIncidence} (full : M.IsFull)
    {before after : M.CutMolecule} {X : M.CutComponent} {m n : M.Atom} {p : M.Port}
    (prior : GoodnessContext.EarlierLivePort (before ++ X :: after) n p) :
    ∃ n' q, GoodnessContext.EarlierLivePort
      (before ++ X.piece {m} :: X.remainder {m} :: after) n' q ∧
      M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) := by
  obtain ⟨Y, member, atom, owner, live⟩ := prior
  rcases List.mem_append.mp member with inBefore | inRest
  · exact ⟨n, p, ⟨Y, List.mem_append_left _ inBefore, atom, owner, live⟩,
      M.sameMaximalOvSegment_refl _⟩
  rcases List.mem_cons.mp inRest with rfl | inAfter
  · obtain ⟨Z, inSplit, q, qLive, same⟩ := split_live_segment full (A := {m}) live
    refine ⟨M.portAtom q, q, ⟨Z, ?_, qLive.1, rfl, qLive⟩, same⟩
    apply List.mem_append_right
    exact List.mem_append_left after inSplit
  · exact ⟨n, p, ⟨Y, List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ inAfter)), atom, owner, live⟩,
      M.sameMaximalOvSegment_refl _⟩

private theorem earlier_atom {M : RawIncidence} (full : M.IsFull)
    {before after : M.CutMolecule} {X : M.CutComponent} {m n : M.Atom} {p : M.Port}
    (two : (X.remainder {m}).IsTwo)
    (prior : GoodnessContext.EarlierLivePort (before ++ X :: after) n p) :
    ∃ q, GoodnessContext.EarlierLivePort
      (before ++ X.piece {m} :: X.remainder {m} :: after) n q := by
  obtain ⟨Y, member, atom, owner, live⟩ := prior
  rcases List.mem_append.mp member with inBefore | inRest
  · exact ⟨p, Y, List.mem_append_left _ inBefore, atom, owner, live⟩
  rcases List.mem_cons.mp inRest with rfl | inAfter
  · obtain ⟨Z, inSplit, q, qOwner, qLive⟩ := split_live_atom full live two
    refine ⟨q, Z, ?_, (qOwner.trans owner) ▸ qLive.1, qOwner.trans owner, qLive⟩
    apply List.mem_append_right
    exact List.mem_append_left after inSplit
  · exact ⟨p, Y, List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ inAfter)), atom, owner, live⟩

private theorem positions_transfer {M : RawIncidence} {d : ℕ}
    {ctx : GoodnessContext d M}
    (phase : ∀ z ∈ ctx.restriction, ∀ e f, M.SameMaximalOvSegment e f → z.1 e = z.1 f)
    {e p q : M.Edge} (same : M.SameMaximalOvSegment p q)
    (near : ctx.PositionsNear e p) : ctx.PositionsNear e q := by
  intro z hz
  rw [← phase z hz p q same]
  exact near z hz

private theorem links_transfer {M : RawIncidence} {links : InitialLinkData M}
    {e p q : M.Edge} (same : M.SameMaximalOvSegment p q)
    (linked : LinksEdges links e p) : LinksEdges links e q := by
  obtain ⟨b, b', link, hb, hb', ends, left, right⟩ := linked
  exact ⟨b, b', link, hb, hb', ends, left,
    (M.sameMaximalOvSegment_symm same).trans right⟩

/-- A proper Lemma 12.6 singleton cut preserves every later old good
classification. Time witnesses stay at the same atom; positional/link
witnesses stay on the same original OV-segment. `two` is the actual output
of the nonprimitive cut, not an extra goodness assertion. -/
theorem q1217_refinement_later_good_transport {M : RawIncidence} (full : M.IsFull)
    {d : ℕ} (ctx : GoodnessContext d M)
    (phase : ∀ z ∈ ctx.restriction, ∀ e f, M.SameMaximalOvSegment e f → z.1 e = z.1 f)
    (before after : M.CutMolecule) (X Y : M.CutComponent) (m : M.Atom)
    (two : (X.remainder {m}).IsTwo)
    (good : ctx.IsGood (before ++ X :: after) Y) :
    ctx.IsGood (before ++ X.piece {m} :: X.remainder {m} :: after) Y := by
  rcases good with good | good | good | good | good
  · apply Or.inl
    obtain ⟨shape, n, atoms, e1, fixed, owner, cases⟩ := good
    refine ⟨shape, n, atoms, e1, fixed, owner, ?_⟩
    rcases cases with ⟨n', p, prior, near | positional⟩ | own
    · obtain ⟨q, qPrior⟩ := earlier_atom full two prior
      exact Or.inl ⟨n', q, qPrior, Or.inl near⟩
    · obtain ⟨n'', q, qPrior, same⟩ := earlier_segment full prior
      obtain ⟨e, free, atN, serial, close | linked⟩ := positional
      · exact Or.inl ⟨n'', q, qPrior, Or.inr ⟨e, free, atN, serial,
          Or.inl (positions_transfer phase same close)⟩⟩
      · exact Or.inl ⟨n'', q, qPrior, Or.inr ⟨e, free, atN, serial,
          Or.inr (links_transfer same linked)⟩⟩
    · exact Or.inr own
  · exact Or.inr (Or.inl good)
  · exact Or.inr (Or.inr (Or.inl good))
  · exact Or.inr (Or.inr (Or.inr (Or.inl good)))
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
    obtain ⟨shape, n, atoms, cases⟩ := good
    refine ⟨shape, n, atoms, ?_⟩
    rcases cases with ⟨n', p, prior, e, free, owner, close | linked⟩ | own
    · obtain ⟨n'', q, qPrior, same⟩ := earlier_segment full prior
      exact Or.inl ⟨n'', q, qPrior, e, free, owner,
        Or.inl (positions_transfer phase same close)⟩
    · obtain ⟨n'', q, qPrior, same⟩ := earlier_segment full prior
      exact Or.inl ⟨n'', q, qPrior, e, free, owner,
        Or.inr (links_transfer same linked)⟩
    · exact Or.inr own

/-- The corrected initial-gain alternative transports with the same
original gain set and same original bottom port. The scalar is not
multiplied again when an old positional witness changes live port. -/
theorem q1217_refinement_later_initial_gain_good_transport
    {data : MoleculeData} (full : data.incidence.IsFull)
    {d : ℕ} (ctx : GoodnessContext d data.incidence) (gain : InitialGainSet data)
    (phase : ∀ z ∈ ctx.restriction, ∀ e f,
      data.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
    (before after : data.incidence.CutMolecule) (X Y : data.incidence.CutComponent)
    (m : data.incidence.Atom) (two : (X.remainder {m}).IsTwo)
    (good : InitialGainGoodness.Component.IsGood gain ctx (before ++ X :: after) Y) :
    InitialGainGoodness.Component.IsGood gain ctx
      (before ++ X.piece {m} :: X.remainder {m} :: after) Y := by
  rcases good with old | marked
  · exact Or.inl (q1217_refinement_later_good_transport full ctx phase before after X Y m two old)
  · exact Or.inr marked

end Boltzmann.HardSphere
