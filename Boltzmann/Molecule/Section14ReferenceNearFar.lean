module

public import Boltzmann.Molecule.Section14RecordedFreeReference

/-!
# The two actual reference subcases give a good piece

Read Definition 9.4 on the literal component order. In the near case the
later reference piece is good, or the common piece has two nonserial free
ends. In the far case the actual 33A fixed ends are far by the proved phase
identification. The root reference may be initially fixed in origin.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

/-- The actual cut components in their recorded cutting order. -/
def section14RecordedPieces (M : RawIncidence)
    (steps : List (Finset M.Atom × Finset M.Atom)) : M.CutMolecule :=
  steps.map fun entry => (CutComponent.remainderOf M entry.1).piece entry.2

private theorem reference_get {M : RawIncidence} {steps : List (Finset M.Atom × Finset M.Atom)}
    (ref : Section14FreeReference M steps) :
    steps[ref.before.length]? = some (ref.remaining, {ref.creator}) := by
  have h := congrArg (fun rows => rows[ref.before.length]?) ref.record
  rw [List.getElem?_append_right le_rfl, Nat.sub_self] at h
  exact h

private theorem reference_before {M : RawIncidence} {steps : List (Finset M.Atom × Finset M.Atom)}
    (early late : Section14FreeReference M steps) (order : early.before.length < late.before.length) :
    (early.remaining, {early.creator}) ∈ late.before := by
  have take : steps.take late.before.length = late.before := by
    have h := congrArg (List.take late.before.length) late.record
    rw [List.take_left] at h
    exact h
  rw [← take]
  exact List.mem_of_getElem? ((List.getElem?_take_of_lt order).trans (reference_get early))

private theorem reference_same_position {M : RawIncidence}
    {steps : List (Finset M.Atom × Finset M.Atom)} (first second : Section14FreeReference M steps)
    (equal : first.before.length = second.before.length) :
    first.remaining = second.remaining ∧ first.creator = second.creator := by
  have one := reference_get first
  have two := reference_get second
  rw [equal] at one
  rw [one] at two
  obtain ⟨state, atoms⟩ := Prod.mk.inj (Option.some.inj two)
  exact ⟨state, Finset.singleton_inj.mp atoms⟩

private theorem near_earlier {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {steps : List (Finset M.Atom × Finset M.Atom)} (tail : List (Finset M.Atom × Finset M.Atom))
    (early late : Section14FreeReference M steps) (order : early.before.length < late.before.length)
    {d : ℕ} (ctx : GoodnessContext d M)
    (near : ctx.PositionsNear (M.portEdge late.port) (M.portEdge early.port)) :
    1 ≤ ctx.goodCount (M.section14RecordedPieces (steps ++ tail)) := by
  let X := (CutComponent.remainderOf M late.remaining).piece {late.creator}
  have earlier : GoodnessContext.EarlierLivePort (M.section14RecordedPieces late.before)
      early.creator early.port := by
    refine ⟨(CutComponent.remainderOf M early.remaining).piece {early.creator}, ?_,
      by rw [CutComponent.piece_atoms]; simp, early.owner, early.free.1, ?_⟩
    · exact List.mem_map.mpr ⟨(early.remaining, {early.creator}), reference_before early late order, rfl⟩
    · rw [early.free.2]
      intro impossible; cases impossible
  obtain ⟨fixed, owner, form, kept⟩ := M.section14_three_fixed_port path acyclic regular top bottom late.three
  have good : ctx.IsGood (M.section14RecordedPieces late.before) X := by
    refine Or.inl ⟨(CutComponent.piece_remainderOf_isThree_iff M path acyclic regular _ _).mpr late.three,
      late.creator, by rw [CutComponent.piece_atoms], fixed, kept, owner,
      Or.inl ⟨early.creator, early.port, earlier, Or.inr ⟨late.port, late.free, late.owner, ?_, Or.inl near⟩⟩⟩
    apply late.later_nonserial (fun empty => by simp only [empty, List.length_nil] at order; omega)
      fixed owner form
  apply ctx.one_le_goodCount_of_decomposition (l₁ := M.section14RecordedPieces late.before)
    (l₂ := M.section14RecordedPieces (late.after ++ tail)) (X := X) _ good
  have h := congrArg (fun rows => M.section14RecordedPieces (rows ++ tail)) late.record
  simpa only [section14RecordedPieces, List.append_assoc, List.cons_append, List.map_append, List.map_cons] using h

private theorem near_common {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {steps : List (Finset M.Atom × Finset M.Atom)} (tail : List (Finset M.Atom × Finset M.Atom))
    (first second : Section14FreeReference M steps) (equal : first.before.length = second.before.length)
    (notSame : ¬ M.SameMaximalOvSegment (M.portEdge first.port) (M.portEdge second.port))
    {d : ℕ} (ctx : GoodnessContext d M)
    (near : ctx.PositionsNear (M.portEdge first.port) (M.portEdge second.port)) :
    1 ≤ ctx.goodCount (M.section14RecordedPieces (steps ++ tail)) := by
  obtain ⟨state, creator⟩ := reference_same_position first second equal
  let X := (CutComponent.remainderOf M first.remaining).piece {first.creator}
  have secondFree : X.IsFreePort second.port := by
    change ((CutComponent.remainderOf M first.remaining).piece {first.creator}).IsFreePort second.port
    rw [state, creator]; exact second.free
  have owner : M.portAtom second.port = first.creator := second.owner.trans creator.symm
  have ends : X.EndPairAt first.creator first.port second.port := by
    refine ⟨first.owner, owner, ?_, ⟨first.free.1, .free, first.free.2⟩,
      ⟨secondFree.1, .free, secondFree.2⟩, ?_⟩
    · intro same; exact notSame (same ▸ M.sameMaximalOvSegment_refl _)
    · intro isO serial
      exact notSame (M.sameMaximalOvSegment_of_serialPortsAt (first.owner ▸ isO) serial)
  obtain ⟨fixed, fixedOwner, _, kept⟩ :=
    M.section14_three_fixed_port path acyclic regular top bottom first.three
  have good : ctx.IsGood (M.section14RecordedPieces first.before) X :=
    Or.inl ⟨(CutComponent.piece_remainderOf_isThree_iff M path acyclic regular _ _).mpr first.three,
      first.creator, by rw [CutComponent.piece_atoms], fixed, kept, fixedOwner,
      Or.inr ⟨first.port, second.port, ends, Or.inr (Or.inl near)⟩⟩
  apply ctx.one_le_goodCount_of_decomposition (l₁ := M.section14RecordedPieces first.before)
    (l₂ := M.section14RecordedPieces (first.after ++ tail)) (X := X) _ good
  have h := congrArg (fun rows => M.section14RecordedPieces (rows ++ tail)) first.record
  simpa only [section14RecordedPieces, List.append_assoc, List.cons_append, List.map_append, List.map_cons] using h

/-- The actual two-reference dichotomy gives at least one good piece in
both subcases. All phase equalities refer to the original base support;
no good-piece or numerical count premise is used. -/
theorem section14_reference_near_far (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {pre after : List (Finset M.Atom × Finset M.Atom)} {S : Finset M.Atom} {n1 n2 : M.Atom}
    (different : n1 ≠ n2) (pair : M.PieceIsThirtyThreeA S {n1, n2})
    {f1 f2 : M.Port} (owner1 : M.portAtom f1 = n1) (owner2 : M.portAtom f2 = n2)
    (fixed1 : M.portForm S f1 = .nonemptyEnd .fixed) (fixed2 : M.portForm S f2 = .nonemptyEnd .fixed)
    (first second : Section14FreeReference M pre)
    (notSame : ¬ M.SameMaximalOvSegment (M.portEdge first.port) (M.portEdge second.port))
    {d : ℕ} (epsilon : ℝ) (support : Set (Definition94Variables d M))
    (phase1 : ∀ z ∈ support, z.1 (M.portEdge first.port) = z.1 (M.portEdge f1))
    (phase2 : ∀ z ∈ support, z.1 (M.portEdge second.port) = z.1 (M.portEdge f2))
    (links : InitialLinkData M) (layers : LayerData M) (index : Fin 2) :
    let ctx : GoodnessContext d M := ⟨epsilon,
      support ∩ nearFarCases d M epsilon (M.portEdge first.port) (M.portEdge second.port) index, links, layers⟩
    1 ≤ ctx.goodCount (M.section14RecordedPieces (pre ++ (S, {n1, n2}) :: after)) := by
  intro ctx
  fin_cases index
  · have near : ctx.PositionsNear (M.portEdge first.port) (M.portEdge second.port) := fun _ hz => hz.2
    rcases lt_trichotomy first.before.length second.before.length with order | equal | order
    · exact near_earlier path acyclic regular top bottom _ first second order ctx near.symm
    · exact near_common path acyclic regular top bottom _ first second equal notSame ctx near
    · exact near_earlier path acyclic regular top bottom _ second first order ctx near
  · have kept (port : M.Port) (member : M.portAtom port ∈ ({n1, n2} : Finset M.Atom))
        (fixed : M.portForm S port = .nonemptyEnd .fixed) :
        ((CutComponent.remainderOf M S).piece {n1, n2}).IsFixedPort port := by
      refine ⟨member, ?_⟩
      rw [CutComponent.piece_remainderOf_portForm M path acyclic regular _ _ member]
      have h : port ∈ M.fixedPiecePortsAt S {n1, n2} (M.portAtom port) := by
        rw [M.fixedPiecePortsAt_eq path regular member]
        exact (M.mem_fixedPortsIn _ _ _).mpr ⟨rfl, fixed⟩
      exact ((M.mem_fixedPiecePortsAt _ _ _ _).mp h).2
    have good : ctx.IsGood (M.section14RecordedPieces pre)
        ((CutComponent.remainderOf M S).piece {n1, n2}) := by
      refine Or.inr (Or.inl ⟨(CutComponent.piece_remainderOf_isThirtyThreeA_iff M path acyclic regular _ _).mpr pair,
        n1, n2, different, by rw [CutComponent.piece_atoms], f1, f2,
        kept f1 (by rw [owner1]; simp) fixed1, owner1,
        kept f2 (by rw [owner2]; simp) fixed2, owner2, Or.inl ?_⟩)
      intro z hz
      have far := hz.2
      change nearThreshold d epsilon < dist (z.1 (M.portEdge first.port)).1
        (z.1 (M.portEdge second.port)).1 at far
      rw [phase1 z hz.1, phase2 z hz.1] at far
      exact le_of_lt far
    apply ctx.one_le_goodCount_of_decomposition (l₁ := M.section14RecordedPieces pre)
      (l₂ := M.section14RecordedPieces after) _ good
    simp only [section14RecordedPieces, List.map_append, List.map_cons]


/-- The near branch retains its actual recorded port witnesses: either
one Three has an internal nonserial free pair, or the later Three is near
a strictly earlier reference and avoids its own fixed serial pair.
These are precisely the position alternatives used by the native gains. -/
theorem section14_reference_near_position_witness (M : RawIncidence)
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (first second : Section14FreeReference M steps)
    (notSame : ¬ M.SameMaximalOvSegment (M.portEdge first.port) (M.portEdge second.port))
    {d : ℕ} (ctx : GoodnessContext d M)
    (near : ctx.PositionsNear (M.portEdge first.port) (M.portEdge second.port)) :
    (∃ ref : Section14FreeReference M steps, ∃ port : M.Port,
      ((CutComponent.remainderOf M ref.remaining).piece {ref.creator}).IsFreePort port ∧
      M.portAtom port = ref.creator ∧ ref.port ≠ port ∧
      (M.atomKind ref.creator = .O → ¬ M.SerialPortsAt ref.port port) ∧
      ctx.PositionsNear (M.portEdge ref.port) (M.portEdge port)) ∨
    (∃ early late : Section14FreeReference M steps,
      early.before.length < late.before.length ∧
      ctx.PositionsNear (M.portEdge late.port) (M.portEdge early.port) ∧
      ∀ fixed : M.Port, M.portAtom fixed = late.creator →
        M.portForm late.remaining fixed = .nonemptyEnd .fixed →
        M.atomKind late.creator = .O → ¬ M.SerialPortsAt late.port fixed) := by
  rcases lt_trichotomy first.before.length second.before.length with order | equal | order
  · refine Or.inr ⟨first, second, order, near.symm, ?_⟩
    exact second.later_nonserial
      (fun empty => by simp only [empty, List.length_nil] at order; omega)
  · obtain ⟨remaining, creator⟩ := reference_same_position first second equal
    refine Or.inl ⟨first, second.port, ?_, second.owner.trans creator.symm, ?_, ?_, near⟩
    · rw [remaining, creator]
      exact second.free
    · intro same
      exact notSame (same ▸ M.sameMaximalOvSegment_refl _)
    · intro isO serial
      exact notSame (M.sameMaximalOvSegment_of_serialPortsAt (first.owner ▸ isO) serial)
  · refine Or.inr ⟨second, first, order, near, ?_⟩
    exact first.later_nonserial
      (fun empty => by simp only [empty, List.length_nil] at order; omega)

end
end Boltzmann.Molecule.RawIncidence
