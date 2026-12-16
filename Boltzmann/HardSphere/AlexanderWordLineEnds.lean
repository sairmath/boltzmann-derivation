module

public import Boltzmann.HardSphere.AlexanderWordLineCarriers

/-!
# Actual unique endpoints of collision-word particle lines

The exterior gap slots give the source's unique bottom and top end on each
original particle. A vacant particle keeps its own single empty edge, which
is both ends. Endpoints are derived from the actual port-side laws, without
assuming a line-end or path certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Classical

namespace Boltzmann.HardSphere.AlexanderWordIncidence

open Boltzmann.Molecule

variable {N : ℕ} (word : List (AlexanderBackwardPair N))

/-- The literal gap before the first visit, also present on a vacant line. -/
def bottomGap (i : Fin N) : (incidence word).Edge := edgeNaming word ⟨i, 0⟩

/-- The literal gap after the last visit, also present on a vacant line. -/
def topGap (i : Fin N) : (incidence word).Edge :=
  edgeNaming word ⟨i, Fin.last (visits word i).card⟩

/-- The complete end carrier consists exactly of exterior gap slots. -/
theorem mem_endEdges_named_iff (e : Edge word) :
    edgeNaming word e ∈ (incidence word).endEdges ↔
      e.2.val = 0 ∨ e.2.val = (visits word e.1).card := by
  rw [RawIncidence.mem_endEdges, edgeForm_named]
  by_cases empty : (visits word e.1).card = 0
  · have first : e.2.val = 0 := by have bound := e.2.isLt; omega
    simp [edgeForm, empty, first]
  · simp only [edgeForm, ite_eq_right empty]
    split_ifs <;> simp_all

/-- A bottom port is strictly before its owner's final gap. -/
theorem portEdge_val_lt_of_bottom (p : Port word) (side : portSide word p = .bottom) :
    (portEdge word p).2.val < (visits word (portEdge word p).1).card := by
  rcases p with ⟨i, k, s⟩
  cases s <;> simp_all [portSide, portEdge]

/-- A top port is strictly after its owner's initial gap. -/
theorem portEdge_val_pos_of_top (p : Port word) (side : portSide word p = .top) :
    0 < (portEdge word p).2.val := by
  rcases p with ⟨i, k, s⟩
  cases s <;> simp_all [portSide, portEdge]

/-- Bottom ends are precisely initial slots, including empty particle lines. -/
theorem isBottomEnd_named_iff (e : Edge word) :
    (incidence word).IsBottomEnd (edgeNaming word e) ↔ e.2.val = 0 := by
  rw [RawIncidence.isBottomEnd_iff, mem_endEdges_named_iff]
  constructor
  · rintro ⟨boundary, empty | ⟨p, member, side⟩⟩
    · have zero := (edgeForm_empty_iff word e).mp ((edgeForm_named word e).symm.trans empty)
      have bound := e.2.isLt
      omega
    · obtain ⟨q, rfl⟩ := (portNaming word).surjective p
      have edge : portEdge word q = e := by
        apply (edgeNaming word).injective
        exact (portEdge_named word q).symm.trans
          (((incidence word).mem_portsOfEdge _ _).mp member)
      have before := portEdge_val_lt_of_bottom word q ((portSide_named word q).symm.trans side)
      rw [edge] at before
      exact boundary.resolve_right (ne_of_lt before)
  · intro first
    refine ⟨Or.inl first, ?_⟩
    by_cases empty : (visits word e.1).card = 0
    · exact Or.inl ((edgeForm_named word e).trans ((edgeForm_empty_iff word e).mpr empty))
    · let p : Port word := ⟨e.1, ⟨0, Nat.pos_of_ne_zero empty⟩, false⟩
      have edge : portEdge word p = e := by
        rcases e with ⟨i, k⟩
        apply congrArg (fun slot : Fin ((visits word i).card + 1) => (⟨i, slot⟩ : Edge word))
        exact Fin.ext first.symm
      refine Or.inr ⟨portNaming word p, ?_, portSide_named word p⟩
      apply ((incidence word).mem_portsOfEdge _ _).mpr
      exact (portEdge_named word p).trans (congrArg (edgeNaming word) edge)

/-- Top ends are precisely final slots, including empty particle lines. -/
theorem isTopEnd_named_iff (e : Edge word) :
    (incidence word).IsTopEnd (edgeNaming word e) ↔
      e.2.val = (visits word e.1).card := by
  rw [RawIncidence.isTopEnd_iff, mem_endEdges_named_iff]
  constructor
  · rintro ⟨boundary, empty | ⟨p, member, side⟩⟩
    · have zero := (edgeForm_empty_iff word e).mp ((edgeForm_named word e).symm.trans empty)
      have bound := e.2.isLt
      omega
    · obtain ⟨q, rfl⟩ := (portNaming word).surjective p
      have edge : portEdge word q = e := by
        apply (edgeNaming word).injective
        exact (portEdge_named word q).symm.trans
          (((incidence word).mem_portsOfEdge _ _).mp member)
      have positive := portEdge_val_pos_of_top word q ((portSide_named word q).symm.trans side)
      rw [edge] at positive
      exact boundary.resolve_left (ne_of_gt positive)
  · intro last
    refine ⟨Or.inr last, ?_⟩
    by_cases empty : (visits word e.1).card = 0
    · exact Or.inl ((edgeForm_named word e).trans ((edgeForm_empty_iff word e).mpr empty))
    · have positive : 0 < (visits word e.1).card := Nat.pos_of_ne_zero empty
      let p : Port word := ⟨e.1, ⟨(visits word e.1).card - 1, by omega⟩, true⟩
      have edge : portEdge word p = e := by
        rcases e with ⟨i, k⟩
        apply congrArg (fun slot : Fin ((visits word i).card + 1) => (⟨i, slot⟩ : Edge word))
        apply Fin.ext
        change (visits word i).card - 1 + 1 = k.val
        change k.val = (visits word i).card at last
        change 0 < (visits word i).card at positive
        omega
      refine Or.inr ⟨portNaming word p, ?_, portSide_named word p⟩
      apply ((incidence word).mem_portsOfEdge _ _).mpr
      exact (portEdge_named word p).trans (congrArg (edgeNaming word) edge)

/-- The entire owned bottom-end fiber is its literal initial gap. -/
theorem bottomEndsOfLine_eq (i : Fin N) :
    (incidence word).bottomEndsOfLine ⟨i⟩ = {bottomGap word i} := by
  apply Finset.ext
  intro named
  obtain ⟨⟨j, k⟩, rfl⟩ := (edgeNaming word).surjective named
  rw [RawIncidence.mem_bottomEndsOfLine, isBottomEnd_named_iff, lineOfEdge_named,
    Finset.mem_singleton]
  constructor
  · rintro ⟨first, owner⟩
    have equal : j = i := congrArg Identity.val owner
    subst j
    exact congrArg (fun slot => edgeNaming word (⟨i, slot⟩ : Edge word)) (Fin.ext first)
  · intro edge
    have literal := (edgeNaming word).injective edge
    exact ⟨congrArg (fun e : Edge word => e.2.val) literal,
      congrArg (fun e : Edge word => (⟨e.1⟩ : LineId N)) literal⟩

/-- The entire owned top-end fiber is its literal final gap. -/
theorem topEndsOfLine_eq (i : Fin N) :
    (incidence word).topEndsOfLine ⟨i⟩ = {topGap word i} := by
  apply Finset.ext
  intro named
  obtain ⟨⟨j, k⟩, rfl⟩ := (edgeNaming word).surjective named
  rw [RawIncidence.mem_topEndsOfLine, isTopEnd_named_iff, lineOfEdge_named,
    Finset.mem_singleton]
  constructor
  · rintro ⟨last, owner⟩
    have equal : j = i := congrArg Identity.val owner
    subst j
    exact congrArg (fun slot => edgeNaming word (⟨i, slot⟩ : Edge word)) (Fin.ext last)
  · intro edge
    have literal := (edgeNaming word).injective edge
    have owner : j = i := congrArg (fun e : Edge word => e.1) literal
    subst j
    exact ⟨congrArg (fun e : Edge word => e.2.val) literal, rfl⟩

/-- The existing line-end certificate is constructed without premises. -/
theorem lineEndWellFormed : (incidence word).LineEndWellFormed := by
  constructor
  · rintro ⟨i⟩
    rw [bottomEndsOfLine_eq]
    exact Finset.card_singleton _
  · rintro ⟨i⟩
    rw [topEndsOfLine_eq]
    exact Finset.card_singleton _

/-- The source's uniquely chosen bottom end is the actual initial gap. -/
theorem bottomEndOf_eq (i : Fin N) :
    ((lineEndWellFormed word).bottomEndOf ⟨i⟩).1 = bottomGap word i := by
  have member := ((incidence word).mem_bottomEndsOfLine ⟨i⟩ _).mpr
    ⟨((lineEndWellFormed word).bottomEndOf ⟨i⟩).2,
      (lineEndWellFormed word).lineOfEdge_bottomEndOf ⟨i⟩⟩
  simpa only [bottomEndsOfLine_eq, Finset.mem_singleton] using member

/-- The source's uniquely chosen top end is the actual final gap. -/
theorem topEndOf_eq (i : Fin N) :
    ((lineEndWellFormed word).topEndOf ⟨i⟩).1 = topGap word i := by
  have member := ((incidence word).mem_topEndsOfLine ⟨i⟩ _).mpr
    ⟨((lineEndWellFormed word).topEndOf ⟨i⟩).2,
      (lineEndWellFormed word).lineOfEdge_topEndOf ⟨i⟩⟩
  simpa only [topEndsOfLine_eq, Finset.mem_singleton] using member

end Boltzmann.HardSphere.AlexanderWordIncidence
