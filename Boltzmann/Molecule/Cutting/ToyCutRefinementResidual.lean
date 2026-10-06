module

public import Boltzmann.Molecule.Cutting.ToyRefinementPiece

/-!
# Two residual restrictions on their original identities

Retaining `S' ⊆ S` inside the current fixed raw state on `S` gives the
same local incidence and forms as the direct current fixed raw state on
`S'`. The maps decode both existing retained carriers, with explicit
inverses for atoms and ports. An outer fixed boundary stays fixed even
when the inner relative segment is intact. No path certificate for the
raw prototype, particle-line equivalence, or link decomposition is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

private def subsetPreimageEquiv {α β : Type*} [DecidableEq β]
    {large small : Finset β} (e : α ≃ ↥large) (h : small ⊆ large) :
    {a : α // (e a).1 ∈ small} ≃ ↥small where
  toFun a := ⟨(e a.1).1, a.2⟩
  invFun b := ⟨e.symm ⟨b.1, h b.2⟩, by simp⟩
  left_inv a := by
    apply Subtype.ext
    exact e.injective (by simp)
  right_inv b := by
    apply Subtype.ext
    simp

variable (M : RawIncidence) (S S' : Finset M.Atom) (hsub : S' ⊆ S)

private abbrev R : RawIncidence := M.toyRefinementPiece S S
private abbrev T := M.toyRefinementAtoms S S'
private abbrev nested : RawIncidence := (R M S).toyRefinementPiece (T M S S') (T M S S')

include hsub in
private theorem ports_subset : M.toyFreePiecePorts S' ⊆ M.toyFreePiecePorts S := by
  intro p hp
  exact (M.mem_toyFreePiecePorts S p).mpr
    (hsub ((M.mem_toyFreePiecePorts S' p).mp hp))

/-- Decode the nested residual atom to the same original atom in `S'`. -/
def toyRefinementResidualAtomEquiv :
    (nested M S S').Atom ≃ (M.toyRefinementPiece S' S').Atom :=
  (((R M S).toyFreeAtomEquiv (T M S S')).trans
    (Equiv.subtypeEquivRight (fun _ => M.mem_toyRefinementAtoms S S' _))).trans
      ((subsetPreimageEquiv (M.toyFreeAtomEquiv S) hsub).trans
        (M.toyFreeAtomEquiv S').symm)

/-- Decode the nested residual port to the same original port retained by `S'`. -/
def toyRefinementResidualPortEquiv :
    (nested M S S').Port ≃ (M.toyRefinementPiece S' S').Port :=
  (((R M S).toyFreePortEquiv (T M S S')).trans
    (Equiv.subtypeEquivRight (fun p => by
      rw [(R M S).mem_toyFreePiecePorts, M.mem_toyRefinementAtoms,
        M.toyFreePiece_portAtom, M.mem_toyFreePiecePorts]))).trans
      ((subsetPreimageEquiv (M.toyFreePortEquiv S) (ports_subset M S S' hsub)).trans
        (M.toyFreePortEquiv S').symm)

private def residualEdgeMap (e : (nested M S S').Edge) :
    (M.toyRefinementPiece S' S').Edge :=
  (M.toyFreeEdgeEquiv S').symm
    ⟨(M.toyFreeEdgeEquiv S ((R M S).toyFreeEdgeEquiv (T M S S') e).1).1, by
      obtain ⟨p, hp, he⟩ := ((R M S).mem_toyFreePieceEdges (T M S S') _).mp
        ((R M S).toyFreeEdgeEquiv (T M S S') e).2
      apply (M.mem_toyFreePieceEdges S' _).mpr
      refine ⟨(M.toyFreePortEquiv S p).1, ?_, ?_⟩
      · rw [M.mem_toyRefinementAtoms, M.toyFreePiece_portAtom] at hp
        exact hp
      · rw [← he, M.toyFreePiece_portEdge]⟩

private theorem residualEdgeMap_decode (e : (nested M S S').Edge) :
    (M.toyFreeEdgeEquiv S' (residualEdgeMap M S S' e)).1 =
      (M.toyFreeEdgeEquiv S ((R M S).toyFreeEdgeEquiv (T M S S') e).1).1 := by
  simp only [residualEdgeMap, Equiv.apply_symm_apply]

/-- Decode both retained-edge names; injectivity follows from those same maps. -/
def toyRefinementResidualEdgeEmbedding :
    (nested M S S').Edge ↪ (M.toyRefinementPiece S' S').Edge where
  toFun := residualEdgeMap M S S'
  inj' := by
    intro e f he
    have h := congrArg (fun x => (M.toyFreeEdgeEquiv S' x).1) he
    rw [residualEdgeMap_decode, residualEdgeMap_decode] at h
    apply ((R M S).toyFreeEdgeEquiv (T M S S')).injective
    apply Subtype.ext
    exact (M.toyFreeEdgeEquiv S).injective (Subtype.ext h)

/-- The atom equivalence composes the two original atom decoders. -/
@[simp] theorem toyRefinementResidual_atom_decode (a : (nested M S S').Atom) :
    (M.toyFreeAtomEquiv S' (M.toyRefinementResidualAtomEquiv S S' hsub a)).1 =
      (M.toyFreeAtomEquiv S ((R M S).toyFreeAtomEquiv (T M S S') a).1).1 := by
  simp [toyRefinementResidualAtomEquiv, subsetPreimageEquiv]

/-- The port equivalence composes the two original port decoders. -/
@[simp] theorem toyRefinementResidual_port_decode (p : (nested M S S').Port) :
    (M.toyFreePortEquiv S' (M.toyRefinementResidualPortEquiv S S' hsub p)).1 =
      (M.toyFreePortEquiv S ((R M S).toyFreePortEquiv (T M S S') p).1).1 := by
  simp [toyRefinementResidualPortEquiv, subsetPreimageEquiv]

/-- The edge embedding composes the two original retained-edge decoders. -/
@[simp] theorem toyRefinementResidual_edge_decode (e : (nested M S S').Edge) :
    (M.toyFreeEdgeEquiv S' (M.toyRefinementResidualEdgeEmbedding S S' e)).1 =
      (M.toyFreeEdgeEquiv S ((R M S).toyFreeEdgeEquiv (T M S S') e).1).1 :=
  residualEdgeMap_decode M S S' e

private theorem residual_portAtom (p : (nested M S S').Port) :
    (M.toyRefinementPiece S' S').portAtom (M.toyRefinementResidualPortEquiv S S' hsub p) =
      M.toyRefinementResidualAtomEquiv S S' hsub ((nested M S S').portAtom p) := by
  apply (M.toyFreeAtomEquiv S').injective
  apply Subtype.ext
  rw [M.toyFreePiece_portAtom, M.toyRefinementResidual_port_decode,
    M.toyRefinementResidual_atom_decode, (R M S).toyFreePiece_portAtom,
    M.toyFreePiece_portAtom]

private theorem residual_portEdge (p : (nested M S S').Port) :
    (M.toyRefinementPiece S' S').portEdge (M.toyRefinementResidualPortEquiv S S' hsub p) =
      M.toyRefinementResidualEdgeEmbedding S S' ((nested M S S').portEdge p) := by
  apply (M.toyFreeEdgeEquiv S').injective
  apply Subtype.ext
  rw [M.toyFreePiece_portEdge, M.toyRefinementResidual_port_decode,
    M.toyRefinementResidual_edge_decode, (R M S).toyFreePiece_portEdge,
    M.toyFreePiece_portEdge]

include hsub in
private theorem residual_edgeForm (hC : M.IsCMolecule) (e : (nested M S S').Edge) :
    (M.toyRefinementPiece S' S').edgeForm (M.toyRefinementResidualEdgeEmbedding S S' e) =
      (nested M S S').edgeForm e := by
  let f := ((R M S).toyFreeEdgeEquiv (T M S S') e).1
  let g := (M.toyFreeEdgeEquiv S f).1
  have hi : (R M S).SegmentIntact (T M S S') f ↔ M.segmentAtoms g ∩ S ⊆ S' :=
    M.toyRefinementPiece_intact_iff hC S S S' f
  change (if M.SegmentIntact S'
      (M.toyFreeEdgeEquiv S' (M.toyRefinementResidualEdgeEmbedding S S' e)).1
    then (M.toyFreePiece S').edgeForm (M.toyRefinementResidualEdgeEmbedding S S' e)
    else .nonemptyEnd .fixed) =
    (if (R M S).SegmentIntact (T M S S') f
    then ((R M S).toyFreePiece (T M S S')).edgeForm e else .nonemptyEnd .fixed)
  rw [M.toyFreePiece_edgeForm, M.toyRefinementResidual_edge_decode,
    (R M S).toyFreePiece_edgeForm]
  change (if M.SegmentIntact S' g then
    (if M.SegmentIntact S' g then M.edgeForm g else .nonemptyEnd .free)
    else .nonemptyEnd .fixed) =
    (if (R M S).SegmentIntact (T M S S') f then
      (if (R M S).SegmentIntact (T M S S') f then (R M S).edgeForm f
        else .nonemptyEnd .free) else .nonemptyEnd .fixed)
  by_cases hS : M.SegmentIntact S g
  · have hrel : (R M S).SegmentIntact (T M S S') f ↔ M.SegmentIntact S' g := by
      rw [hi, Finset.inter_eq_left.mpr hS]
      rfl
    have hform : (R M S).edgeForm f = M.edgeForm g := by
      change (if M.SegmentIntact S g then (M.toyFreePiece S).edgeForm f
        else .nonemptyEnd .fixed) = _
      rw [ite_eq_left hS, M.toyFreePiece_edgeForm]
      exact ite_eq_left hS
    by_cases hI : (R M S).SegmentIntact (T M S S') f
    · have hS' := hrel.mp hI
      rw [ite_eq_left hS', ite_eq_left hS', ite_eq_left hI, ite_eq_left hI]
      exact hform.symm
    · have hS' := mt hrel.mpr hI
      rw [ite_eq_right hS', ite_eq_right hI]
  · have hS' : ¬M.SegmentIntact S' g := fun h => hS (h.mono hsub)
    have hform : (R M S).edgeForm f = .nonemptyEnd .fixed := by
      change (if M.SegmentIntact S g then (M.toyFreePiece S).edgeForm f
        else .nonemptyEnd .fixed) = _
      exact ite_eq_right hS
    by_cases hI : (R M S).SegmentIntact (T M S S') f
    · rw [ite_eq_right hS', ite_eq_left hI, ite_eq_left hI]
      exact hform.symm
    · rw [ite_eq_right hS', ite_eq_right hI]

/-- The nested and direct fixed residuals have the same primitive readers
under their actual maps; old fixed boundaries cannot become free again. -/
theorem toyRefinementResidual_preserves (hC : M.IsCMolecule) :
    let U := nested M S S'
    let V := M.toyRefinementPiece S' S'
    let a := M.toyRefinementResidualAtomEquiv S S' hsub
    let p := M.toyRefinementResidualPortEquiv S S' hsub
    let e := M.toyRefinementResidualEdgeEmbedding S S'
    (∀ n, V.atomKind (a n) = U.atomKind n) ∧
    (∀ q, V.portAtom (p q) = a (U.portAtom q)) ∧
    (∀ q, V.portSide (p q) = U.portSide q) ∧
    (∀ q, V.portEdge (p q) = e (U.portEdge q)) ∧
    (∀ b, V.edgeForm (e b) = U.edgeForm b) := by
  refine ⟨?_, residual_portAtom M S S' hsub, ?_, residual_portEdge M S S' hsub,
    residual_edgeForm M S S' hsub hC⟩
  · intro a
    exact (M.toyRefinementPiece_isCMolecule hC S' S' _).trans
      ((R M S).toyRefinementPiece_isCMolecule
        (M.toyRefinementPiece_isCMolecule hC S S) _ _ _).symm
  · intro p
    change M.portSide (M.toyFreePortEquiv S'
      (M.toyRefinementResidualPortEquiv S S' hsub p)).1 =
      M.portSide (M.toyFreePortEquiv S ((R M S).toyFreePortEquiv (T M S S') p).1).1
    rw [M.toyRefinementResidual_port_decode]

/-- Every direct residual edge has an actual retained port. Its inverse
port yields a preimage for the composed edge decoder, hence an equivalence. -/
def toyRefinementResidualEdgeEquiv :
    (nested M S S').Edge ≃ (M.toyRefinementPiece S' S').Edge :=
  Equiv.ofBijective (M.toyRefinementResidualEdgeEmbedding S S')
    ⟨(M.toyRefinementResidualEdgeEmbedding S S').injective, by
      intro e
      obtain ⟨p, hp, he⟩ := (M.mem_toyFreePieceEdges S' _).mp
        (M.toyFreeEdgeEquiv S' e).2
      let q := (M.toyFreePortEquiv S').symm
        ⟨p, (M.mem_toyFreePiecePorts S' p).mpr hp⟩
      have hq : (M.toyRefinementPiece S' S').portEdge q = e := by
        apply (M.toyFreeEdgeEquiv S').injective
        apply Subtype.ext
        rw [M.toyFreePiece_portEdge]
        change M.portEdge ((M.toyFreePortEquiv S') ((M.toyFreePortEquiv S').symm _)).1 = _
        rw [Equiv.apply_symm_apply]
        exact he
      refine ⟨(nested M S S').portEdge
        ((M.toyRefinementResidualPortEquiv S S' hsub).symm q), ?_⟩
      have h := residual_portEdge M S S' hsub
        ((M.toyRefinementResidualPortEquiv S S' hsub).symm q)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm.trans hq⟩

/-- The edge equivalence keeps the already proved actual edge map. -/
@[simp] theorem toyRefinementResidualEdgeEquiv_apply (e : (nested M S S').Edge) :
    M.toyRefinementResidualEdgeEquiv S S' hsub e =
      M.toyRefinementResidualEdgeEmbedding S S' e := rfl

/-- Direct residual to nested residual, with the same inverse identity
maps, is the primitive interface needed for the next actual state update. -/
theorem toyRefinementResidual_symm_preserves (hC : M.IsCMolecule) :
    let U := nested M S S'
    let V := M.toyRefinementPiece S' S'
    let a := (M.toyRefinementResidualAtomEquiv S S' hsub).symm
    let p := (M.toyRefinementResidualPortEquiv S S' hsub).symm
    let e := (M.toyRefinementResidualEdgeEquiv S S' hsub).symm.toEmbedding
    (∀ n, U.atomKind (a n) = V.atomKind n) ∧
    (∀ q, U.portAtom (p q) = a (V.portAtom q)) ∧
    (∀ q, U.portSide (p q) = V.portSide q) ∧
    (∀ q, U.portEdge (p q) = e (V.portEdge q)) ∧
    (∀ b, U.edgeForm (e b) = V.edgeForm b) := by
  obtain ⟨hk, ha, hs, he, hf⟩ := M.toyRefinementResidual_preserves S S' hsub hC
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    simpa only [Equiv.apply_symm_apply] using
      (hk ((M.toyRefinementResidualAtomEquiv S S' hsub).symm a)).symm
  · intro p
    apply (M.toyRefinementResidualAtomEquiv S S' hsub).injective
    rw [Equiv.apply_symm_apply]
    simpa only [Equiv.apply_symm_apply] using
      (ha ((M.toyRefinementResidualPortEquiv S S' hsub).symm p)).symm
  · intro p
    simpa only [Equiv.apply_symm_apply] using
      (hs ((M.toyRefinementResidualPortEquiv S S' hsub).symm p)).symm
  · intro p
    apply (M.toyRefinementResidualEdgeEquiv S S' hsub).injective
    rw [Equiv.toEmbedding_apply, Equiv.apply_symm_apply,
      M.toyRefinementResidualEdgeEquiv_apply]
    simpa only [Equiv.apply_symm_apply] using
      (he ((M.toyRefinementResidualPortEquiv S S' hsub).symm p)).symm
  · intro e
    have h := hf ((M.toyRefinementResidualEdgeEquiv S S' hsub).symm e)
    rw [← M.toyRefinementResidualEdgeEquiv_apply S S' hsub, Equiv.apply_symm_apply] at h
    exact h.symm

end

end Boltzmann.Molecule.RawIncidence
