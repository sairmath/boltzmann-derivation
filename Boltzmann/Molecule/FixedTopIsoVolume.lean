module

public import Boltzmann.Molecule.Isomorphism
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration

/-!
# Literal fixed-top and complementary native-volume transport

The existing incidence isomorphism supplies actual edge/line reindexings.
This proves the fixed/complement chart and coefficient-one native volume
step; it is not a retained-contact kernel identity or source premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedTopIsoVolume

open Classical MeasureTheory RetainedFixedTopDisintegration

noncomputable section

variable {M N : RawIncidence}

theorem fixed_mem_map (iso : RawIncidenceIso M N) (edge : M.Edge) :
    iso.edgeEquiv edge ∈ N.fixedEndEdges ↔ edge ∈ M.fixedEndEdges := by
  rw [N.mem_fixedEndEdges, M.mem_fixedEndEdges, iso.edgeForm_map]

def fixedEdgeEquiv (iso : RawIncidenceIso M N) : FixedTopEdge M ≃ FixedTopEdge N :=
  iso.topEndEquiv.subtypeEquiv (fun edge => (fixed_mem_map iso edge.1).symm)

theorem topEnd_map (iso : RawIncidenceIso M N)
    (mPath : M.LinePathWellFormed) (nPath : N.LinePathWellFormed) (line : M.Line) :
    nPath.lineEnds.topEndOf (iso.lineEquiv line) =
      iso.topEndEquiv (mPath.lineEnds.topEndOf line) := by
  have same : nPath.lineEnds = iso.lineEndWellFormed mPath.lineEnds := Subsingleton.elim _ _
  rw [same, iso.topEndOf_map]

def complementLineEquiv (iso : RawIncidenceIso M N)
    (mPath : M.LinePathWellFormed) (nPath : N.LinePathWellFormed) :
    ComplementTopLine mPath ≃ ComplementTopLine nPath :=
  iso.lineEquiv.subtypeEquiv (fun line => by
    rw [topEnd_map iso mPath nPath, RawIncidenceIso.coe_topEndEquiv, fixed_mem_map])

def fixedPhaseEquiv (iso : RawIncidenceIso M N) (d : ℕ) :
    FixedTopPhase d M ≃ᵐ FixedTopPhase d N :=
  MeasurableEquiv.piCongrLeft (fun _ : FixedTopEdge N => PhasePoint d) (fixedEdgeEquiv iso)

def complementPhaseEquiv (iso : RawIncidenceIso M N)
    (mPath : M.LinePathWellFormed) (nPath : N.LinePathWellFormed) (d : ℕ) :
    ComplementTopPhase d mPath ≃ᵐ ComplementTopPhase d nPath :=
  MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine nPath => PhasePoint d)
    (complementLineEquiv iso mPath nPath)

theorem measurePreserving_complementPhaseEquiv (iso : RawIncidenceIso M N)
    (mPath : M.LinePathWellFormed) (nPath : N.LinePathWellFormed) (d : ℕ) :
    MeasurePreserving (complementPhaseEquiv iso mPath nPath d)
      (volume : Measure (ComplementTopPhase d mPath))
      (volume : Measure (ComplementTopPhase d nPath)) :=
  volume_measurePreserving_piCongrLeft (fun _ : ComplementTopLine nPath => PhasePoint d)
    (complementLineEquiv iso mPath nPath)

theorem topSplit_transport (iso : RawIncidenceIso M N)
    (mPath : M.LinePathWellFormed) (nPath : N.LinePathWellFormed) (d : ℕ)
    (top : Definition73LinePhaseConfiguration d M) :
    topSplit nPath
        (MeasurableEquiv.piCongrLeft (fun _ : N.Line => PhasePoint d) iso.lineEquiv top) =
      (fixedPhaseEquiv iso d (topSplit mPath top).1,
        complementPhaseEquiv iso mPath nPath d (topSplit mPath top).2) := by
  rw [topSplit_apply, topSplit_apply]
  apply Prod.ext
  · funext edge
    obtain ⟨old, rfl⟩ := (fixedEdgeEquiv iso).surjective edge
    change (MeasurableEquiv.piCongrLeft (fun _ : N.Line => PhasePoint d) iso.lineEquiv top)
      (N.lineOfEdge (iso.edgeEquiv old.1.1)) =
      (MeasurableEquiv.piCongrLeft (fun _ : FixedTopEdge N => PhasePoint d)
        (fixedEdgeEquiv iso) (fun e => top (M.lineOfEdge e.1.1))) (fixedEdgeEquiv iso old)
    rw [iso.lineOfEdge_map, MeasurableEquiv.piCongrLeft_apply_apply,
      MeasurableEquiv.piCongrLeft_apply_apply]
  · funext line
    obtain ⟨old, rfl⟩ := (complementLineEquiv iso mPath nPath).surjective line
    change (MeasurableEquiv.piCongrLeft (fun _ : N.Line => PhasePoint d) iso.lineEquiv top)
      (iso.lineEquiv old.1) =
      (MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine nPath => PhasePoint d)
        (complementLineEquiv iso mPath nPath) (fun l => top l.1))
        (complementLineEquiv iso mPath nPath old)
    rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]

theorem topSplit_symm_transport (iso : RawIncidenceIso M N)
    (mPath : M.LinePathWellFormed) (nPath : N.LinePathWellFormed) (d : ℕ)
    (fixed : FixedTopPhase d M) (other : ComplementTopPhase d mPath) :
    MeasurableEquiv.piCongrLeft (fun _ : N.Line => PhasePoint d) iso.lineEquiv
        ((topSplit mPath).symm (fixed, other)) =
      (topSplit nPath).symm (fixedPhaseEquiv iso d fixed,
        complementPhaseEquiv iso mPath nPath d other) := by
  apply (topSplit nPath).injective
  rw [topSplit_transport, (topSplit mPath).apply_symm_apply,
    (topSplit nPath).apply_symm_apply]

end

end Boltzmann.Molecule.FixedTopIsoVolume
