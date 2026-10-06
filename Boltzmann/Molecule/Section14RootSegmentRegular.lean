module

public import Boltzmann.Molecule.Section14RootSegmentLines

/-!
# Regularity of the actual Section 14 root-segment split

The original root is the only fixed end, as prescribed at the start of
Section 14. Every new fixed port is a top port on its maximal ov-segment.
Its original serial predecessor is on that same segment; it becomes a
free bottom end, or was already an original free bottom end. Thus the
actual output satisfies Definition 8.2, without an output regularity premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical RetainedFixedTopDisintegration
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M) (path : M.LinePathWellFormed)
  (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)

include path

private theorem root_port_side (port : M.Port) (atRoot : M.portEdge port = root.1.1) :
    M.portSide port = .top := by
  have rootForm := (M.mem_fixedEndEdges root.1.1).mp root.2
  rcases (M.isTopEnd_iff root.1.1).mp root.1.2 with ⟨_, empty | ⟨q, member, side⟩⟩
  · rw [rootForm] at empty
    cases empty
  · have same := M.fixedEnd_unique_port path rootForm atRoot
      ((M.mem_portsOfEdge _ _).mp member)
    exact (congrArg M.portSide same).trans side

include uniqueFixed

private theorem fixed_port (port : M.Port)
    (fixed : (raw root).edgeForm ((raw root).portEdge port) = .nonemptyEnd .fixed) :
    M.portSide port = .top ∧ M.SameMaximalOvSegment root.1.1 (M.portEdge port) := by
  change edgeForm root ((edgeNaming root).symm (edgeNaming root (portTarget root port))) = _ at fixed
  rw [Equiv.symm_apply_apply] at fixed
  unfold portTarget at fixed
  split_ifs at fixed with split
  · refine ⟨?_, split.2⟩
    cases side : M.portSide port with
    | bottom => simp only [side, edgeForm] at fixed; cases fixed
    | top => rfl
  · have originalFixed : M.edgeForm (M.portEdge port) = .nonemptyEnd .fixed := fixed
    have atRoot := uniqueFixed _ originalFixed
    exact ⟨root_port_side root path port atRoot,
      atRoot.symm ▸ M.sameMaximalOvSegment_refl root.1.1⟩

private theorem free_bottom_port (port : M.Port) (side : M.portSide port = .bottom)
    (same : M.SameMaximalOvSegment root.1.1 (M.portEdge port)) :
    (raw root).edgeForm ((raw root).portEdge port) = .nonemptyEnd .free := by
  change edgeForm root ((edgeNaming root).symm (edgeNaming root (portTarget root port))) = _
  rw [Equiv.symm_apply_apply]
  unfold portTarget
  split_ifs with split
  · simp only [edgeForm, side]
  · change M.edgeForm (M.portEdge port) = .nonemptyEnd .free
    cases form : M.edgeForm (M.portEdge port) with
    | bond => exact False.elim (split ⟨form, same⟩)
    | emptyEnd =>
        exact False.elim (M.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide path.emptyEndArity
          ((M.edgeAtAtomOnSide_iff (M.portAtom port) .bottom (M.portEdge port)).mpr
            ⟨port, rfl, side, rfl⟩) form)
    | nonemptyEnd status =>
        cases status with
        | free => rfl
        | fixed =>
            have top := root_port_side root path port (uniqueFixed _ form)
            rw [side] at top
            cases top

/-- Every actual output fixed port is an original top port on the root
ov-segment. This exposes the already proved port classification for the
Point 5 degree and DOWN-boundary consumers. -/
theorem incidence_fixed_port_on_original_root_segment (port : M.Port)
    (fixed : (incidence root).edgeForm ((incidence root).portEdge port) =
      .nonemptyEnd .fixed) :
    M.portSide port = .top ∧ M.SameMaximalOvSegment root.1.1 (M.portEdge port) :=
  fixed_port root path uniqueFixed port fixed

/-- The root segment's original bottom ports are literal free ends after
regularization. The root-first DOWN cut uses one as the initial-root
reference in Point 5's near/far split. -/
theorem incidence_bottom_port_on_original_root_segment_free (port : M.Port)
    (side : M.portSide port = .bottom)
    (same : M.SameMaximalOvSegment root.1.1 (M.portEdge port)) :
    (incidence root).edgeForm ((incidence root).portEdge port) = .nonemptyEnd .free :=
  free_bottom_port root path uniqueFixed port side same

/-- Figure 64's actual output is regular for the original one-fixed-root
boundary. No tree, recollision-zero or original-regularity assumption is used. -/
theorem incidence_isRegular : (incidence root).IsRegular := by
  intro atom isO edge fixed
  obtain ⟨q, qa, qe⟩ := ((incidence root).mem_edgesAtAtom _ _).mp fixed.1
  have qFixed : (raw root).edgeForm ((raw root).portEdge q) = .nonemptyEnd .fixed :=
    (congrArg (raw root).edgeForm qe).trans fixed.2
  obtain ⟨qs, sameQ⟩ := fixed_port root path uniqueFixed q qFixed
  obtain ⟨lower, serial⟩ := path.exists_serialAt_of_top_incidence
    ((M.edgeAtAtomOnSide_iff atom .top (M.portEdge q)).mpr ⟨q, qa, qs, rfl⟩)
  obtain ⟨p, pa, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
  have sameP : M.SameMaximalOvSegment root.1.1 (M.portEdge p) := by
    rw [pe]
    exact M.sameMaximalOvSegment_trans sameQ
      (M.sameMaximalOvSegment_symm (M.sameMaximalOvSegment_of_oSerialNext ⟨atom, isO, serial⟩))
  have paired : (raw root).SerialAt atom ((raw root).portEdge p) ((raw root).portEdge q) := by
    refine ⟨((raw root).edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, pa, ps, rfl⟩,
      ((raw root).edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, qa, qs, rfl⟩, ?_⟩
    rw [raw_lineOfPort, raw_lineOfPort, pe]
    exact serial.2.2
  have outputPair := ((raw root).toyCutReline_serialAt atom _ _).mpr paired
  rw [qe] at outputPair
  exact ⟨(raw root).portEdge p, fixed.2,
    free_bottom_port root path uniqueFixed p ps sameP, Or.inr outputPair⟩

end
end Boltzmann.Molecule.Section14RootSegment
