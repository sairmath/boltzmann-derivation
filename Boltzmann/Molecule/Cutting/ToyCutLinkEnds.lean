module

public import Boltzmann.Molecule.Cutting.ToyCutRawArity
public import Boltzmann.Molecule.Cutting.ToyCutLineCarrier

/-!
# Original ends retained by the complete cut

Every original end has an actual edge copy after the cut. Its form and full
port fiber remain unchanged, since an end cannot cross the atom partition.
The maps below retain the original bottom/top end identities through the
subsequent serial-component relining. Empty ends are included and retain
their unique free-side copy. No old/new particle-line bijection is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

private theorem end_not_crosses (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) (edge : ↥M.endEdges) :
    ¬ M.ToyCutCrosses A edge.val := by
  intro crosses
  have hb := M.toyCutCrosses_form_bond A hpath crosses
  have he := (M.mem_endEdges edge.val).mp edge.property
  simp [hb] at he

private theorem end_copy_exists (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) (edge : ↥M.endEdges) :
    ∃ copy : (M.toyCutRaw A).Edge,
      (M.toyCutEdgeEquiv A copy).val.1 = edge.val := by
  have incident_copy (status : EndStatus)
      (hform : M.edgeForm edge.val = .nonemptyEnd status) :
      ∃ copy : (M.toyCutRaw A).Edge,
        (M.toyCutEdgeEquiv A copy).val.1 = edge.val := by
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hpath.nonemptyEndArity edge.val status hform)
    have hport : M.portEdge p = edge.val := (M.mem_portsOfEdge edge.val p).mp (by simp [hp])
    exact ⟨(M.toyCutRaw A).portEdge p, (M.toyCutRaw_portEdge_original A p).trans hport⟩
  rcases (M.mem_endEdges edge.val).mp edge.property with free | fixed | empty
  · exact incident_copy .free free
  · exact incident_copy .fixed fixed
  · let copy : ↥(M.toyCutEdgeCopies A) :=
      ⟨(edge.val, true), (M.mem_toyCutEdgeCopies A _ _).mpr (Or.inr ⟨empty, rfl⟩)⟩
    exact ⟨M.toyCutEdgeNaming A copy,
      congrArg (fun e : ↥(M.toyCutEdgeCopies A) => e.val.1)
        ((M.toyCutEdgeNaming A).symm_apply_apply copy)⟩

/-- The retained copy of an actual old end, selected among the actual edge
copies by its original identity. Ends never have a second cut-side copy. -/
def toyCutRetainedEnd (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) (edge : ↥M.endEdges) : (M.toyCutRaw A).Edge :=
  (M.end_copy_exists A hpath edge).choose

/-- Decoding the retained old end gives its original edge identity. -/
@[simp] theorem toyCutRetainedEnd_original (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) (edge : ↥M.endEdges) :
    (M.toyCutEdgeEquiv A (M.toyCutRetainedEnd A hpath edge)).val.1 = edge.val :=
  (M.end_copy_exists A hpath edge).choose_spec

/-- Every original free, fixed or empty end keeps its original edge form. -/
@[simp] theorem toyCutRetainedEnd_form (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) (edge : ↥M.endEdges) :
    (M.toyCutRaw A).edgeForm (M.toyCutRetainedEnd A hpath edge) =
      M.edgeForm edge.val := by
  rw [M.toyCutRaw_edgeForm, M.toyCutRetainedEnd_original,
    ite_eq_right (M.end_not_crosses A hpath edge)]

/-- The retained end has precisely its original ports; no empty end or
opposite-side incidence is silently removed. -/
@[simp] theorem toyCutRetainedEnd_ports (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) (edge : ↥M.endEdges) :
    (M.toyCutRaw A).portsOfEdge (M.toyCutRetainedEnd A hpath edge) =
      M.portsOfEdge edge.val := by
  rw [M.toyCutRaw_portsOfEdge_of_not_crosses A hpath]
  · rw [M.toyCutRetainedEnd_original]
  · simpa only [M.toyCutRetainedEnd_original] using M.end_not_crosses A hpath edge

private theorem retained_end_side (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) (edge : ↥M.endEdges) (side : Side) :
    (M.toyCutRaw A).IsEndOnSide side (M.toyCutRetainedEnd A hpath edge) ↔
      M.IsEndOnSide side edge.val := by
  rw [isEndOnSide_iff, M.isEndOnSide_iff, mem_endEdges, M.mem_endEdges,
    M.toyCutRetainedEnd_form, M.toyCutRetainedEnd_ports]

/-- The actual original-bottom-end embedding into the fully relined cut.
This includes empty ends and allows one old line to split into many lines. -/
def toyCutBottomEndEmbedding (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) : M.BottomEnd ↪ (M.toyCutRaw A).toyCutReline.BottomEnd where
  toFun edge :=
    ⟨M.toyCutRetainedEnd A hpath ⟨edge.val, ((M.isBottomEnd_iff edge.val).mp edge.property).1⟩,
      (M.retained_end_side A hpath _ .bottom).mpr edge.property⟩
  inj' := by
    intro first second equal
    apply Subtype.ext
    have decoded := congrArg
      (fun e : (M.toyCutRaw A).toyCutReline.BottomEnd =>
        (M.toyCutEdgeEquiv A e.val).val.1) equal
    simpa only [M.toyCutRetainedEnd_original] using decoded

/-- Bottom-end transport is tied to the original edge, not merely its old owner. -/
@[simp] theorem toyCutBottomEndEmbedding_original (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) (edge : M.BottomEnd) :
    (M.toyCutEdgeEquiv A (M.toyCutBottomEndEmbedding A hpath edge).val).val.1 = edge.val :=
  M.toyCutRetainedEnd_original A hpath _

/-- The analogous actual original-top-end embedding preserves the original
root endpoint; newly cut top ends are additional endpoints. -/
def toyCutTopEndEmbedding (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) : M.TopEnd ↪ (M.toyCutRaw A).toyCutReline.TopEnd where
  toFun edge :=
    ⟨M.toyCutRetainedEnd A hpath ⟨edge.val, ((M.isTopEnd_iff edge.val).mp edge.property).1⟩,
      (M.retained_end_side A hpath _ .top).mpr edge.property⟩
  inj' := by
    intro first second equal
    apply Subtype.ext
    have decoded := congrArg
      (fun e : (M.toyCutRaw A).toyCutReline.TopEnd =>
        (M.toyCutEdgeEquiv A e.val).val.1) equal
    simpa only [M.toyCutRetainedEnd_original] using decoded

/-- Top-end transport recovers the exact original edge identity. -/
@[simp] theorem toyCutTopEndEmbedding_original (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) (edge : M.TopEnd) :
    (M.toyCutEdgeEquiv A (M.toyCutTopEndEmbedding A hpath edge).val).val.1 = edge.val :=
  M.toyCutRetainedEnd_original A hpath _

end
end Boltzmann.Molecule.RawIncidence
