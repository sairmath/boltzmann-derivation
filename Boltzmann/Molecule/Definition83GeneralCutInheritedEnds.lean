module

public import Boltzmann.Molecule.Definition83GeneralCutLinePath

/-!
# Exact inherited ends in the relined general cut

All original nonbond ends are retained by their own `Sum.inl` identity before
finite edge naming. Their forms, complete port fibers, side fibers and atom
incidences remain literal after serial-component relining. Thus both actual
bottom-end and top-end embeddings include the same original empty ends.

No particle-line bijection is asserted. Layer values, root sentinels and
initial-link pairs are not inferred here; their later transport uses these
exact inherited-end embeddings and the original endpoint data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutInheritedEnds

open GeneralCutRaw GeneralCutArity GeneralCutLinePath

noncomputable section

variable {M : RawIncidence}

/-- An original end cannot be among the replaced original bonds. -/
def generalCutEndUntouched (hpath : M.LinePathWellFormed) (selection : Finset M.Atom)
    (edge : ↥M.endEdges) : UntouchedOriginalEdge hpath selection := by
  refine ⟨edge.val, ?_⟩
  intro affected
  have originalForm := (M.mem_endEdges edge.val).mp edge.property
  simp only [affected.1, reduceCtorEq, or_self] at originalForm

variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

/-- The same original end identity in the actual relined target edge carrier. -/
def generalCutRetainedEnd (edge : ↥M.endEdges) :
    (generalCutIncidence hpath hacyclic selection).Edge :=
  generalCutEdgeNaming hpath hacyclic selection
    (Sum.inl (generalCutEndUntouched hpath selection edge))

/-- Decoding retains the literal old end, not an arbitrary edge of equal size. -/
theorem generalCutRetainedEnd_decode (edge : ↥M.endEdges) :
    generalCutEdgeEquiv hpath hacyclic selection
      (generalCutRetainedEnd hpath hacyclic selection edge) =
        Sum.inl (generalCutEndUntouched hpath selection edge) :=
  (generalCutEdgeNaming hpath hacyclic selection).symm_apply_apply _

/-- Distinct old ends remain distinct after cut-edge naming and relining. -/
theorem generalCutRetainedEnd_injective :
    Function.Injective (generalCutRetainedEnd hpath hacyclic selection) := by
  intro first second equal
  have same := Sum.inl.inj ((generalCutEdgeNaming hpath hacyclic selection).injective equal)
  apply Subtype.ext
  exact congrArg (fun edge : UntouchedOriginalEdge hpath selection => edge.val) same

/-- Free, fixed and empty statuses are retained exactly. -/
theorem generalCutRetainedEnd_form (edge : ↥M.endEdges) :
    (generalCutIncidence hpath hacyclic selection).edgeForm
      (generalCutRetainedEnd hpath hacyclic selection edge) = M.edgeForm edge.val :=
  generalCutRaw_untouched_edgeForm hpath hacyclic selection
    (generalCutEndUntouched hpath selection edge)

/-- The whole port fiber is the original fiber, including the empty case. -/
theorem generalCutRetainedEnd_ports (edge : ↥M.endEdges) :
    (generalCutIncidence hpath hacyclic selection).portsOfEdge
      (generalCutRetainedEnd hpath hacyclic selection edge) = M.portsOfEdge edge.val :=
  generalCutRaw_untouched_ports hpath hacyclic selection
    (generalCutEndUntouched hpath selection edge)

/-- Side fibers retain the actual original port identities. -/
theorem generalCutRetainedEnd_portsOnSide (edge : ↥M.endEdges) (side : Side) :
    (generalCutIncidence hpath hacyclic selection).portsOfEdgeOnSide
      (generalCutRetainedEnd hpath hacyclic selection edge) side =
        M.portsOfEdgeOnSide edge.val side :=
  generalCutRaw_untouched_portsOnSide hpath hacyclic selection
    (generalCutEndUntouched hpath selection edge) side

/-- An original port lands at this inherited edge exactly when it did before. -/
theorem generalCutRetainedEnd_portEdge_iff (edge : ↥M.endEdges) (port : M.Port) :
    (generalCutIncidence hpath hacyclic selection).portEdge port =
        generalCutRetainedEnd hpath hacyclic selection edge ↔
      M.portEdge port = edge.val :=
  generalCutRaw_untouched_fiber hpath hacyclic selection
    (generalCutEndUntouched hpath selection edge) port

/-- Inherited endpoint incidence keeps both the literal atom and local side. -/
theorem generalCutRetainedEnd_edgeAtAtomOnSide_iff
    (edge : ↥M.endEdges) (atom : M.Atom) (side : Side) :
    (generalCutIncidence hpath hacyclic selection).EdgeAtAtomOnSide atom side
        (generalCutRetainedEnd hpath hacyclic selection edge) ↔
      M.EdgeAtAtomOnSide atom side edge.val := by
  constructor
  · intro incident
    obtain ⟨port, atomEq, sideEq, edgeEq⟩ :=
      ((generalCutIncidence hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mp incident
    exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, atomEq, sideEq,
      (generalCutRetainedEnd_portEdge_iff hpath hacyclic selection edge port).mp edgeEq⟩
  · intro incident
    obtain ⟨port, atomEq, sideEq, edgeEq⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp incident
    exact ((generalCutIncidence hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨port, atomEq, sideEq,
        (generalCutRetainedEnd_portEdge_iff hpath hacyclic selection edge port).mpr edgeEq⟩

/-- Both side predicates are preserved exactly, so an empty end stays on
both sides rather than being discarded or assigned an invented port. -/
theorem generalCutRetainedEnd_isEndOnSide_iff (edge : ↥M.endEdges) (side : Side) :
    (generalCutIncidence hpath hacyclic selection).IsEndOnSide side
        (generalCutRetainedEnd hpath hacyclic selection edge) ↔
      M.IsEndOnSide side edge.val := by
  rw [RawIncidence.isEndOnSide_iff, M.isEndOnSide_iff,
    RawIncidence.mem_endEdges, M.mem_endEdges,
    generalCutRetainedEnd_form, generalCutRetainedEnd_ports]
  rfl

/-- Exact original-bottom-end embedding, including every original empty end. -/
def generalCutBottomEndEmbedding :
    M.BottomEnd ↪ (generalCutIncidence hpath hacyclic selection).BottomEnd where
  toFun edge :=
    ⟨generalCutRetainedEnd hpath hacyclic selection
      ⟨edge.val, ((M.isBottomEnd_iff edge.val).mp edge.property).1⟩,
      (generalCutRetainedEnd_isEndOnSide_iff hpath hacyclic selection _ .bottom).mpr edge.property⟩
  inj' := by
    intro first second equal
    have same := generalCutRetainedEnd_injective hpath hacyclic selection
      (congrArg Subtype.val equal)
    apply Subtype.ext
    exact congrArg (fun edge : ↥M.endEdges => edge.val) same

/-- Exact original-top-end embedding; layer/root status is not inferred here. -/
def generalCutTopEndEmbedding :
    M.TopEnd ↪ (generalCutIncidence hpath hacyclic selection).TopEnd where
  toFun edge :=
    ⟨generalCutRetainedEnd hpath hacyclic selection
      ⟨edge.val, ((M.isTopEnd_iff edge.val).mp edge.property).1⟩,
      (generalCutRetainedEnd_isEndOnSide_iff hpath hacyclic selection _ .top).mpr edge.property⟩
  inj' := by
    intro first second equal
    have same := generalCutRetainedEnd_injective hpath hacyclic selection
      (congrArg Subtype.val equal)
    apply Subtype.ext
    exact congrArg (fun edge : ↥M.endEdges => edge.val) same

/-- A bottom-end embedding uses precisely the old edge's explicit identity. -/
theorem generalCutBottomEndEmbedding_edge (edge : M.BottomEnd) :
    (generalCutBottomEndEmbedding hpath hacyclic selection edge).val =
      generalCutRetainedEnd hpath hacyclic selection
        ⟨edge.val, ((M.isBottomEnd_iff edge.val).mp edge.property).1⟩ := rfl

/-- A top-end embedding uses precisely the old edge's explicit identity. -/
theorem generalCutTopEndEmbedding_edge (edge : M.TopEnd) :
    (generalCutTopEndEmbedding hpath hacyclic selection edge).val =
      generalCutRetainedEnd hpath hacyclic selection
        ⟨edge.val, ((M.isTopEnd_iff edge.val).mp edge.property).1⟩ := rfl

theorem generalCutBottomEndEmbedding_form (edge : M.BottomEnd) :
    (generalCutIncidence hpath hacyclic selection).edgeForm
      (generalCutBottomEndEmbedding hpath hacyclic selection edge).val = M.edgeForm edge.val :=
  generalCutRetainedEnd_form hpath hacyclic selection _

theorem generalCutTopEndEmbedding_form (edge : M.TopEnd) :
    (generalCutIncidence hpath hacyclic selection).edgeForm
      (generalCutTopEndEmbedding hpath hacyclic selection edge).val = M.edgeForm edge.val :=
  generalCutRetainedEnd_form hpath hacyclic selection _

/-- Bottom endpoint incidence is read at the same original atom and side. -/
theorem generalCutBottomEndEmbedding_incidence_iff
    (edge : M.BottomEnd) (atom : M.Atom) (side : Side) :
    (generalCutIncidence hpath hacyclic selection).EdgeAtAtomOnSide atom side
        (generalCutBottomEndEmbedding hpath hacyclic selection edge).val ↔
      M.EdgeAtAtomOnSide atom side edge.val :=
  generalCutRetainedEnd_edgeAtAtomOnSide_iff hpath hacyclic selection _ atom side

/-- Top endpoint incidence is read at the same original atom and side. -/
theorem generalCutTopEndEmbedding_incidence_iff
    (edge : M.TopEnd) (atom : M.Atom) (side : Side) :
    (generalCutIncidence hpath hacyclic selection).EdgeAtAtomOnSide atom side
        (generalCutTopEndEmbedding hpath hacyclic selection edge).val ↔
      M.EdgeAtAtomOnSide atom side edge.val :=
  generalCutRetainedEnd_edgeAtAtomOnSide_iff hpath hacyclic selection _ atom side

/-- The two embeddings of a single original empty edge remain the very same
target edge, as required for its one-edge particle line. -/
theorem generalCutBottomTopEmbedding_empty_same_edge (edge : M.Edge)
    (empty : M.edgeForm edge = .emptyEnd) :
    (generalCutBottomEndEmbedding hpath hacyclic selection
      ⟨edge, M.isBottomEnd_of_emptyEnd empty⟩).val =
    (generalCutTopEndEmbedding hpath hacyclic selection
      ⟨edge, M.isTopEnd_of_emptyEnd empty⟩).val := rfl

end

end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutInheritedEnds
