module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutMarkedRawRecovery

/-!
# Endpoint identity under retained fixed-end marks

Source: complete Definitions 3.1--3.3 and 3.6, printed pages 25--27; the
merge and operator discussion surrounding (5.87)--(5.94), pages 57--59;
and the ordinary submolecule rule Definition 8.1(3), pages 67--68 of the
locked paper.

Changing selected free nonempty ends to fixed ends preserves their actual
edge identities, side incidence and particle-line owners. Empty ends are
not marked and retain the convention that they belong to both side sets.
The resulting bottom-end equivalence repairs the dependent endpoint carrier
without asserting an incidence isomorphism that would forget end status.

Initial-link transport below uses exactly the original unordered endpoint
pairs and this identity-edge map. It preserves diagonal pairs, shared ends,
all link identities, and the derived particle-line pairs. No source-piece
endpoint data, layer data, full molecule certificate, label correspondence,
physical support or weighted equation-(5.88) identity is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule

namespace RawIncidence

/-- Admissible fixed-end marks change status, but not end membership on
either local side. No incidence well-formedness assumption is needed. -/
theorem withFixedEndMarks_isEndOnSide_iff
    (raw : RawIncidence) (marks : Finset raw.Edge)
    (free : ∀ edge ∈ marks, raw.edgeForm edge = .nonemptyEnd .free)
    (side : Side) (edge : raw.Edge) :
    (raw.withFixedEndMarks marks).IsEndOnSide side edge ↔
      raw.IsEndOnSide side edge := by
  by_cases marked : edge ∈ marks
  · simp [isEndOnSide_iff, mem_endEdges, withFixedEndMarks, marked,
      free edge marked, portsOfEdge]
  · simp [isEndOnSide_iff, mem_endEdges, withFixedEndMarks, marked, portsOfEdge]

/-- The same actual edges remain bottom ends after admissible marking. -/
theorem withFixedEndMarks_isBottomEnd_iff
    (raw : RawIncidence) (marks : Finset raw.Edge)
    (free : ∀ edge ∈ marks, raw.edgeForm edge = .nonemptyEnd .free)
    (edge : raw.Edge) :
    (raw.withFixedEndMarks marks).IsBottomEnd edge ↔ raw.IsBottomEnd edge :=
  raw.withFixedEndMarks_isEndOnSide_iff marks free .bottom edge

/-- The same actual edges remain top ends after admissible marking. -/
theorem withFixedEndMarks_isTopEnd_iff
    (raw : RawIncidence) (marks : Finset raw.Edge)
    (free : ∀ edge ∈ marks, raw.edgeForm edge = .nonemptyEnd .free)
    (edge : raw.Edge) :
    (raw.withFixedEndMarks marks).IsTopEnd edge ↔ raw.IsTopEnd edge :=
  raw.withFixedEndMarks_isEndOnSide_iff marks free .top edge

/-- The identity-edge equivalence repairs the bottom-end subtype while
retaining the actual endpoint edge, rather than choosing an end by its line. -/
def withFixedEndMarksBottomEndEquiv
    (raw : RawIncidence) (marks : Finset raw.Edge)
    (free : ∀ edge ∈ marks, raw.edgeForm edge = .nonemptyEnd .free) :
    raw.BottomEnd ≃ (raw.withFixedEndMarks marks).BottomEnd where
  toFun endEdge := ⟨endEdge.1,
    (raw.withFixedEndMarks_isBottomEnd_iff marks free endEdge.1).mpr endEdge.2⟩
  invFun endEdge := ⟨endEdge.1,
    (raw.withFixedEndMarks_isBottomEnd_iff marks free endEdge.1).mp endEdge.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem withFixedEndMarksBottomEndEquiv_apply_val
    (raw : RawIncidence) (marks : Finset raw.Edge)
    (free : ∀ edge ∈ marks, raw.edgeForm edge = .nonemptyEnd .free)
    (endEdge : raw.BottomEnd) :
    (raw.withFixedEndMarksBottomEndEquiv marks free endEdge).1 = endEdge.1 := rfl

@[simp] theorem withFixedEndMarksBottomEndEquiv_symm_apply_val
    (raw : RawIncidence) (marks : Finset raw.Edge)
    (free : ∀ edge ∈ marks, raw.edgeForm edge = .nonemptyEnd .free)
    (endEdge : (raw.withFixedEndMarks marks).BottomEnd) :
    ((raw.withFixedEndMarksBottomEndEquiv marks free).symm endEdge).1 =
      endEdge.1 := rfl

@[simp] theorem withFixedEndMarksBottomEndEquiv_lineOfEdge
    (raw : RawIncidence) (marks : Finset raw.Edge)
    (free : ∀ edge ∈ marks, raw.edgeForm edge = .nonemptyEnd .free)
    (endEdge : raw.BottomEnd) :
    (raw.withFixedEndMarks marks).lineOfEdge
        (raw.withFixedEndMarksBottomEndEquiv marks free endEdge).1 =
      raw.lineOfEdge endEdge.1 := rfl

end RawIncidence

namespace InitialLinkData

/-- Transport the actual unordered initial-link endpoints along the
identity-edge bottom-end equivalence; raw link identities are unchanged. -/
def withFixedEndMarks {raw : RawIncidence} (links : InitialLinkData raw)
    (marks : Finset raw.Edge)
    (free : ∀ edge ∈ marks, raw.edgeForm edge = .nonemptyEnd .free) :
    InitialLinkData (raw.withFixedEndMarks marks) where
  linkEnds link := Sym2.map (raw.withFixedEndMarksBottomEndEquiv marks free)
    (links.linkEnds link)

@[simp] theorem linkEnds_withFixedEndMarks {raw : RawIncidence}
    (links : InitialLinkData raw) (marks : Finset raw.Edge)
    (free : ∀ edge ∈ marks, raw.edgeForm edge = .nonemptyEnd .free)
    (link : raw.Link) :
    (links.withFixedEndMarks marks free).linkEnds link =
      Sym2.map (raw.withFixedEndMarksBottomEndEquiv marks free)
        (links.linkEnds link) := rfl

/-- The full unordered line pair of each link is unchanged. The endpoint
certificates are explicit and may be any proofs of the indicated properties. -/
theorem linkLines_withFixedEndMarks {raw : RawIncidence}
    (links : InitialLinkData raw) (marks : Finset raw.Edge)
    (free : ∀ edge ∈ marks, raw.edgeForm edge = .nonemptyEnd .free)
    (ends : raw.LineEndWellFormed)
    (markedEnds : (raw.withFixedEndMarks marks).LineEndWellFormed)
    (link : raw.Link) :
    (links.withFixedEndMarks marks free).linkLines markedEnds link =
      links.linkLines ends link := by
  change markedEnds.bottomEndPairEquivLinePair
      (Sym2.map (raw.withFixedEndMarksBottomEndEquiv marks free)
        (links.linkEnds link)) =
    ends.bottomEndPairEquivLinePair (links.linkEnds link)
  induction links.linkEnds link using Sym2.inductionOn with
  | _ first second => rfl

end InitialLinkData

end Boltzmann.Molecule

end
