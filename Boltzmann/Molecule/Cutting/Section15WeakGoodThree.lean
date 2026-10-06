module

public import Boltzmann.Molecule.Cutting.Section15WeakCharge

/-!
# Section 15: the weak-degeneracy alternatives of good-three

Source: Definition 9.4(3a), equation (9.46), page 83, and Proposition
15.10(1), page 184. This is a sufficient all-C good-three criterion using
the first two alternatives of (9.46), not a redefinition of the complete
good/normal/bad classification. The earlier entries are actual original
state/cut pairs; the chronological-prefix interpretation is required when
this local criterion is applied to an executor.

All end witnesses and all support-wide inequalities retain their original
identities. In particular a weak velocity test is not silently changed to
an inequality between arbitrary edges or to pointwise varying witnesses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- The weak time/velocity subcases of (9.46), on the original cut record.
`prior` must be the earlier records, not an arbitrary set of nearby atoms. -/
def Section15WeakGoodThree (M : RawIncidence) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (prior : List (Finset M.Atom × Finset M.Atom))
    (S : Finset M.Atom) (a : M.Atom) : Prop :=
  M.PieceIsThree S {a} ∧ M.atomKind a = .C ∧
    (∃ fixed, fixed ∈ M.fixedPiecePortsAt S {a} a) ∧
      ((∃ p q : M.Port, M.portAtom p = a ∧ M.portAtom q = a ∧
        M.portEdge p ≠ M.portEdge q ∧
        (∃ status, M.piecePortForm S {a} p = .nonemptyEnd status) ∧
        (∃ status, M.piecePortForm S {a} q = .nonemptyEnd status) ∧
        ∀ z ∈ support, dist (z.1 (M.portEdge p)).2 (z.1 (M.portEdge q)).2 ≤
          initialLinkFarFactor d epsilon) ∨
      (∃ entry ∈ prior, ∃ b ∈ entry.2, ∃ p : M.Port,
        M.portAtom p = b ∧
        (M.piecePortForm entry.1 entry.2 p = .nonemptyEnd .free ∨
          M.piecePortForm entry.1 entry.2 p = .bond) ∧
        ∀ z ∈ support, |z.2 a - z.2 b| ≤ initialLinkFarFactor d epsilon))

/-- An incident original port cannot turn into an empty end. -/
theorem section15_piecePortForm_ne_emptyEnd (path : M.LinePathWellFormed)
    (allC : M.IsCMolecule) (S B : Finset M.Atom) (p : M.Port) :
    M.piecePortForm S B p ≠ .emptyEnd := by
  have original := M.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide path.emptyEndArity
    ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, rfl, rfl⟩)
  by_cases hs : M.SegmentIntact S (M.portEdge p)
  · by_cases hb : M.SegmentIntact B (M.portEdge p)
    · rw [M.piecePortForm_of_inside hs hb]
      exact original
    · by_cases next : ∃ target ∈ B, target ≠ M.portAtom p ∧ M.SeesAtom p target
      · rw [M.piecePortForm_eq_bond hs hb next]
        exact EdgeForm.noConfusion
      · rw [M.piecePortForm_eq_free hs hb next]
        exact EdgeForm.noConfusion
  · rw [M.piecePortForm_of_broken hs, M.portForm_of_broken_cAtom hs (allC _)]
    exact EdgeForm.noConfusion

/-- Every actual edge incident on a singleton C-piece is an end. -/
theorem section15_singleton_piecePort_end (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (S : Finset M.Atom) {a : M.Atom} {p : M.Port} (hp : M.portAtom p = a) :
    ∃ status, M.piecePortForm S {a} p = .nonemptyEnd status := by
  by_cases hs : M.SegmentIntact S (M.portEdge p)
  · by_cases ha : M.SegmentIntact {a} (M.portEdge p)
    · rw [M.piecePortForm_of_inside hs ha]
      cases form : M.edgeForm (M.portEdge p) with
      | nonemptyEnd status => exact ⟨status, rfl⟩
      | emptyEnd =>
        exact False.elim (M.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide path.emptyEndArity
          ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, rfl, rfl⟩) form)
      | bond =>
        let edge : M.BondEdge := ⟨M.portEdge p, form⟩
        have ends := M.section15_bond_endpoints_mem_segmentAtoms path.bondOrientation edge
        have parent := Finset.mem_singleton.mp (ha ends.1)
        have child := Finset.mem_singleton.mp (ha ends.2)
        have self : M.Parent a a :=
          (path.bondOrientation.parent_iff_exists_bondEdge a a).mpr
            ⟨edge, parent.symm, child.symm⟩
        exact False.elim (acyclic.precedes_irrefl a (M.precedes_of_parent self))
    · exact ⟨.free, M.piecePortForm_eq_free hs ha (by
        rintro ⟨b, hb, different, _⟩
        exact different ((Finset.mem_singleton.mp hb).trans hp.symm))⟩
  · exact ⟨.fixed, (M.piecePortForm_of_broken hs).trans
      (M.portForm_of_broken_cAtom hs (allC _))⟩

/-- A selected weak velocity test makes an actual singleton-three good
with its two original distinct ends and its actual fixed end. -/
theorem section15WeakCell_goodThree_of_velocity
    (orientation : M.BondOrientationWellFormed) (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (d : ℕ) (epsilon : ℝ)
    (profile : M.Section15WeakTest orientation A → Bool)
    (prior : List (Finset M.Atom × Finset M.Atom)) (S : Finset M.Atom)
    (pair : Σ a : M.AtomIn A,
      {p : M.Port // p ∈ M.portsAtAtom a.val} × {q : M.Port // q ∈ M.portsAtAtom a.val})
    (selected : profile (.inl pair) = true)
    (distinct : M.portEdge pair.2.1.val ≠ M.portEdge pair.2.2.val)
    (degree : M.pieceDegree S {pair.1.val} pair.1.val = 3) :
    M.Section15WeakGoodThree d epsilon (M.section15WeakCell orientation d epsilon profile)
      prior S pair.1.val := by
  have hp := (M.mem_portsAtAtom _ _).mp pair.2.1.property
  have hq := (M.mem_portsAtAtom _ _).mp pair.2.2.property
  refine ⟨⟨pair.1.val, rfl, degree⟩, allC _,
    M.toy_fixed_piece_port_of_degree_three top bottom degree, Or.inl ?_⟩
  refine ⟨pair.2.1.val, pair.2.2.val, hp, hq, distinct,
    M.section15_singleton_piecePort_end path acyclic allC S hp,
    M.section15_singleton_piecePort_end path acyclic allC S hq, ?_⟩
  intro z hz
  exact ((M.section15WeakCell_test_iff orientation hz (.inl pair)).mpr selected).2

/-- A positive-degree earlier component has an actual free end or bond
at the displayed atom, as required by (9.46)(i). -/
theorem section15_piece_positive_degree_nonfixed_port (path : M.LinePathWellFormed)
    (allC : M.IsCMolecule) {S B : Finset M.Atom} {a : M.Atom}
    (positive : 0 < M.pieceDegree S B a) :
    ∃ p : M.Port, M.portAtom p = a ∧
      (M.piecePortForm S B p = .nonemptyEnd .free ∨ M.piecePortForm S B p = .bond) := by
  obtain ⟨p, member⟩ := Finset.card_pos.mp positive
  obtain ⟨hp, notFixed⟩ := (M.mem_nonFixedPiecePortsIn S B a p).mp member
  refine ⟨p, hp, ?_⟩
  have notEmpty := M.section15_piecePortForm_ne_emptyEnd path allC S B p
  cases form : M.piecePortForm S B p with
  | bond => exact Or.inr rfl
  | emptyEnd => exact False.elim (notEmpty form)
  | nonemptyEnd status =>
    cases status with
    | free => exact Or.inl rfl
    | fixed => exact False.elim (notFixed form)

/-- A selected weak adjacent pair gives the time alternative of (9.46)
when its other endpoint is in an actual earlier positive-degree output. -/
theorem section15WeakCell_goodThree_of_pair
    (orientation : M.BondOrientationWellFormed) (path : M.LinePathWellFormed)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (d : ℕ) (epsilon : ℝ)
    (profile : M.Section15WeakTest orientation A → Bool)
    (prior : List (Finset M.Atom × Finset M.Atom)) (S : Finset M.Atom)
    (bond : {e : M.BondEdge // e ∈ M.bondsWithin orientation A})
    (selected : profile (.inr bond) = true)
    {a b : M.Atom}
    (ends : (orientation.parentAtom bond.val = a ∧ orientation.childAtom bond.val = b) ∨
      (orientation.childAtom bond.val = a ∧ orientation.parentAtom bond.val = b))
    (degree : M.pieceDegree S {a} a = 3)
    {entry : Finset M.Atom × Finset M.Atom} (earlier : entry ∈ prior)
    (member : b ∈ entry.2) (positive : 0 < M.pieceDegree entry.1 entry.2 b) :
    M.Section15WeakGoodThree d epsilon (M.section15WeakCell orientation d epsilon profile)
      prior S a := by
  obtain ⟨p, hp, form⟩ := M.section15_piece_positive_degree_nonfixed_port path allC positive
  refine ⟨⟨a, rfl, degree⟩, allC _, M.toy_fixed_piece_port_of_degree_three top bottom degree,
    Or.inr ⟨entry, earlier, b, member, p, hp, form, ?_⟩⟩
  intro z hz
  have close := (M.section15WeakCell_test_iff orientation hz (.inr bond)).mpr selected
  change |z.2 (orientation.parentAtom bond.val) - z.2 (orientation.childAtom bond.val)| ≤ _ at close
  rcases ends with ⟨hp, hc⟩ | ⟨hc, hp⟩
  · simpa only [hp, hc] using close
  · simpa only [hp, hc, abs_sub_comm] using close

/-- The criterion is stable under actual further support restrictions. -/
theorem Section15WeakGoodThree.restrict {d : ℕ} {epsilon : ℝ}
    {support smaller : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior : List (Finset M.Atom × Finset M.Atom)} {S : Finset M.Atom} {a : M.Atom}
    (good : M.Section15WeakGoodThree d epsilon support prior S a)
    (subset : smaller ⊆ support) :
    M.Section15WeakGoodThree d epsilon smaller prior S a := by
  obtain ⟨shape, kind, fixed, velocity | time⟩ := good
  · obtain ⟨p, q, hp, hq, different, pe, qe, close⟩ := velocity
    exact ⟨shape, kind, fixed, Or.inl ⟨p, q, hp, hq, different, pe, qe,
      fun z hz => close z (subset hz)⟩⟩
  · obtain ⟨entry, earlier, b, member, p, hp, form, close⟩ := time
    exact ⟨shape, kind, fixed, Or.inr ⟨entry, earlier, b, member, p, hp, form,
      fun z hz => close z (subset hz)⟩⟩

end
end Boltzmann.Molecule.RawIncidence
