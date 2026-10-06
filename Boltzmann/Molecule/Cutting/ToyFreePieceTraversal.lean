module

public import Boltzmann.Molecule.Cutting.ToyFreePieceStructure
public import Boltzmann.Molecule.LinePathFromTraversalAlternatives

/-!
# Actual lower-closed line truncation for a free toy piece

A child-to-parent source traversal leaves a lower-closed set at most once.
We truncate the actual recursive traversal at that crossing bond, keeping
its original identity as the final free end. Exact owned-edge coverage is
proved pointwise; it is not inferred from a cardinality equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

theorem toyFreePiece_end_of_incidence (M : RawIncidence) (A : Finset M.Atom)
    (e : (M.toyFreePiece A).Edge) (n : (M.toyFreePiece A).Atom) (side : Side)
    (hi : (M.toyFreePiece A).EdgeAtAtomOnSide n side e)
    (he : (M.toyFreePiece A).edgeForm e ≠ .bond) :
    (M.toyFreePiece A).IsEndOnSide side e := by
  apply ((M.toyFreePiece A).isEndOnSide_iff side e).mpr
  refine ⟨?_, Or.inr ?_⟩
  · rw [(M.toyFreePiece A).mem_endEdges]
    cases hform : (M.toyFreePiece A).edgeForm e with
    | bond => exact False.elim (he hform)
    | emptyEnd => simp
    | nonemptyEnd status => cases status <;> simp
  · obtain ⟨p, _, hps, hpe⟩ := ((M.toyFreePiece A).edgeAtAtomOnSide_iff _ _ _).mp hi
    exact ⟨p, ((M.toyFreePiece A).mem_portsOfEdge _ _).mpr hpe, hps⟩

theorem toyFreePiece_not_bond (M : RawIncidence) (A : Finset M.Atom)
    (e : (M.toyFreePiece A).Edge)
    (h : M.edgeForm (M.toyFreeEdgeEquiv A e).1 ≠ .bond) :
    (M.toyFreePiece A).edgeForm e ≠ .bond := by
  rw [M.toyFreePiece_edgeForm]
  split_ifs
  · exact h
  · exact EdgeForm.noConfusion

/-- Lower closure is propagated down every actual parent step of a line. -/
theorem LineTraversal.toy_mem_start_of_mem_lowerClosed {M : RawIncidence}
    {A : Finset M.Atom}
    (hclosed : ∀ a ∈ A, ∀ b, M.Parent a b → b ∈ A)
    {incoming top : M.Edge} {start n : M.Atom}
    (walk : M.LineTraversal incoming start top) (hn : n ∈ walk.atoms) (hnA : n ∈ A) :
    start ∈ A := by
  induction walk with
  | finish =>
      simp only [LineTraversal.atoms, List.mem_singleton] at hn
      exact hn ▸ hnA
  | @step incoming bond top child parent serial via rest ih =>
      simp only [LineTraversal.atoms, List.mem_cons] at hn
      rcases hn with rfl | hn
      · exact hnA
      · exact hclosed parent (ih hn) child ⟨bond, via⟩

/-- A lower-closed source traversal is realized as an actual traversal of
the cut piece. Its edge and atom lists are literal sublists of the original
lists after the identity projection; edge membership is exactly retained. -/
theorem toyFreePiece_traversal (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A : Finset M.Atom}
    (hclosed : ∀ a ∈ A, ∀ b, M.Parent a b → b ∈ A)
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (htop : M.IsTopEnd top)
    (ei : (M.toyFreePiece A).Edge) (ai : (M.toyFreePiece A).Atom)
    (hei : (M.toyFreeEdgeEquiv A ei).1 = incoming)
    (hai : (M.toyFreeAtomEquiv A ai).1 = start) :
    ∃ (ti : (M.toyFreePiece A).Edge)
      (wi : (M.toyFreePiece A).LineTraversal ei ai ti),
      (wi.edges.map fun e => (M.toyFreeEdgeEquiv A e).1).Sublist walk.edges ∧
      (wi.atoms.map fun a => (M.toyFreeAtomEquiv A a).1).Sublist walk.atoms ∧
      (M.toyFreePiece A).IsTopEnd ti ∧
      ∀ e : (M.toyFreePiece A).Edge,
        (M.toyFreeEdgeEquiv A e).1 ∈ walk.edges ↔ e ∈ wi.edges := by
  have htopcard := M.card_portsOfEdge_le_one_of_mem_endEdges hpath
    ((M.isTopEnd_iff _).mp htop).1
  have htopNotBond : M.edgeForm top ≠ .bond := by
    have he := ((M.isTopEnd_iff _).mp htop).1
    rw [M.mem_endEdges] at he
    rcases he with he | he | he <;> rw [he] <;> exact EdgeForm.noConfusion
  induction walk generalizing ei ai with
  | @finish incoming top start serial =>
      have hsA : start ∈ A := hai ▸ (M.toyFreeAtomEquiv A ai).2
      obtain ⟨p, hps, _, hpt⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
      have htA : top ∈ M.toyFreePieceEdges A :=
        (M.mem_toyFreePieceEdges A _).mpr ⟨p, hps ▸ hsA, hpt⟩
      let ti := (M.toyFreeEdgeEquiv A).symm ⟨top, htA⟩
      have hti : (M.toyFreeEdgeEquiv A ti).1 = top :=
        congrArg Subtype.val ((M.toyFreeEdgeEquiv A).apply_symm_apply _)
      have hserial : (M.toyFreePiece A).SerialAt ai ei ti := by
        apply (M.toyFreePiece_serialAt A _ _ _).mpr
        simpa only [hai, hei, hti] using serial
      let wi : (M.toyFreePiece A).LineTraversal ei ai ti := .finish hserial
      refine ⟨ti, wi, ?_, ?_, ?_, ?_⟩
      · simp only [wi, LineTraversal.edges, List.map_cons, List.map_nil, hei, hti]
        exact List.Sublist.refl _
      · simp only [wi, LineTraversal.atoms, List.map_cons, List.map_nil, hai]
        exact List.Sublist.refl _
      · exact M.toyFreePiece_end_of_incidence A ti ai .top hserial.2.1
          (M.toyFreePiece_not_bond A ti (hti ▸ htopNotBond))
      · intro e
        simp only [wi, LineTraversal.edges, List.mem_cons, List.not_mem_nil, or_false]
        rw [← hei, ← hti, (M.toyFreeEdge_injective A).eq_iff,
          (M.toyFreeEdge_injective A).eq_iff]
  | @step incoming bond top child parent serial via rest ih =>
      have hcA : child ∈ A := hai ▸ (M.toyFreeAtomEquiv A ai).2
      obtain ⟨p, hpc, _, hpb⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
      have hbA : bond ∈ M.toyFreePieceEdges A :=
        (M.mem_toyFreePieceEdges A _).mpr ⟨p, hpc ▸ hcA, hpb⟩
      let bi := (M.toyFreeEdgeEquiv A).symm ⟨bond, hbA⟩
      have hbi : (M.toyFreeEdgeEquiv A bi).1 = bond :=
        congrArg Subtype.val ((M.toyFreeEdgeEquiv A).apply_symm_apply _)
      have hserial : (M.toyFreePiece A).SerialAt ai ei bi := by
        apply (M.toyFreePiece_serialAt A _ _ _).mpr
        simpa only [hai, hei, hbi] using serial
      by_cases hpA : parent ∈ A
      · let pi := (M.toyFreeAtomEquiv A).symm ⟨parent, hpA⟩
        have hpi : (M.toyFreeAtomEquiv A pi).1 = parent :=
          congrArg Subtype.val ((M.toyFreeAtomEquiv A).apply_symm_apply _)
        obtain ⟨ti, tail, he, ha, ht, hcover⟩ := ih htop bi pi hbi hpi htopcard htopNotBond
        have hvia : (M.toyFreePiece A).ParentVia bi pi ai := by
          apply (M.toyFreePiece_parentVia hpath hC A _ _ _).mpr
          simpa only [hbi, hpi, hai] using via
        let wi : (M.toyFreePiece A).LineTraversal ei ai ti := .step hserial hvia tail
        refine ⟨ti, wi, ?_, ?_, ht, ?_⟩
        · simpa only [wi, LineTraversal.edges, List.map_cons, hei] using he.cons_cons incoming
        · simpa only [wi, LineTraversal.atoms, List.map_cons, hai] using ha.cons_cons child
        · intro e
          simp only [wi, LineTraversal.edges, List.mem_cons]
          rw [← hei, (M.toyFreeEdge_injective A).eq_iff, hcover]
      · let wi : (M.toyFreePiece A).LineTraversal ei ai bi := .finish hserial
        have hbondNotIntact : ¬ M.SegmentIntact A bond := by
          intro hi
          obtain ⟨q, hqp, _, hqe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp via.2.1
          exact hpA (hqp ▸ (M.toy_segmentIntact_iff_ports hC A _).mp hi q hqe)
        have hform : (M.toyFreePiece A).edgeForm bi = .nonemptyEnd .free := by
          rw [M.toyFreePiece_edgeForm, hbi, ite_eq_right hbondNotIntact]
        refine ⟨bi, wi, ?_, ?_, ?_, ?_⟩
        · simp only [wi, LineTraversal.edges, List.map_cons, List.map_nil, hei, hbi]
          exact (List.singleton_sublist.mpr rest.incoming_mem_edges).cons_cons incoming
        · simp only [wi, LineTraversal.atoms, List.map_cons, List.map_nil, hai]
          exact List.singleton_sublist.mpr (by simp)
        · exact M.toyFreePiece_end_of_incidence A bi ai .top hserial.2.1
            (by rw [hform]; exact EdgeForm.noConfusion)
        · intro e
          simp only [wi, LineTraversal.edges, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (he | he)
            · exact Or.inl (M.toyFreeEdge_injective A (he.trans hei.symm))
            · by_cases heb : (M.toyFreeEdgeEquiv A e).1 = bond
              · exact Or.inr (M.toyFreeEdge_injective A (heb.trans hbi.symm))
              · obtain ⟨q, hqA, hqe⟩ := (M.mem_toyFreePieceEdges A _).mp
                  (M.toyFreeEdgeEquiv A e).2
                have hqmem := rest.portAtom_mem_atoms hpath htopcard q
                  (by simpa only [hqe] using he) (Or.inr (by simpa only [hqe] using heb))
                exact False.elim (hpA (rest.toy_mem_start_of_mem_lowerClosed hclosed hqmem hqA))
          · rintro (rfl | rfl)
            · exact Or.inl hei
            · exact Or.inr (by simpa only [hbi] using rest.incoming_mem_edges)

end Boltzmann.Molecule.RawIncidence
