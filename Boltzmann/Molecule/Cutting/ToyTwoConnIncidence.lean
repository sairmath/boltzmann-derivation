module

public import Boltzmann.Molecule.Cutting.ToyTwoConnRun
public import Boltzmann.Molecule.Cutting.ToyGreedy

/-!
# Model III: exact local pair formation and two-parent incidence bound

Locked source: printed pp.119–120, Proposition 11.22. The pair test is read
from the actual `ToyTwoConnStep`; no output shape is assumed. Distinct lower
neighbors come from the two original cross-bond identities and the explicit
`NoTwoOvSegments` premise. The factor two comes from the actual top ports.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Any selected set of parents of one atom has size at most two. Different
parent identities use different actual top ports at the child. -/
theorem toy_parent_card_le_two (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (parents : Finset M.Atom) (child : M.Atom) :
    (parents.filter fun p => M.Parent p child).card ≤ 2 := by
  classical
  let domain := parents.filter fun p => M.Parent p child
  have hwitness (p : ↥domain) : ∃ port : M.Port,
      M.portAtom port = child ∧ M.portSide port = .top ∧
        M.EdgeAtAtomOnSide p.1 .bottom (M.portEdge port) := by
    obtain ⟨edge, _, hparent, hchild⟩ := (Finset.mem_filter.mp p.2).2
    obtain ⟨port, hpatom, hside, hedge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hchild
    exact ⟨port, hpatom, hside, hedge ▸ hparent⟩
  let f (p : ↥domain) : M.Port := Classical.choose (hwitness p)
  have hf (p : ↥domain) := Classical.choose_spec (hwitness p)
  have hinj : Function.Injective f := by
    intro p q heq
    apply Subtype.ext
    have hq : M.EdgeAtAtomOnSide q.1 .bottom (M.portEdge (f q)) := (hf q).2.2
    rw [← heq] at hq
    exact hpath.eq_atom_of_edgeAtAtomOnSide (hf p).2.2 hq
  have hmem (p : ↥domain) : f p ∈ M.topPortsAt child :=
    (M.mem_topPortsAt child _).mpr ⟨(hf p).1, (hf p).2.1⟩
  have hcard := Fintype.card_le_of_injective
    (fun p : ↥domain => (⟨f p, hmem p⟩ : ↥(M.topPortsAt child)))
    (fun _ _ h => hinj (congrArg Subtype.val h))
  simpa only [Fintype.card_coe, M.card_topPortsAt htop] using hcard

/-- A 2-connection has two different original cross bonds and two different
lower children. This uses the explicit upstream no-two-segments hypothesis;
it never discards parallel identities through the simple graph. -/
theorem toyTwoConnection_distinct_lower_children (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) {U D : Finset M.Atom}
    (hdisjoint : Disjoint U D) (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {n : M.Atom} (hn : n ∈ M.toyTwoConnections orientation U D) :
    ∃ e ∈ M.toyCrossAt orientation U D n,
      ∃ f ∈ M.toyCrossAt orientation U D n,
        e ≠ f ∧ orientation.childAtom e ≠ orientation.childAtom f := by
  classical
  have hn' := Finset.mem_filter.mp hn
  obtain ⟨e, f, hne, hpair⟩ := Finset.card_eq_two.mp hn'.2
  have he : e ∈ M.toyCrossAt orientation U D n := by rw [hpair]; simp
  have hf : f ∈ M.toyCrossAt orientation U D n := by rw [hpair]; simp
  have he' := (M.mem_toyCrossAt orientation U D n e).mp he
  have hf' := (M.mem_toyCrossAt orientation U D n f).mp hf
  refine ⟨e, he, f, hf, hne, ?_⟩
  intro hchild
  have hparent := he'.2.trans hf'.2.symm
  have hdistinct : orientation.parentAtom e ≠ orientation.childAtom e := by
    intro heq
    exact Finset.disjoint_left.mp hdisjoint
      ((M.mem_toyCrossBonds orientation U D e).mp he'.1).1
      (heq.symm ▸ ((M.mem_toyCrossBonds orientation U D e).mp he'.1).2)
  exact hne (M.toy_bond_eq_of_endpoints orientation hC h104 hdistinct hparent hchild)

/-- Every lower-phase cut with two atoms is an actual `{33}` piece. Its one
upper and one lower atom have degree three by the legal-step constructor. -/
theorem ToyTwoConnStep.lower_pair_isThirtyThree
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {U D : Finset M.Atom}
    (hdisjoint : Disjoint U D) {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st')
    (hinv : M.ToyTwoConnCarrierInvariant U D st)
    (hstage : st.stage = .lower) (hcard : A.card = 2) :
    M.PieceIsThirtyThree st.up.remaining A := by
  cases step with
  | lowerTwo => simp at hcard
  | lowerChooseThree => simp at hcard
  | lowerChooseAny => simp at hcard
  | lowerSingle => simp at hcard
  | @lowerPair m p hs hm hm3 hp hparent hp3 =>
      have hmS := hinv.focus hm.1
      have hpS := (Finset.mem_inter.mp hp).1
      have hne : m ≠ p := by
        intro heq
        exact Finset.disjoint_left.mp hdisjoint (Finset.mem_inter.mp hp).2
          (heq ▸ hinv.lowerFocus hs hm.1)
      exact M.toy_pieceIsThirtyThree_of_adjacent hpath hacyclic hC hmS hpS hne
        (Or.inr hparent) hm3 hp3
  | finishLower => simp at hcard
  | upper hs _ => rw [hstage] at hs; cases hs

/-- The priority test of Definition 11.21(3) forces a pair whenever a cut
lower atom and some surviving upper parent both have degree three. -/
theorem ToyTwoConnStep.lower_three_forces_pair
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {U D : Finset M.Atom}
    (hdisjoint : Disjoint U D) {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st')
    (hinv : M.ToyTwoConnCarrierInvariant U D st)
    (hstage : st.stage = .lower) {m : M.Atom} (hm : m ∈ A)
    (hm3 : M.degreeIn st.up.remaining m = 3)
    (hparent : M.ToyUpperThreeParent st.up.remaining U m) :
    M.PieceIsThirtyThree st.up.remaining A := by
  apply step.lower_pair_isThirtyThree hpath hacyclic hC hdisjoint hinv hstage
  cases step with
  | lowerTwo _ _ _ htwo =>
      have heq := Finset.mem_singleton.mp hm
      subst m
      omega
  | lowerChooseThree => exact False.elim (Finset.notMem_empty _ hm)
  | lowerChooseAny => exact False.elim (Finset.notMem_empty _ hm)
  | lowerSingle _ _ hnot =>
      have heq := Finset.mem_singleton.mp hm
      subst m
      exact False.elim (hnot ⟨hm3, hparent⟩)
  | @lowerPair n p hs hn _ hp _ _ =>
      have hne : n ≠ p := by
        intro heq
        exact Finset.disjoint_left.mp hdisjoint (Finset.mem_inter.mp hp).2
          (heq ▸ hinv.lowerFocus hs hn.1)
      exact Finset.card_pair hne
  | finishLower => exact False.elim (Finset.notMem_empty _ hm)
  | upper hs _ => rw [hstage] at hs; cases hs

end Boltzmann.Molecule.RawIncidence
