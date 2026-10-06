module

public import Boltzmann.Molecule.Cutting.ToyUp
public import Boltzmann.Molecule.Definition73AllEdgePhaseAttachment
public import Boltzmann.Molecule.InitialLinkFactor

/-!
# The uniform goodness assumption used by the toy algorithms

Section 11.1 assumes that every `{33}` output is good. This file spells out
that assumption using Definition 9.4(3b,c), printed page 83, on the original
edge and atom identities. The phase/time carrier is the existing all-edge
reader carrier; no assertion about integration of its coordinates is made.

The alternative in (9.47), and the two ends in (9.48), are chosen before
quantifying over the support restriction. Restricting the support preserves
goodness with the same witnesses. Counting good outputs below is justified
at each individual entry, before taking a list count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Definition 9.4(3b), with the fixed ends and the single support-wide
alternative of (9.47) retained. The fourth alternative is unequal layers. -/
def ToyGoodThirtyThreeA (M : RawIncidence) (layers : LayerData M)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (S A : Finset M.Atom) : Prop :=
  M.PieceIsThirtyThreeA S A ∧
    ∃ m n : M.Atom, m ≠ n ∧ A = {m, n} ∧
      ∃ p q : M.Port, p ∈ M.fixedPiecePortsAt S A m ∧
        q ∈ M.fixedPiecePortsAt S A n ∧
        ((∀ z ∈ support, Real.rpow epsilon (1 - initialLinkUpsilon d) ≤
            dist (z.1 (M.portEdge p)).1 (z.1 (M.portEdge q)).1) ∨
          (∀ z ∈ support, Real.rpow epsilon (1 - initialLinkUpsilon d) ≤
            dist (z.1 (M.portEdge p)).2 (z.1 (M.portEdge q)).2) ∨
          (∀ z ∈ support, initialLinkFarFactor d epsilon ≤ |z.2 m - z.2 n|) ∨
          layers.atomLayer m ≠ layers.atomLayer n)

/-- Definition 9.4(3c): two C-atoms, two distinct actual end edges at one
of those atoms, and both inequalities in (9.48) throughout the support. -/
def ToyGoodThirtyThreeB (M : RawIncidence) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (S A : Finset M.Atom) : Prop :=
  M.PieceIsThirtyThreeB S A ∧
    ∃ m n : M.Atom, m ≠ n ∧ A = {m, n} ∧
      M.atomKind m = .C ∧ M.atomKind n = .C ∧
      ∃ a ∈ A, ∃ p q : M.Port,
        M.portAtom p = a ∧ M.portAtom q = a ∧ M.portEdge p ≠ M.portEdge q ∧
        (∃ status, M.piecePortForm S A p = .nonemptyEnd status) ∧
        (∃ status, M.piecePortForm S A q = .nonemptyEnd status) ∧
        (∀ z ∈ support, initialLinkFarFactor d epsilon ≤
          dist (z.1 (M.portEdge p)).2 (z.1 (M.portEdge q)).2) ∧
        (∀ z ∈ support, initialLinkFarFactor d epsilon ≤ |z.2 m - z.2 n|)

/-- A good `{33}` in either of the two existing elementary subtypes. -/
def ToyGoodThirtyThree (M : RawIncidence) (layers : LayerData M)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (S A : Finset M.Atom) : Prop :=
  M.ToyGoodThirtyThreeA layers d epsilon support S A ∨
    M.ToyGoodThirtyThreeB d epsilon support S A

/-- A uniform support-level form of the `{33}` simplification in Section 11.1,
quantified over state-relative free pieces. `ToyGoodnessReachability` relates
it to the existing raw piece predicates along disjoint cut records; this
definition alone does not certify a complete labeled operation sequence or
equivalence with goodness for only one particular algorithm's outputs. -/
def ToyAllThirtyThreeGood (M : RawIncidence) (layers : LayerData M)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M)) : Prop :=
  ∀ S A : Finset M.Atom, A ⊆ S → M.PieceIsThirtyThree S A →
    M.ToyGoodThirtyThree layers d epsilon support S A

theorem ToyGoodThirtyThree.pieceIsThirtyThree
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {S A : Finset M.Atom}
    (h : M.ToyGoodThirtyThree layers d epsilon support S A) :
    M.PieceIsThirtyThree S A := by
  rcases h with h | h
  · exact h.1.1
  · exact h.1.1

/-- Tightening a selected splitting subcase keeps the very same (9.47)
alternative and fixed-end witnesses. -/
theorem ToyGoodThirtyThreeA.restrict
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support smaller : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {S A : Finset M.Atom}
    (h : M.ToyGoodThirtyThreeA layers d epsilon support S A)
    (hsub : smaller ⊆ support) :
    M.ToyGoodThirtyThreeA layers d epsilon smaller S A := by
  obtain ⟨hshape, m, n, hmn, hA, p, q, hp, hq, hgood⟩ := h
  refine ⟨hshape, m, n, hmn, hA, p, q, hp, hq, ?_⟩
  rcases hgood with hx | hv | ht | hl
  · exact Or.inl fun z hz => hx z (hsub hz)
  · exact Or.inr (Or.inl fun z hz => hv z (hsub hz))
  · exact Or.inr (Or.inr (Or.inl fun z hz => ht z (hsub hz)))
  · exact Or.inr (Or.inr (Or.inr hl))

/-- Tightening support preserves the fixed pair of distinct end edges in
(9.48), as well as both inequalities. -/
theorem ToyGoodThirtyThreeB.restrict
    {d : ℕ} {epsilon : ℝ}
    {support smaller : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {S A : Finset M.Atom}
    (h : M.ToyGoodThirtyThreeB d epsilon support S A)
    (hsub : smaller ⊆ support) :
    M.ToyGoodThirtyThreeB d epsilon smaller S A := by
  obtain ⟨hshape, m, n, hmn, hA, hm, hn, a, ha, p, q,
    hp, hq, hpq, hpe, hqe, hv, ht⟩ := h
  exact ⟨hshape, m, n, hmn, hA, hm, hn, a, ha, p, q, hp, hq, hpq, hpe, hqe,
    fun z hz => hv z (hsub hz), fun z hz => ht z (hsub hz)⟩

theorem ToyGoodThirtyThree.restrict
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support smaller : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {S A : Finset M.Atom}
    (h : M.ToyGoodThirtyThree layers d epsilon support S A)
    (hsub : smaller ⊆ support) :
    M.ToyGoodThirtyThree layers d epsilon smaller S A := by
  rcases h with h | h
  · exact Or.inl (h.restrict hsub)
  · exact Or.inr (h.restrict hsub)

theorem ToyAllThirtyThreeGood.restrict
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support smaller : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (h : M.ToyAllThirtyThreeGood layers d epsilon support)
    (hsub : smaller ⊆ support) :
    M.ToyAllThirtyThreeGood layers d epsilon smaller := by
  intro S A hAS hshape
  exact (h S A hAS hshape).restrict hsub

/-- Each individual actual output is good exactly when it has the existing
`{33}` shape, under the displayed Section 11 simplifying assumption. -/
theorem ToyAllThirtyThreeGood.good_iff
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (h : M.ToyAllThirtyThreeGood layers d epsilon support)
    {S A : Finset M.Atom} (hAS : A ⊆ S) :
    M.ToyGoodThirtyThree layers d epsilon support S A ↔
      M.PieceIsThirtyThree S A :=
  ⟨fun hg => hg.pieceIsThirtyThree, h S A hAS⟩

/-- The actual goodness count agrees with the proved shape counter, by the
preceding pointwise equivalence on each legal record. -/
theorem ToyAllThirtyThreeGood.count_eq
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (h : M.ToyAllThirtyThreeGood layers d epsilon support)
    (steps : List (UpState M × Finset M.Atom))
    (hsub : ∀ entry ∈ steps, entry.2 ⊆ entry.1.remaining) :
    M.toyUpCount (M.ToyGoodThirtyThree layers d epsilon support) steps =
      M.toyUpCount M.PieceIsThirtyThree steps := by
  classical
  unfold toyUpCount
  apply congrArg List.length
  apply List.filter_congr
  intro entry he
  exact decide_eq_decide.mpr (h.good_iff (hsub entry he))

end Boltzmann.Molecule.RawIncidence
