module

public import Boltzmann.Molecule.Cutting.Section15NativeProvenance
public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakGoodNative
public import Boltzmann.Molecule.Cutting.Section15StrongDegeneracy

/-!
# Definition 9.4 on actual C-only native components

Source: Definitions 8.16 and 9.4 and Remark 9.5, printed pages 74 and
83--84. This is the all-C specialization, not the arbitrary-O definition.
Every complete output retains its original common-source reader and exact
initial-link endpoint provenance. The caller's list is the final-component
cut order; using an executor list requires its separate order certificate.
All six good cases are retained, including every C-applicable alternative
of (9.46) and (9.50). Good and bad are INDEPENDENT: good four-atoms and
linked empty ends remain bad. Normal three/33A excludes the full good
predicate, not merely its weak sufficient subcriterion.

Native classification requires one actual molecule component and the
original NoTwo property; coarse two-atom bond existence alone is not
promoted to the source seven-edge shape. No algorithm or count is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

/-- An actual complete output and its original endpoint/atom provenance. -/
abbrev Section15NativeOutput (source : MoleculeData) (d : ℕ) :=
  Σ output : ToyCutReadOutput source.incidence d, Section15NativeReadOrigin source d output

/-- Native component qualification, retaining NoTwo for two-atom shapes.
In particular one atom shape with extra isolated empty ends does not pass. -/
def Section15NativeCComponent (data : MoleculeData) : Prop :=
  data.WellFormed ∧ data.IsCMolecule ∧ data.incidence.NoTwoOvSegments ∧
    Nat.card data.incidence.MoleculeComponent = 1

/-- One literal empty edge, rather than merely an atom-free atom set. -/
def Section15NativeEmptyEnd (data : MoleculeData) : Prop :=
  ∃ edge : data.incidence.Edge,
    (Finset.univ : Finset data.incidence.Edge) = {edge} ∧
      data.incidence.edgeForm edge = .emptyEnd

namespace Section15NativeOutput
variable {source : MoleculeData} {d : ℕ}

/-- A port on a genuine nonempty end. -/
def IsEnd (output : Section15NativeOutput source d) (port : output.1.1.incidence.Port) : Prop :=
  ∃ status, output.1.1.incidence.edgeForm (output.1.1.incidence.portEdge port) = .nonemptyEnd status

/-- A port whose phase is already available on an earlier cut component. -/
def IsFreeOrBond (output : Section15NativeOutput source d)
    (port : output.1.1.incidence.Port) : Prop :=
  output.1.1.incidence.edgeForm (output.1.1.incidence.portEdge port) = .nonemptyEnd .free ∨
    output.1.1.incidence.edgeForm (output.1.1.incidence.portEdge port) = .bond

/-- The five non-time alternatives shared by (9.46) and (9.50).
Existential endpoint witnesses and the chosen alternative precede the
support-wide quantifier. Cross-output tests use the SAME original point. -/
def NearEndCondition (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (prior : List (Section15NativeOutput source d))
    (output : Section15NativeOutput source d) (a : output.1.1.incidence.Atom) : Prop :=
  (∃ p q : output.1.1.incidence.Port,
    output.1.1.incidence.portAtom p = a ∧ output.1.1.incidence.portAtom q = a ∧
    output.1.1.incidence.portEdge p ≠ output.1.1.incidence.portEdge q ∧
    output.IsEnd p ∧ output.IsEnd q ∧
    ∀ z ∈ support, dist ((output.1.2 z).1 (output.1.1.incidence.portEdge p)).2
      ((output.1.2 z).1 (output.1.1.incidence.portEdge q)).2 ≤ initialLinkFarFactor d epsilon) ∨
  (∃ earlier ∈ prior, ∃ p : output.1.1.incidence.Port, ∃ q : earlier.1.1.incidence.Port,
    output.1.1.incidence.portAtom p = a ∧
    output.1.1.incidence.edgeForm (output.1.1.incidence.portEdge p) = .nonemptyEnd .free ∧
    earlier.IsFreeOrBond q ∧
    ∀ z ∈ support, dist ((output.1.2 z).1 (output.1.1.incidence.portEdge p)).1
      ((earlier.1.2 z).1 (earlier.1.1.incidence.portEdge q)).1 ≤
        Real.rpow epsilon (1 - initialLinkUpsilon d)) ∨
  (∃ p q : output.1.1.incidence.Port,
    output.1.1.incidence.portAtom p = a ∧ output.1.1.incidence.portAtom q = a ∧
    output.1.1.incidence.portEdge p ≠ output.1.1.incidence.portEdge q ∧
    output.IsEnd p ∧ output.IsEnd q ∧
    ∀ z ∈ support, dist ((output.1.2 z).1 (output.1.1.incidence.portEdge p)).1
      ((output.1.2 z).1 (output.1.1.incidence.portEdge q)).1 ≤
        Real.rpow epsilon (1 - initialLinkUpsilon d)) ∨
  (∃ p q : output.1.1.incidence.Port,
    output.1.1.incidence.portAtom p = a ∧ output.1.1.incidence.portAtom q = a ∧
    output.1.1.incidence.portEdge p ≠ output.1.1.incidence.portEdge q ∧
    output.IsEnd p ∧ output.IsEnd q ∧
    output.2.Linked output.2 (output.1.1.incidence.portEdge p) (output.1.1.incidence.portEdge q)) ∨
  (∃ earlier ∈ prior, ∃ p : output.1.1.incidence.Port, ∃ q : earlier.1.1.incidence.Port,
    output.1.1.incidence.portAtom p = a ∧
    output.1.1.incidence.edgeForm (output.1.1.incidence.portEdge p) = .nonemptyEnd .free ∧
    earlier.IsFreeOrBond q ∧
    output.2.Linked earlier.2 (output.1.1.incidence.portEdge p) (earlier.1.1.incidence.portEdge q))

/-- The remaining time alternative of (9.46), with the actual earlier
atom and its free-end-or-bond witness. -/
def NearPriorTime (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (prior : List (Section15NativeOutput source d))
    (output : Section15NativeOutput source d) (a : output.1.1.incidence.Atom) : Prop :=
  ∃ earlier ∈ prior, ∃ b : earlier.1.1.incidence.Atom, ∃ p : earlier.1.1.incidence.Port,
    earlier.1.1.incidence.portAtom p = b ∧ earlier.IsFreeOrBond p ∧
    ∀ z ∈ support, |(output.1.2 z).2 a - (earlier.1.2 z).2 b| ≤ initialLinkFarFactor d epsilon

/-- Complete C-atom specialization of Definition 9.4(3a), before the
separate native-component qualification. -/
def GoodThree (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (prior : List (Section15NativeOutput source d))
    (output : Section15NativeOutput source d) : Prop :=
  output.1.1.incidence.PieceIsThree Finset.univ Finset.univ ∧
    ∃ a : output.1.1.incidence.Atom, (Finset.univ : Finset output.1.1.incidence.Atom) = {a} ∧
      (∃ p : output.1.1.incidence.Port, output.1.1.incidence.portAtom p = a ∧
        output.1.1.incidence.edgeForm (output.1.1.incidence.portEdge p) = .nonemptyEnd .fixed) ∧
      (NearPriorTime epsilon support prior output a ∨ NearEndCondition epsilon support prior output a)

/-- Complete C-atom specialization of Definition 9.4(3e). -/
def GoodFour (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (prior : List (Section15NativeOutput source d))
    (output : Section15NativeOutput source d) : Prop :=
  output.1.1.incidence.PieceIsFour Finset.univ Finset.univ ∧
    ∃ a : output.1.1.incidence.Atom, (Finset.univ : Finset output.1.1.incidence.Atom) = {a} ∧
      NearEndCondition epsilon support prior output a

/-- Goodness of a literal empty-end component keeps its ORIGINAL initial
link even if its partner belongs to another final component. -/
def GoodEmpty (output : Section15NativeOutput source d) : Prop :=
  ∃ edge : output.1.1.incidence.Edge,
    (Finset.univ : Finset output.1.1.incidence.Edge) = {edge} ∧
    output.1.1.incidence.edgeForm edge = .emptyEnd ∧ output.2.InInitialLink edge

/-- Definition 9.4 good cases on one genuine C-only native component. -/
def Good (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (prior : List (Section15NativeOutput source d)) (output : Section15NativeOutput source d) : Prop :=
  Section15NativeCComponent output.1.1 ∧
    (GoodThree epsilon support prior output ∨
      output.1.1.incidence.ToyGoodThirtyThreeA output.1.1.layers d epsilon
        (output.1.2 '' support) Finset.univ Finset.univ ∨
      output.1.1.incidence.ToyGoodThirtyThreeB d epsilon
        (output.1.2 '' support) Finset.univ Finset.univ ∨
      output.1.1.incidence.Section15GoodFortyFour d epsilon (output.1.2 '' support) ∨
      GoodFour epsilon support prior output ∨ GoodEmpty output)

/-- Normal excludes the COMPLETE relevant good predicate. -/
def Normal (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (prior : List (Section15NativeOutput source d)) (output : Section15NativeOutput source d) : Prop :=
  Section15NativeCComponent output.1.1 ∧
    (output.1.1.incidence.PieceIsTwo Finset.univ Finset.univ ∨
      (output.1.1.incidence.PieceIsThree Finset.univ Finset.univ ∧
        ¬ GoodThree epsilon support prior output) ∨
      (output.1.1.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ∧
        ¬ output.1.1.incidence.ToyGoodThirtyThreeA output.1.1.layers d epsilon
          (output.1.2 '' support) Finset.univ Finset.univ))

/-- Bad is independent of Good, exactly as in Remark 9.5(1). -/
def Bad (output : Section15NativeOutput source d) : Prop :=
  Section15NativeCComponent output.1.1 ∧
    (output.1.1.incidence.PieceIsFour Finset.univ Finset.univ ∨ Section15NativeEmptyEnd output.1.1)

/-- The frozen weak criterion is sufficient for, and is not renamed as,
the complete C-specialized GoodThree predicate. -/
theorem goodThree_of_weak (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (prior : List (Section15NativeOutput source d)) (output : Section15NativeOutput source d)
    (weak : source.incidence.Section15NativeWeakGoodThree d epsilon support
      (prior.map Sigma.fst) output.1) : GoodThree epsilon support prior output := by
  obtain ⟨shape, a, carrier, _, fixed, velocity | time⟩ := weak
  · exact ⟨shape, a, carrier, fixed, Or.inr (Or.inl velocity)⟩
  · obtain ⟨earlier, member, b, p, atAtom, form, close⟩ := time
    obtain ⟨previous, previousMember, rfl⟩ := List.mem_map.mp member
    exact ⟨shape, a, carrier, fixed, Or.inl ⟨previous, previousMember, b, p, atAtom, form, close⟩⟩

/-- A proved native component and the weak tests give actual native Good. -/
theorem good_of_weak (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (prior : List (Section15NativeOutput source d)) (output : Section15NativeOutput source d)
    (native : Section15NativeCComponent output.1.1)
    (weak : source.incidence.Section15NativeWeakGoodThree d epsilon support
      (prior.map Sigma.fst) output.1) : Good epsilon support prior output :=
  ⟨native, Or.inl (goodThree_of_weak epsilon support prior output weak)⟩

/-- Four-good does not remove the source bad classification. -/
theorem goodFour_bad {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
    {prior : List (Section15NativeOutput source d)} {output : Section15NativeOutput source d}
    (native : Section15NativeCComponent output.1.1)
    (good : GoodFour epsilon support prior output) : Bad output := ⟨native, Or.inl good.1⟩

/-- Linked empty-good likewise remains bad. -/
theorem goodEmpty_bad {output : Section15NativeOutput source d}
    (native : Section15NativeCComponent output.1.1) (good : GoodEmpty output) : Bad output := by
  obtain ⟨edge, carrier, empty, _⟩ := good
  exact ⟨native, Or.inr ⟨edge, carrier, empty⟩⟩

/-- This is the structural good-or-normal partition needed after the
primitive branch. It uses no supplied goodness hypothesis for later pieces. -/
theorem good_or_normal_of_elementary_without_exceptional
    (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (prior : List (Section15NativeOutput source d)) (output : Section15NativeOutput source d)
    (native : Section15NativeCComponent output.1.1)
    (elementary : output.1.1.incidence.PieceIsElementary Finset.univ Finset.univ)
    (noFour : ¬ output.1.1.incidence.PieceIsFour Finset.univ Finset.univ)
    (noB : ¬ output.1.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
    (noFortyFour : ¬ output.1.1.incidence.PieceIsFortyFour Finset.univ Finset.univ) :
    Good epsilon support prior output ∨ Normal epsilon support prior output := by
  rcases elementary with two | three | four | pair | fortyFour
  · exact Or.inr ⟨native, Or.inl two⟩
  · by_cases good : GoodThree epsilon support prior output
    · exact Or.inl ⟨native, Or.inl good⟩
    · exact Or.inr ⟨native, Or.inr (Or.inl ⟨three, good⟩)⟩
  · exact (noFour four).elim
  · have aShape : output.1.1.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ := by
      by_contra absent
      exact noB ⟨pair, absent⟩
    by_cases good : output.1.1.incidence.ToyGoodThirtyThreeA output.1.1.layers d epsilon
        (output.1.2 '' support) Finset.univ Finset.univ
    · exact Or.inl ⟨native, Or.inr (Or.inl good)⟩
    · exact Or.inr ⟨native, Or.inr (Or.inr ⟨aShape, good⟩)⟩
  · exact (noFortyFour fortyFour).elim

end Section15NativeOutput
end
end Boltzmann.Molecule
