module

public import Boltzmann.HardSphere.Definition514CoveredMarkedReassembly
public import Boltzmann.HardSphere.Definition514MarkedInitialLinkCoverageInvariance

/-!
# The equation-(5.61) outer correspondence on link-covered classes

Locked source: the component correspondence preceding equation (5.58) and
the class sum (5.61), printed pages 52-53; Definition 3.1(3), printed page
26; Proposition 5.18 and equations (5.70)-(5.72), printed page 54.

The outer decoder of (5.61) sends a marked exact-`F` class to its retained
root subset, its retained class and one normalized single-root class per
discarded root.  It is surjective at every layer, with the finite-assembly
section as an explicit right inverse, and injective for `ell` other than one.
At layer one it is genuinely not injective on the full carrier:
`definition514Equation561MarkedClassChoiceDecoder_not_injective_firstLayer`
refutes injectivity there with an explicit cross-slot initial-link witness.

The existing obstruction is a link crossing distinct canonical slots.
The retained slot may contain several connected components. Proposition 5.18
bounds the initial cumulant using pair collections with endpoints in `H_0`;
this motivates a retained-slot coverage bridge, but does not itself prove
that every original link of the present Lean carrier has that property.
That physical-source-to-covered-carrier bridge remains separate.

This file restricts the source to that condition; the target stays unchanged.
`Definition514MarkedInitialLinksCovered` is the coverage predicate, it
descends to the quotient because it is invariant under marked isomorphism,
and the decoder becomes a genuine bijection from the covered classes onto the
whole independent class-choice carrier, at every layer including layer one.
Surjectivity is unchanged, because the finite-assembly section always lands
in the covered subtype; injectivity comes from the already proved left
inverse, applied to the coverage certificate the subtype carries.

This is the unweighted carrier correspondence only.  No summation identity,
class weight, orbit average, integrability or Penrose compatibility is
asserted, and the layer-one coverage condition is not derived from
Proposition 5.18 here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- **Canonical-slot initial-link coverage.**  Every original initial link
of the marked representative is internal to one canonical component slot. -/
def Definition514MarkedInitialLinksCovered
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) : Prop :=
  ∀ link : marked.molecule.1.data.incidence.Link,
    ∃ part : Option (Definition514SingleRoot marked.molecule marked.previousLabels),
      marked.molecule.1.data.InitialLinkInternalToMoleculeComponents
        (definition514ActualComponentSet marked.molecule marked.previousLabels part)
        link

/-- Coverage is invariant under the marked isomorphisms generating the
quotient, so it is a property of the class. -/
theorem definition514MarkedInitialLinksCovered_congr
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (equivalent : Definition514MarkedExactFAtRootEquivalent source target) :
    Definition514MarkedInitialLinksCovered source =
      Definition514MarkedInitialLinksCovered target := by
  obtain ⟨iso⟩ := equivalent
  exact propext
    (Definition514MarkedExactFAtRootIso.linksInternal_canonicalParts_iff iso).symm

/-- The coverage predicate on marked exact-`F` classes. -/
def Definition514MarkedInitialLinksCoveredClass
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :
    Definition514MarkedExactFAtRootClass parameters ell Q → Prop :=
  Quotient.lift Definition514MarkedInitialLinksCovered
    fun _ _ equivalent => definition514MarkedInitialLinksCovered_congr equivalent

@[simp]
theorem definition514MarkedInitialLinksCoveredClass_mk
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514MarkedInitialLinksCoveredClass parameters ell Q
        (definition514MarkedExactFAtRootClass parameters ell Q marked) ↔
      Definition514MarkedInitialLinksCovered marked := Iff.rfl

/-- Marked exact-`F` classes all of whose original initial links are covered
by a canonical component slot. -/
abbrev Definition514CoveredMarkedExactFAtRootClass
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :=
  {markedClass : Definition514MarkedExactFAtRootClass parameters ell Q //
    Definition514MarkedInitialLinksCoveredClass parameters ell Q markedClass}

/-- The finite-assembly section always produces a covered class: every
original link of the actual permutation-robust reconstruction is internal to
a canonical part. -/
theorem definition514Equation561MarkedClassChoiceSection_covered
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q) :
    Definition514MarkedInitialLinksCoveredClass parameters ell Q
      (definition514Equation561MarkedClassChoiceSection choice) :=
  definition514Equation561ActualPermutationRobustReconstruction_links_internal
    (definition514Equation561IndependentRHSRealizationOf
      (definition514Equation561IndependentRHSOfClassChoice choice))

/-- The section, valued in the covered classes. -/
def definition514Equation561CoveredMarkedClassChoiceSection
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q) :
    Definition514CoveredMarkedExactFAtRootClass parameters ell Q :=
  ⟨definition514Equation561MarkedClassChoiceSection choice,
    definition514Equation561MarkedClassChoiceSection_covered choice⟩

/-- The decoder restricted to covered classes. -/
def definition514Equation561CoveredMarkedClassChoiceDecoder
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ)
    (markedClass : Definition514CoveredMarkedExactFAtRootClass parameters ell Q) :
    Definition514Equation561IndependentClassChoice parameters ell Q :=
  definition514Equation561MarkedClassChoiceDecoder parameters ell Q markedClass.1

/-- On a covered class the section is a genuine left inverse of the decoder,
at every layer.  This is the already proved covered left inverse, with the
coverage certificate read off the subtype. -/
theorem definition514Equation561CoveredMarkedClassChoiceSection_leftInverse :
    Function.LeftInverse
      (definition514Equation561CoveredMarkedClassChoiceSection
        (parameters := parameters) (ell := ell) (Q := Q))
      (definition514Equation561CoveredMarkedClassChoiceDecoder parameters ell Q) := by
  rintro ⟨markedClass, covered⟩
  refine Subtype.ext ?_
  induction markedClass using Quotient.inductionOn with
  | h marked =>
      exact definition514Equation561MarkedClassChoiceSection_leftInverse_of_internalLinkCoverage
        marked covered

/-- Decoding a covered class and reassembling returns the same choice. -/
theorem definition514Equation561CoveredMarkedClassChoiceSection_rightInverse :
    Function.RightInverse
      (definition514Equation561CoveredMarkedClassChoiceSection
        (parameters := parameters) (ell := ell) (Q := Q))
      (definition514Equation561CoveredMarkedClassChoiceDecoder parameters ell Q) :=
  definition514Equation561MarkedClassChoiceSection_rightInverse

theorem definition514Equation561CoveredMarkedClassChoiceDecoder_injective :
    Function.Injective
      (definition514Equation561CoveredMarkedClassChoiceDecoder parameters ell Q) :=
  definition514Equation561CoveredMarkedClassChoiceSection_leftInverse.injective

theorem definition514Equation561CoveredMarkedClassChoiceDecoder_surjective :
    Function.Surjective
      (definition514Equation561CoveredMarkedClassChoiceDecoder parameters ell Q) :=
  definition514Equation561CoveredMarkedClassChoiceSection_rightInverse.surjective

/-- **The equation-(5.61) outer correspondence at every layer.**  Marked
exact-`F` classes whose original initial links are covered by canonical
component slots correspond bijectively to the independent retained/single
class choices.  The layer-one exclusion of
`definition514Equation561MarkedClassChoiceEquivOfLayerNeOne` disappears: the
only thing it excluded was a cross-slot initial link, which the covered
carrier forbids. -/
def definition514Equation561CoveredMarkedClassChoiceEquiv
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :
    Definition514CoveredMarkedExactFAtRootClass parameters ell Q ≃
      Definition514Equation561IndependentClassChoice parameters ell Q where
  toFun := definition514Equation561CoveredMarkedClassChoiceDecoder parameters ell Q
  invFun := definition514Equation561CoveredMarkedClassChoiceSection
  left_inv := definition514Equation561CoveredMarkedClassChoiceSection_leftInverse
  right_inv := definition514Equation561CoveredMarkedClassChoiceSection_rightInverse

@[simp]
theorem definition514Equation561CoveredMarkedClassChoiceEquiv_apply
    (markedClass : Definition514CoveredMarkedExactFAtRootClass parameters ell Q) :
    definition514Equation561CoveredMarkedClassChoiceEquiv parameters ell Q markedClass =
      definition514Equation561MarkedClassChoiceDecoder parameters ell Q
        markedClass.1 := rfl

@[simp]
theorem definition514Equation561CoveredMarkedClassChoiceEquiv_symm_apply
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q) :
    ((definition514Equation561CoveredMarkedClassChoiceEquiv parameters ell Q).symm
        choice).1 = definition514Equation561MarkedClassChoiceSection choice := rfl

/-- Away from layer one the coverage condition is automatic, so the covered
carrier is the whole class carrier there.  This records that the new
correspondence extends the existing one rather than replacing it. -/
theorem definition514MarkedInitialLinksCoveredClass_of_layer_ne_one
    (hell : ell ≠ 1)
    (markedClass : Definition514MarkedExactFAtRootClass parameters ell Q) :
    Definition514MarkedInitialLinksCoveredClass parameters ell Q markedClass := by
  induction markedClass using Quotient.inductionOn with
  | h marked =>
      exact definition514ComponentLinksInternal_of_layer_ne_one marked.molecule
        marked.previousLabels hell

end

end Boltzmann.HardSphere
