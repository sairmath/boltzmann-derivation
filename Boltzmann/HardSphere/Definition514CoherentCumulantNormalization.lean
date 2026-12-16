module

public import Boltzmann.HardSphere.Definition514MarkedNormalizedOrbitAverage

/-!
# The Proposition-5.16 cumulant convention and its coherent refinement

Proposition 5.16 on printed page 49 assumes that the cumulant attached to
each literal finite carrier is symmetric in its variables and adopts the
convention `E_empty = 1`.  Remark 5.17 on printed page 53 additionally says
that the cumulant depends only on the cardinality of its carrier.

`Definition514RelabelingCoherentCumulant` is the stronger input already used
by the marked orbit construction: it asks for naturality under equivalences
between two possibly different finite carriers.  This file separates the
paper premise from that implementation refinement.  It defines the exact
carrierwise symmetry-and-normalization package, records cross-carrier
naturality as a visibly separate predicate, and proves the explicit bridges
to and from a normalized coherent family.

No theorem derives cross-carrier naturality from carrierwise symmetry.  In
particular, the bridge into the marked orbit interface requires the separate
cross-carrier premise.  No cumulant expansion, equation (5.40), recurrence,
integrability statement, estimate, Proposition 5.16, or Proposition 3.25 is
proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The exact structural convention on the input cumulants in Proposition
5.16: a value on every literal finite label carrier, symmetry on each fixed
carrier, and the empty-carrier value one. -/
structure Definition514Proposition516CumulantConvention (d : ℕ) where
  value : ∀ H : Finset ℕ, ({label : ℕ // label ∈ H} →
    Boltzmann.PhasePoint d) → ℝ
  symmetric : ∀ (H : Finset ℕ)
      (equiv : {label : ℕ // label ∈ H} ≃
        {label : ℕ // label ∈ H})
      (z : {label : ℕ // label ∈ H} → Boltzmann.PhasePoint d),
    value H z = value H (fun label ↦ z (equiv label))
  empty_eq_one : ∀ z : {label : ℕ // label ∈ (∅ : Finset ℕ)} →
      Boltzmann.PhasePoint d,
    value ∅ z = 1

/-- The additional cross-carrier content used by the marked orbit
implementation.  It is deliberately not a field of the exact Proposition
5.16 convention. -/
def Definition514Proposition516CumulantConvention.CrossCarrierNatural
    {d : ℕ} (cumulant : Definition514Proposition516CumulantConvention d) :
    Prop :=
  ∀ {source target : Finset ℕ}
      (equiv : {label : ℕ // label ∈ source} ≃
        {label : ℕ // label ∈ target})
      (z : {label : ℕ // label ∈ target} → Boltzmann.PhasePoint d),
    cumulant.value target z =
      cumulant.value source (fun label ↦ z (equiv label))

/-- The coherent marked-orbit input together with the separate empty-carrier
normalization from Proposition 5.16. -/
structure Definition514NormalizedRelabelingCoherentCumulant (d : ℕ) where
  coherent : Definition514RelabelingCoherentCumulant d
  empty_eq_one : ∀ z : {label : ℕ // label ∈ (∅ : Finset ℕ)} →
      Boltzmann.PhasePoint d,
    coherent.value ∅ z = 1

/-- Forget only the empty-carrier normalization. -/
def Definition514NormalizedRelabelingCoherentCumulant.toCoherent
    {d : ℕ} (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    Definition514RelabelingCoherentCumulant d :=
  cumulant.coherent

/-- A normalized coherent family has the exact carrierwise symmetry and
empty normalization required in Proposition 5.16. -/
def Definition514NormalizedRelabelingCoherentCumulant.toProposition516Convention
    {d : ℕ} (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    Definition514Proposition516CumulantConvention d where
  value := cumulant.coherent.value
  symmetric _ equiv z := cumulant.coherent.natural equiv z
  empty_eq_one := cumulant.empty_eq_one

/-- The Proposition-5.16 convention obtained from a normalized coherent
family retains the full cross-carrier naturality of the original family. -/
theorem
    Definition514NormalizedRelabelingCoherentCumulant.toProposition516Convention_crossCarrierNatural
    {d : ℕ} (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    cumulant.toProposition516Convention.CrossCarrierNatural := by
  intro source target equiv z
  exact cumulant.coherent.natural equiv z

/-- Carrierwise symmetry alone is enough to recover the coherent naturality
equation when source and target are literally the same carrier. -/
theorem Definition514Proposition516CumulantConvention.natural_sameCarrier
    {d : ℕ} (cumulant : Definition514Proposition516CumulantConvention d)
    (H : Finset ℕ)
    (equiv : {label : ℕ // label ∈ H} ≃ {label : ℕ // label ∈ H})
    (z : {label : ℕ // label ∈ H} → Boltzmann.PhasePoint d) :
    cumulant.value H z =
      cumulant.value H (fun label ↦ z (equiv label)) :=
  cumulant.symmetric H equiv z

/-- The explicit bridge from the paper convention into the stronger marked
orbit interface.  The cross-carrier premise is visible and is not inferred
from symmetry. -/
def Definition514Proposition516CumulantConvention.toNormalizedCoherent
    {d : ℕ} (cumulant : Definition514Proposition516CumulantConvention d)
    (crossCarrier : cumulant.CrossCarrierNatural) :
    Definition514NormalizedRelabelingCoherentCumulant d where
  coherent := {
    value := cumulant.value
    natural := crossCarrier }
  empty_eq_one := cumulant.empty_eq_one

/-- The explicit bridge preserves every value on every literal carrier. -/
@[simp] theorem
    Definition514Proposition516CumulantConvention.toNormalizedCoherent_value
    {d : ℕ} (cumulant : Definition514Proposition516CumulantConvention d)
    (crossCarrier : cumulant.CrossCarrierNatural)
    (H : Finset ℕ)
    (z : {label : ℕ // label ∈ H} → Boltzmann.PhasePoint d) :
    (cumulant.toNormalizedCoherent crossCarrier).coherent.value H z =
      cumulant.value H z :=
  rfl

/-- Forgetting a bridged family recovers the original Proposition-5.16
value, symmetry, and normalization package definitionally. -/
@[simp] theorem
    Definition514Proposition516CumulantConvention.toNormalizedCoherent_toConvention
    {d : ℕ} (cumulant : Definition514Proposition516CumulantConvention d)
    (crossCarrier : cumulant.CrossCarrierNatural) :
    (cumulant.toNormalizedCoherent crossCarrier).toProposition516Convention =
      cumulant := by
  cases cumulant
  rfl

/-- The normalized coherent family reconstructed from its exact paper
convention and retained cross-carrier law is the original family. -/
@[simp] theorem
    Definition514NormalizedRelabelingCoherentCumulant.toConvention_toNormalizedCoherent
    {d : ℕ} (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    cumulant.toProposition516Convention.toNormalizedCoherent
        cumulant.toProposition516Convention_crossCarrierNatural = cumulant := by
  cases cumulant
  rfl

/-- Exact representation bridge: a normalized coherent family is equivalent
to the literal Proposition-5.16 convention together with, rather than in
place of, the extra cross-carrier law required by the marked implementation. -/
def definition514NormalizedRelabelingCoherentCumulantEquivConventionWithCrossCarrier
    (d : ℕ) :
    Definition514NormalizedRelabelingCoherentCumulant d ≃
      {cumulant : Definition514Proposition516CumulantConvention d //
        cumulant.CrossCarrierNatural} where
  toFun cumulant :=
    ⟨cumulant.toProposition516Convention,
      cumulant.toProposition516Convention_crossCarrierNatural⟩
  invFun cumulant := cumulant.1.toNormalizedCoherent cumulant.2
  left_inv cumulant :=
    cumulant.toConvention_toNormalizedCoherent
  right_inv cumulant := by
    apply Subtype.ext
    exact cumulant.1.toNormalizedCoherent_toConvention cumulant.2

/-- A cardinality equality is realized by an explicit equivalence of the two
literal finite label carriers.  Downstream transport uses this map rather
than identifying either carrier with a bare natural number. -/
noncomputable def definition514LabelCarrierEquivOfCardEq
    {source target : Finset ℕ} (hcard : source.card = target.card) :
    {label : ℕ // label ∈ source} ≃ {label : ℕ // label ∈ target} :=
  Fintype.equivOfCardEq (by
    simpa only [Fintype.card_coe] using hcard)

/-- The cardinal-only wording in Remark 5.17 yields a transport statement
only after choosing the preceding explicit carrier equivalence. -/
theorem
    Definition514Proposition516CumulantConvention.value_eq_pullback_of_card_eq
    {d : ℕ} (cumulant : Definition514Proposition516CumulantConvention d)
    (crossCarrier : cumulant.CrossCarrierNatural)
    {source target : Finset ℕ} (hcard : source.card = target.card)
    (z : {label : ℕ // label ∈ target} → Boltzmann.PhasePoint d) :
    cumulant.value target z = cumulant.value source
      (fun label ↦ z (definition514LabelCarrierEquivOfCardEq hcard label)) :=
  crossCarrier (definition514LabelCarrierEquivOfCardEq hcard) z

/-- A concrete Proposition-5.16 convention whose values remember whether the
literal carrier contains paper label `1`.  It is symmetric and empty-normalized
because it ignores the configuration, but it is intentionally sensitive to
the chosen finite carrier. -/
noncomputable def definition514CarrierSensitiveProposition516CumulantConvention
    (d : ℕ) : Definition514Proposition516CumulantConvention d where
  value := fun H _ ↦ if 1 ∈ H then 2 else 1
  symmetric _ _ _ := rfl
  empty_eq_one := by
    intro z
    simp

/-- Carrierwise symmetry plus `E_empty = 1` does not imply the stronger
cross-carrier naturality used by the marked orbit implementation.  The two
positive singleton carriers `{1}` and `{2}` give an explicit counterexample. -/
theorem
    definition514CarrierSensitiveProposition516CumulantConvention_not_crossCarrierNatural
    (d : ℕ) :
    ¬ (definition514CarrierSensitiveProposition516CumulantConvention d
      ).CrossCarrierNatural := by
  intro crossCarrier
  have hcard : ({1} : Finset ℕ).card = ({2} : Finset ℕ).card := by
    simp
  let equiv : {label : ℕ // label ∈ ({1} : Finset ℕ)} ≃
      {label : ℕ // label ∈ ({2} : Finset ℕ)} :=
    definition514LabelCarrierEquivOfCardEq hcard
  let z : {label : ℕ // label ∈ ({2} : Finset ℕ)} →
      Boltzmann.PhasePoint d := fun _ ↦ 0
  have h := crossCarrier equiv z
  norm_num [definition514CarrierSensitiveProposition516CumulantConvention]
    at h

/-- A normalized coherent cumulant satisfies the exact marked pullback law
used for every order-preserving representative isomorphism. -/
theorem Definition514NormalizedRelabelingCoherentCumulant.value_eq_pullback
    {d : ℕ} (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target) :
    cumulant.coherent.value target.previousLabels =
      iso.pullbackCumulant d
        (cumulant.coherent.value source.previousLabels) :=
  cumulant.coherent.value_eq_pullback iso

/-- Every empty-carrier configuration gives the convention value one. -/
@[simp] theorem Definition514NormalizedRelabelingCoherentCumulant.value_empty
    {d : ℕ} (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (z : {label : ℕ // label ∈ (∅ : Finset ℕ)} →
      Boltzmann.PhasePoint d) :
    cumulant.coherent.value ∅ z = 1 :=
  cumulant.empty_eq_one z

/-- Empty normalization can equivalently be recorded as equality of the
whole empty-carrier function with the constant-one function. -/
theorem Definition514NormalizedRelabelingCoherentCumulant.value_empty_function
    {d : ℕ} (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    cumulant.coherent.value ∅ = fun _ ↦ 1 := by
  funext z
  exact cumulant.empty_eq_one z

/-- Package an already coherent family once the separate empty convention is
supplied. -/
def Definition514RelabelingCoherentCumulant.withEmptyProof
    {d : ℕ} (cumulant : Definition514RelabelingCoherentCumulant d)
    (empty_eq_one : ∀ z : {label : ℕ // label ∈ (∅ : Finset ℕ)} →
      Boltzmann.PhasePoint d, cumulant.value ∅ z = 1) :
    Definition514NormalizedRelabelingCoherentCumulant d where
  coherent := cumulant
  empty_eq_one := empty_eq_one

/-- Adding an empty proof does not alter any cumulant value. -/
@[simp] theorem Definition514RelabelingCoherentCumulant.withEmptyProof_value
    {d : ℕ} (cumulant : Definition514RelabelingCoherentCumulant d)
    (empty_eq_one : ∀ z : {label : ℕ // label ∈ (∅ : Finset ℕ)} →
      Boltzmann.PhasePoint d, cumulant.value ∅ z = 1)
    (H : Finset ℕ)
    (z : {label : ℕ // label ∈ H} → Boltzmann.PhasePoint d) :
    (cumulant.withEmptyProof empty_eq_one).coherent.value H z =
      cumulant.value H z :=
  rfl

/-- An equivalence of literal finite label carriers transports emptiness in
both directions.  This is the small representation bridge needed to alter
only the zero-cardinality member of a coherent family. -/
theorem definition514LabelCarrierEquiv_source_empty_iff_target_empty
    {source target : Finset ℕ}
    (equiv : {label : ℕ // label ∈ source} ≃
      {label : ℕ // label ∈ target}) :
    source = ∅ ↔ target = ∅ := by
  have hcard : source.card = target.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr equiv
  constructor
  · intro hsource
    apply Finset.card_eq_zero.mp
    rw [← hcard, hsource]
    exact Finset.card_empty
  · intro htarget
    apply Finset.card_eq_zero.mp
    rw [hcard, htarget]
    exact Finset.card_empty

/-- Replace the empty-carrier member of a coherent family by the constant
one function.  Naturality is preserved because a finite-carrier equivalence
cannot relate an empty carrier to a nonempty carrier.

This is a constructor for a *new* family.  It does not prove that the input
family was empty-normalized, and it does not preserve a cumulant expansion
unless that expansion is separately re-established. -/
noncomputable def
    Definition514RelabelingCoherentCumulant.withEmptyNormalization
    {d : ℕ} (cumulant : Definition514RelabelingCoherentCumulant d) :
    Definition514NormalizedRelabelingCoherentCumulant d where
  coherent := {
    value := fun H z ↦ if H = ∅ then 1 else cumulant.value H z
    natural := by
      intro source target equiv z
      have hempty :=
        definition514LabelCarrierEquiv_source_empty_iff_target_empty equiv
      by_cases hsource : source = ∅
      · have htarget : target = ∅ := hempty.mp hsource
        simp only [hsource, htarget, ite_true]
      · have htarget : target ≠ ∅ := fun h ↦ hsource (hempty.mpr h)
        simp only [hsource, htarget, ite_false]
        exact cumulant.natural equiv z }
  empty_eq_one := by
    intro z
    simp

/-- The canonical empty-normalization constructor has value one on the
empty literal carrier. -/
@[simp] theorem
    Definition514RelabelingCoherentCumulant.withEmptyNormalization_value_empty
    {d : ℕ} (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : {label : ℕ // label ∈ (∅ : Finset ℕ)} →
      Boltzmann.PhasePoint d) :
    cumulant.withEmptyNormalization.coherent.value ∅ z = 1 := by
  simp [Definition514RelabelingCoherentCumulant.withEmptyNormalization]

/-- The canonical empty-normalization constructor leaves every nonempty
literal carrier unchanged. -/
@[simp] theorem
    Definition514RelabelingCoherentCumulant.withEmptyNormalization_value_of_nonempty
    {d : ℕ} (cumulant : Definition514RelabelingCoherentCumulant d)
    {H : Finset ℕ} (hH : H.Nonempty)
    (z : {label : ℕ // label ∈ H} → Boltzmann.PhasePoint d) :
    cumulant.withEmptyNormalization.coherent.value H z =
      cumulant.value H z := by
  simp [Definition514RelabelingCoherentCumulant.withEmptyNormalization,
    Finset.nonempty_iff_ne_empty.mp hH]

/-- On an already normalized coherent family, canonical empty normalization
does not change any value. -/
theorem
    Definition514NormalizedRelabelingCoherentCumulant.withEmptyNormalization_value
    {d : ℕ} (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (H : Finset ℕ)
    (z : {label : ℕ // label ∈ H} → Boltzmann.PhasePoint d) :
    cumulant.coherent.withEmptyNormalization.coherent.value H z =
      cumulant.coherent.value H z := by
  by_cases hH : H = ∅
  · subst H
    rw [cumulant.coherent.withEmptyNormalization_value_empty,
      cumulant.value_empty]
  · exact cumulant.coherent.withEmptyNormalization_value_of_nonempty
      (Finset.nonempty_iff_ne_empty.mpr hH) z

end

end Boltzmann.HardSphere
