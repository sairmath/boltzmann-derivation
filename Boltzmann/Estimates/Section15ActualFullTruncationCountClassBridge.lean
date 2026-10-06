module

public import Boltzmann.Estimates.Section6ActualFullTruncationClassReadback
public import Boltzmann.Estimates.Section15QuantitativeCountGrouping
public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalRepresentative

/-!
# Section 15: FRONT's full whole classes are counted truncation classes

Locked source: arXiv:2408.07818v3.

* Printed page 178, proof of Proposition 6.3 assuming Proposition 15.1:
  "Let `M ∈ F^{trc.err}_{Λ_ℓ}` and `r(M) = [s]` be fixed. ... Define `ρ` as in
  (7.1), but only summing `s_{ℓ'}` and `R_{ℓ'}` for `ℓ' ≤ ℓ − 1`. Define also
  `κ` to be the number of root particle lines that have an atom in `M_{ℓ'}`
  (the other root particle lines occur as empty ends in `M_ℓ`). ... the number
  of choices of `M_ℓ` is bounded by `C^{|M|} · |log ε|^{C*(1+κ)}`".
  cc's counted classes read this `ρ` as `truncationLowerRho` and `κ` as
  `truncationTopKappa` (root lines with an atom in the top layer `M_ℓ`), and
  are counted in the fibers of the profile `(|M|, ρ', κ)`.
* Printed page 65, Proposition 7.5, (7.7):
  `‖|IN_M|(z_H)‖_{L¹} = ε^{(d−1)|H|} · I_M(Q_M)`, the root scale of FRONT's
  layer mass.

## Published objects connected

* FRONT: `Section6ActualFullTruncationClassReadback.actualFullTruncationWholeClassPLUSLayerMass
  parameters hd two f0 finite s prior` is, by definition, the root scale
  `ε^{s(d−1)}` times the `tsum` of
  `Section6ActualPositiveLayerTruncationClassReadback.actualPositiveTruncationWholeClassPLUS`
  over FRONT's literal full class type
  `ActualPositiveTruncationWholeClass (parameters.fParameters ⟨prior + 1, _⟩) s`.
* cc: the counted classes `Section15QuantitativeCount.TruncationRootClass`,
  their page-178 profile `truncationProfile`, the clauses
  `TruncationCountClauses` and the fiber count `truncationKappa_counting`; the
  class sum `Section15QuantitativeClassSum.exists_pos_truncation_classSum_le`
  takes a finite index type, an injective class map into
  `TruncationRootClass predicate H` and per-class bounds at
  `truncationProfile (classOf target)`.

## What is proved

* The page-178 profile is a gain-preserving isomorphism invariant
  (`truncationLowerRho_iso`, `truncationTopKappa_iso`, `truncationTriple_iso`).
* `wholeClassMap` is `Quotient.map` of the identity on the decorated molecule
  from FRONT's `ActualPositiveTruncationWholeClass caps s` into
  `TruncationRootClass (wholePredicate caps) (Finset.Icc 1 s)`, where
  `wholePredicate` is FRONT's representative condition without its literal
  roots. It is injective (`wholeClassMap_injective`), the counted profile of
  the image is the profile read from FRONT's representative
  (`truncationProfile_wholeClassMap`), and every member of `wholePredicate`
  satisfies `TruncationCountClauses` (`wholePredicate_clauses`, through
  `exactIsFTruncationErrorRepresentative_iff`).
* Finiteness from `1 ≤ d` and `Γ + 2 ≤ |log ε|` alone, through cc's fiber count
  (`truncationRootClass_finite`, `wholeClass_finite`).
* FRONT's layer. `priorNextLayer parameters prior` is the layer
  `⟨prior + 1, _⟩`, definitionally FRONT's (private) `currentLayerIndex`;
  FRONT's layer mass unfolds by `rfl` to the `tsum` over the whole classes of
  that layer
  (`actualFullTruncationWholeClassPLUSLayerMass_eq_tsum`), and, with the
  `Fintype` from `wholeClass_finite`, it is the root scale times the finite sum
  over all of them (`actualFullTruncationWholeClassPLUSLayerMass_eq_sum`).
  At that layer the class map, its injectivity, the clauses and the profile
  are re-exported together (`priorNextLayer_wholeClassMap_counted`).

## Nonclaims

* No rate: no bound on any whole-class PLUS, root-scaled or not, is stated.
* No B2: HUB's per-class rate on these whole classes is neither stated nor
  used here.
* No class sum application: `exists_pos_truncation_classSum_le` is not
  applied; only its class-map, injectivity, clause and profile inputs are
  supplied.
* Not Proposition 6.3: FRONT's previous-residual mass, the factor two, the sum
  over the `L` prior sectors and `Err((ℓ−1)τ)` are not treated.
* FRONT's literal full class type is kept (it is not restricted to attained
  sources), and no finiteness, count, rate or estimate premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15ActualFullTruncationCountClassBridge

open Classical Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval
open Boltzmann.Estimates.Section6ActualPositiveLayerTruncationClassReadback
open Boltzmann.Estimates.Section6ActualFullTruncationClassReadback
  (actualFullTruncationWholeClassPLUSLayerMass)
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open scoped NNReal ENNReal BigOperators

noncomputable section

/-! ## Isomorphism invariance of the page-178 profile -/

section Invariance

private theorem atomLayer_cast_top {first second : LayerBounds} (h : first = second) :
    AtomLayer.cast h first.top = second.top := by
  subst h
  rfl

private theorem mem_atomsAt_top_iff {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (atom : source.incidence.Atom) :
    iso.incidenceIso.atomEquiv atom ∈ target.layers.atomsAt target.layers.bounds.top ↔
      atom ∈ source.layers.atomsAt source.layers.bounds.top := by
  rw [LayerData.mem_atomsAt, LayerData.mem_atomsAt, iso.atomLayer_exact,
    ← atomLayer_cast_top iso.bounds_eq]
  exact (AtomLayer.cast_injective iso.bounds_eq).eq_iff

private theorem lineIntersectsTop_iff {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (line : source.incidence.Line) :
    target.incidence.LineIntersectsAtomSet (target.layers.atomsAt target.layers.bounds.top)
        (iso.incidenceIso.lineEquiv line) ↔
      source.incidence.LineIntersectsAtomSet
        (source.layers.atomsAt source.layers.bounds.top) line := by
  constructor
  · rintro ⟨atom, member, onLine⟩
    obtain ⟨atom, rfl⟩ := iso.incidenceIso.atomEquiv.surjective atom
    exact ⟨atom, (mem_atomsAt_top_iff iso atom).mp member,
      (iso.incidenceIso.atomOnLine_iff atom line).mp onLine⟩
  · rintro ⟨atom, member, onLine⟩
    exact ⟨iso.incidenceIso.atomEquiv atom, (mem_atomsAt_top_iff iso atom).mpr member,
      (iso.incidenceIso.atomOnLine_iff atom line).mpr onLine⟩

variable {source target : InitialGainMolecule} (iso : InitialGainMoleculeIso source target)
include iso

private theorem layerCrossingNumber_top_iso :
    target.molecule.layerCrossingNumber target.molecule.data.layers.bounds.top =
      source.molecule.layerCrossingNumber source.molecule.data.layers.bounds.top := by
  have transported := iso.moleculeIso.dataIso.card_linesCrossingAt_map
    source.molecule.data.layers.bounds.top
  rw [atomLayer_cast_top] at transported
  exact transported

private theorem layerRecollisionNumber_top_iso :
    target.molecule.layerRecollisionNumber target.molecule.data.layers.bounds.top =
      source.molecule.layerRecollisionNumber source.molecule.data.layers.bounds.top := by
  have transported := iso.moleculeIso.dataIso.recollisionNumber_atomsAt_map
    source.molecule.wellFormed.bondOrientation source.molecule.data.layers.bounds.top
  rw [atomLayer_cast_top] at transported
  exact transported

/-- Page 178's `ρ'` is a gain-preserving isomorphism invariant. -/
theorem truncationLowerRho_iso : truncationLowerRho source = truncationLowerRho target := by
  have sourceSplit := definition71Rho_eq_truncationLowerRho source
  have targetSplit := definition71Rho_eq_truncationLowerRho target
  have same := InitialGainMolecule.definition71Rho_iso iso
  have crossing := layerCrossingNumber_top_iso iso
  have recollision := congrArg Int.toNat (layerRecollisionNumber_top_iso iso)
  omega

/-- Page 178's `κ` is a gain-preserving isomorphism invariant. -/
theorem truncationTopKappa_iso : truncationTopKappa source = truncationTopKappa target := by
  have data := iso.moleculeIso.dataIso
  unfold truncationTopKappa
  apply Finset.card_nbij' data.incidenceIso.lineEquiv data.incidenceIso.lineEquiv.symm
  · intro line member
    simp only [Finset.mem_coe, Finset.mem_filter, LayerData.mem_rootLines] at member ⊢
    exact ⟨(data.isRootLine_iff line).mpr member.1, (lineIntersectsTop_iff data line).mpr member.2⟩
  · intro line member
    simp only [Finset.mem_coe, Finset.mem_filter, LayerData.mem_rootLines] at member ⊢
    rw [← data.incidenceIso.lineEquiv.apply_symm_apply line] at member
    exact ⟨(data.isRootLine_iff _).mp member.1, (lineIntersectsTop_iff data _).mp member.2⟩
  · intro line _
    exact data.incidenceIso.lineEquiv.symm_apply_apply line
  · intro line _
    exact data.incidenceIso.lineEquiv.apply_symm_apply line

/-- The page-178 profile `(|M|, ρ', κ)` is a gain-preserving isomorphism invariant. -/
theorem truncationTriple_iso :
    (source.molecule.data.incidence.atomCount, truncationLowerRho source,
        truncationTopKappa source) =
      (target.molecule.data.incidence.atomCount, truncationLowerRho target,
        truncationTopKappa target) := by
  rw [iso.moleculeIso.atomCount_eq, truncationLowerRho_iso iso, truncationTopKappa_iso iso]

end Invariance

/-! ## FRONT's whole classes as counted classes -/

section ClassMap

/-- FRONT's whole-representative condition without its literal root labels:
the corrected truncation predicate and fullness. -/
def wholePredicate (caps : MoleculeData.Definition320Parameters)
    (M : InitialGainMolecule) : Prop :=
  M.ExactIsFTruncationErrorRepresentative caps ∧ M.molecule.data.IsFull

variable {caps : MoleculeData.Definition320Parameters} {s : ℕ}

/-- The identity on the decorated molecule, regrouping FRONT's conjuncts. -/
def wholeRepresentativeMap (M : ActualPositiveTruncationWholeRepresentative caps s) :
    TruncationRootRepresentative (wholePredicate caps) (Finset.Icc 1 s) :=
  ⟨M.1, ⟨M.2.1, M.2.2.1⟩, M.2.2.2⟩

/-- FRONT's whole class as a counted class with roots `[s]`: `Quotient.map` of
the identity on the underlying decorated molecule. -/
def wholeClassMap :
    ActualPositiveTruncationWholeClass caps s →
      TruncationRootClass (wholePredicate caps) (Finset.Icc 1 s) :=
  Quotient.map wholeRepresentativeMap (fun _ _ equivalent => equivalent)

theorem wholeClassMap_mk (M : ActualPositiveTruncationWholeRepresentative caps s) :
    wholeClassMap (Quotient.mk _ M) = Quotient.mk _ (wholeRepresentativeMap M) :=
  rfl

/-- Distinct whole classes are distinct counted classes. -/
theorem wholeClassMap_injective :
    Function.Injective (wholeClassMap (caps := caps) (s := s)) := by
  intro first second same
  induction first using Quotient.inductionOn with
  | h first =>
  induction second using Quotient.inductionOn with
  | h second =>
  have images : Quotient.mk _ (wholeRepresentativeMap first) =
      Quotient.mk _ (wholeRepresentativeMap second) := same
  have related : InitialGainMoleculeEquivalent first.1 second.1 := Quotient.exact images
  exact Quotient.sound related

/-- The page-178 profile `(|M|, ρ', κ)` of a whole class, read from FRONT's
representative. -/
def wholeClassProfile (target : ActualPositiveTruncationWholeClass caps s) : ℕ × ℕ × ℕ :=
  let M := (Quotient.out target).1
  (M.molecule.data.incidence.atomCount, truncationLowerRho M, truncationTopKappa M)

/-- The profile of a whole class is the profile of any of its representatives. -/
theorem wholeClassProfile_mk (M : ActualPositiveTruncationWholeRepresentative caps s) :
    wholeClassProfile (Quotient.mk _ M) =
      (M.1.molecule.data.incidence.atomCount, truncationLowerRho M.1, truncationTopKappa M.1) := by
  have related := Quotient.exact
    (Quotient.out_eq (Quotient.mk _ M : ActualPositiveTruncationWholeClass caps s))
  obtain ⟨iso⟩ : InitialGainMoleculeEquivalent
      (Quotient.out (Quotient.mk _ M : ActualPositiveTruncationWholeClass caps s)).1 M.1 :=
    related
  exact truncationTriple_iso iso

/-- **The counted profile is FRONT's profile.** -/
theorem truncationProfile_wholeClassMap (target : ActualPositiveTruncationWholeClass caps s) :
    truncationProfile (wholeClassMap target) = wholeClassProfile target := by
  have classes : (Quotient.mk _ (Quotient.out (wholeClassMap target)) :
      TruncationRootClass (wholePredicate caps) (Finset.Icc 1 s)) =
      Quotient.mk _ (wholeRepresentativeMap (Quotient.out target)) := by
    rw [Quotient.out_eq, ← wholeClassMap_mk, Quotient.out_eq]
  obtain ⟨iso⟩ : InitialGainMoleculeEquivalent (Quotient.out (wholeClassMap target)).1
      (Quotient.out target).1 := Quotient.exact classes
  exact truncationTriple_iso iso

/-- Every member of the predicate satisfies the eight count clauses. -/
theorem wholePredicate_clauses (M : InitialGainMolecule) (member : wholePredicate caps M) :
    TruncationCountClauses caps M :=
  ((exactIsFTruncationErrorRepresentative_iff caps M).mp member.1).1

end ClassMap

/-! ## Finiteness of the whole classes -/

section Finite

private theorem truncationTriple_le {caps : MoleculeData.Definition320Parameters}
    {M : InitialGainMolecule} (clauses : TruncationCountClauses caps M) :
    M.molecule.data.incidence.atomCount ≤ caps.section15TruncationAtomBound ∧
      truncationLowerRho M ≤ caps.section15TruncationLineBound +
        caps.ell * (4 * caps.section15TruncationAtomBound +
          2 * caps.section15TruncationLineBound) ∧
      truncationTopKappa M ≤ caps.section15TruncationLineBound := by
  have atoms := clauses.atomCount_le
  have lines := clauses.lineCount_le
  have layers : Fintype.card (AtomLayer M.molecule.data.layers.bounds) = caps.ell := by
    rw [LayerBounds.card_atomLayer, clauses.lowest, clauses.highest]
    omega
  have lower : truncationLowerRho M ≤ M.definition71Rho := by
    have split := definition71Rho_eq_truncationLowerRho M
    omega
  have rho := M.definition71Rho_le_original_counts
  rw [layers] at rho
  refine ⟨atoms, ?_, ?_⟩
  · calc
      truncationLowerRho M ≤ M.definition71Rho := lower
      _ ≤ _ := rho
      _ ≤ _ := by gcongr
  · calc
      truncationTopKappa M ≤ M.molecule.data.layers.rootLines.card := by
        unfold truncationTopKappa
        apply Finset.card_le_card
        intro line member
        simp only [Finset.mem_filter] at member
        exact member.1
      _ ≤ M.molecule.data.incidence.lineFinset.card := by
        apply Finset.card_le_card
        intro line _
        exact M.molecule.data.incidence.mem_lineFinset line
      _ = M.molecule.data.incidence.lineCount := M.molecule.data.incidence.card_lineFinset
      _ ≤ _ := lines

/-- The counted classes of a predicate with the count clauses are finite. -/
theorem truncationRootClass_finite (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) (predicate : InitialGainMolecule → Prop)
    (clauses : ∀ M, predicate M → TruncationCountClauses (parameters.fParameters ell) M)
    (H : Finset ℕ) : Finite (TruncationRootClass predicate H) := by
  let A := (parameters.fParameters ell).section15TruncationAtomBound
  let P := (parameters.fParameters ell).section15TruncationLineBound
  let profiles : Finset (ℕ × ℕ × ℕ) :=
    Finset.range (A + 1) ×ˢ (Finset.range (P + (parameters.fParameters ell).ell *
      (4 * A + 2 * P) + 1) ×ˢ Finset.range (P + 1))
  have labels : (H.card : ℝ) ≤ |Real.log parameters.epsilon| ^ H.card := by
    have two : (2 : ℝ) ≤ |Real.log parameters.epsilon| := by
      have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
      linarith
    calc
      (H.card : ℝ) ≤ (2 : ℝ) ^ H.card := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) two _
  haveI fiberFinite : ∀ p : profiles,
      Finite (TruncationKappaFiber predicate H p.1.1 p.1.2.1 p.1.2.2) := fun p =>
    (truncationKappa_counting parameters dimension small ell predicate clauses H
      p.1.1 p.1.2.1 p.1.2.2 H.card labels).1
  have member (cls : TruncationRootClass predicate H) : truncationProfile cls ∈ profiles := by
    obtain ⟨atoms, rho, kappa⟩ := truncationTriple_le (clauses _ (Quotient.out cls).2.1)
    simp only [profiles, Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le atoms, Nat.lt_succ_of_le rho, Nat.lt_succ_of_le kappa⟩
  let toSigma (cls : TruncationRootClass predicate H) :
      Σ p : profiles, TruncationKappaFiber predicate H p.1.1 p.1.2.1 p.1.2.2 :=
    ⟨⟨truncationProfile cls, member cls⟩,
      ⟨cls, Quotient.out cls, Quotient.out_eq cls, rfl, rfl, rfl⟩⟩
  exact Finite.of_injective toSigma
    (Function.LeftInverse.injective (g := fun x => x.2.1) fun _ => rfl)

/-- **FRONT's whole classes of a layer are finite.** -/
theorem wholeClass_finite (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ) :
    Finite (ActualPositiveTruncationWholeClass (parameters.fParameters ell) s) := by
  haveI := truncationRootClass_finite parameters dimension small ell
    (wholePredicate (parameters.fParameters ell)) (fun M member => wholePredicate_clauses M member)
    (Finset.Icc 1 s)
  exact Finite.of_injective wholeClassMap wholeClassMap_injective

end Finite

/-! ## FRONT's named layer mass -/

section FrontLayer

/-- The layer `⟨prior + 1, _⟩` of FRONT's layer mass at an actual prior sector,
written as FRONT's private `currentLayerIndex parameters prior` is written; the
two are definitionally equal (see `actualFullTruncationWholeClassPLUSLayerMass_eq_tsum`). -/
def priorNextLayer (parameters : Proposition325Parameters) (prior : Fin parameters.L) :
    PositiveCumulantLayerIndex parameters.L :=
  ⟨prior.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- **FRONT's layer mass, unfolded.** By definition, FRONT's named layer mass
at the prior sector `prior` is the root scale `ε^{s(d−1)}` times the `tsum` of
the whole-class PLUS over FRONT's literal full class type at the layer
`priorNextLayer parameters prior = ⟨prior + 1, _⟩`. -/
theorem actualFullTruncationWholeClassPLUSLayerMass_eq_tsum {d : ℕ}
    (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (s : ℕ) (prior : Fin parameters.L) :
    actualFullTruncationWholeClassPLUSLayerMass parameters hd two f0 finite s prior =
      ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        ∑' target : ActualPositiveTruncationWholeClass
            (parameters.fParameters (priorNextLayer parameters prior)) s,
          actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
            parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite)
            .near target :=
  rfl

/-- **FRONT's layer mass is a finite class sum.** Under exactly the hypotheses
that make the whole classes finite (`1 ≤ d` and `Γ + 2 ≤ |log ε|`), FRONT's
named layer mass at `prior` is the root scale `ε^{s(d−1)}` times the finite
sum of the whole-class PLUS over all whole classes of the layer
`priorNextLayer parameters prior`, enumerated by the `Fintype` from
`wholeClass_finite`. -/
theorem actualFullTruncationWholeClassPLUSLayerMass_eq_sum {d : ℕ}
    (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (s : ℕ) (prior : Fin parameters.L)
    (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|) :
    letI : Fintype (ActualPositiveTruncationWholeClass
        (parameters.fParameters (priorNextLayer parameters prior)) s) :=
      @Fintype.ofFinite _
        (wholeClass_finite parameters dimension small (priorNextLayer parameters prior) s)
    actualFullTruncationWholeClassPLUSLayerMass parameters hd two f0 finite s prior =
      ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        ∑ target ∈ (Finset.univ : Finset (ActualPositiveTruncationWholeClass
            (parameters.fParameters (priorNextLayer parameters prior)) s)),
          actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
            parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite)
            .near target := by
  haveI := wholeClass_finite parameters dimension small (priorNextLayer parameters prior) s
  letI := Fintype.ofFinite (ActualPositiveTruncationWholeClass
    (parameters.fParameters (priorNextLayer parameters prior)) s)
  rw [actualFullTruncationWholeClassPLUSLayerMass_eq_tsum, tsum_fintype]

/-- **FRONT's layer is a counted family.** At FRONT's layer
`priorNextLayer parameters prior`, every member of `wholePredicate` satisfies
cc's count clauses, `wholeClassMap` sends FRONT's whole classes injectively
into cc's counted classes `TruncationRootClass (wholePredicate caps)
(Finset.Icc 1 s)`, and the counted page-178 profile of the image is FRONT's
profile. These are the clause, class-map, injectivity and profile inputs of
`Section15QuantitativeClassSum.exists_pos_truncation_classSum_le` at
`ell = priorNextLayer parameters prior` and `H = Finset.Icc 1 s`; the finite
index type is `wholeClass_finite` at that layer. -/
theorem priorNextLayer_wholeClassMap_counted (parameters : Proposition325Parameters)
    (prior : Fin parameters.L) (s : ℕ) :
    (∀ M, wholePredicate (parameters.fParameters (priorNextLayer parameters prior)) M →
        TruncationCountClauses (parameters.fParameters (priorNextLayer parameters prior)) M) ∧
      Function.Injective
        (wholeClassMap (caps := parameters.fParameters (priorNextLayer parameters prior))
          (s := s)) ∧
      ∀ target : ActualPositiveTruncationWholeClass
          (parameters.fParameters (priorNextLayer parameters prior)) s,
        truncationProfile (wholeClassMap target) = wholeClassProfile target :=
  ⟨fun M member => wholePredicate_clauses M member, wholeClassMap_injective,
    truncationProfile_wholeClassMap⟩

end FrontLayer

end

end Boltzmann.Estimates.Section15ActualFullTruncationCountClassBridge
