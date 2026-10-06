module

public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationClassReadback
public import Boltzmann.Estimates.Section15QuantitativeClassSum
public import Boltzmann.Estimates.Section15QuantitativeTreeDownStatement
public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalRepresentative

/-!
# Section 15: one truncation layer of (3.20) on FRONT's whole classes

Locked source: arXiv:2408.07818v3.

* Printed page 178, proof of Proposition 6.3 assuming Proposition 15.1:
  "Let `M ∈ F^{trc.err}_{Λ_ℓ}` and `r(M) = [s]` be fixed. ... With the number
  of choices for `M` under control, now fix one `M`. By the same proof of
  Proposition 6.2 (in Section 9.2), we know that Proposition 6.3 holds,
  provided ...".
* Printed page 65, Proposition 7.5, (7.7):
  `‖|IN_M|(z_H)‖_{L¹} = ε^{(d−1)|H|} · I_M(Q_M)`.
* Printed page 85, (9.52)--(9.53): the class count times `sup I_{M'}(Q')`,
  and `I_{M'}(Q') ≤ τ^{|M|/9} · ε^{−(d−1)|H| + 2υ/5 + (5C*₁₃)⁻¹ρ} · |log ε|^{C*ρ}`.
* Printed pages 13--14, Definition 1.6(1)--(2): `L` is fixed before `ε`,
  `τ = t_fin/L`, and the constants `C` do not depend on `L` (those that do
  are the `C*`).

## What is proved

* (B1) FRONT's qualified whole classes of a layer
  (`ActualPositiveTruncationWholeClass caps s`) are counted classes:
  `wholeClassMap` is `Quotient.map` of the identity on the decorated molecule
  into `TruncationRootClass (wholePredicate caps) (Finset.Icc 1 s)`, where
  `wholePredicate` is FRONT's representative condition without its literal
  roots; it is injective (`wholeClassMap_injective`); the page-178 profile of
  the image is the profile read from FRONT's representative
  (`truncationProfile_wholeClassMap`, through the isomorphism invariance
  `truncationLowerRho_iso`, `truncationTopKappa_iso`); every member satisfies
  `TruncationCountClauses` (`wholePredicate_clauses`, through
  `exactIsFTruncationErrorRepresentative_iff`); and the whole-class type is
  finite once `1 ≤ d` and `Γ + 2 ≤ |log ε|` (`wholeClass_finite`).
* (B2, statement only) `Section15WholeClassRate d Gamma`: HUB's per-class
  rate on these whole classes, consuming cc's `Section15ClassStatement`.
* (Composition) `exists_pos_wholeClassPLUSLayerMass_le`: GAIN's caps statement,
  `Γ ≥ section15GammaThreshold d` and the rate give one `ε₀` (after `L` and the
  numerical width) below which FRONT's layer mass
  `ε^{(d−1)s} · Σ' whole classes PLUS` is at most `ε^{υ/3}`.

## Root scale

FRONT's whole-class PLUS is `I_M(Q_M)` of (7.6)--(7.7): it contains the
literal prefactor `ε^{−(d−1)|M|_p}` (`definition73AssociatedEpsilonFactor`),
roots included, and FRONT's layer mass multiplies it by the root scale
`ε^{(d−1)s}` of (7.7). As in (9.52)--(9.53), the per-class rate is therefore
stated for the ROOT-SCALED weight `ε^{(d−1)s} · PLUS`, and the conclusion is
that FRONT's root-scaled layer mass is at most `ε^{υ/3}`; no bound on the
PLUS without its root scale is stated.

## FRONT's named layer mass

On main, `Section6ActualFullTruncationClassReadback.actualFullTruncationWholeClassPLUSLayerMass
parameters hd two f0 finite s prior` is, by definition, the left side of the
composition at `ell = ⟨prior.1 + 1, _⟩`. That module is not on this branch, so
the definitional bridge is not stated here.

## Nonclaims

* `Section15WholeClassRate` is not proved: it is HUB's Section 9.2 analysis
  for `F^{trc.err}` applied to cc's class outputs. Its only initial-data
  hypothesis is FRONT's spatial density bound `rho`; if the analysis needs
  more of Theorem 1's initial bounds, the target statement must change.
* `Section15CapsGainStatement` (GAIN's Proposition 9.7 on `section15Caps`) is a
  premise, not proved here.
* This is not Proposition 6.3: FRONT's previous-residual mass, the factor two,
  the sum over the `L` prior sectors and the error term `Err((ℓ−1)τ)` are not
  treated, and no uniform-in-time statement is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeLayerBound

open Classical Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeClassSum
open Boltzmann.Estimates.Section15QuantitativeTreeAssembly
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval
open Boltzmann.Estimates.Section6ActualPositiveLayerTruncationClassReadback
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

/-! ## B1: FRONT's whole classes as counted classes -/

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

/-! ## B1: finiteness of the whole classes -/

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

/-! ## B2: HUB's per-class rate (statement only) -/

/-- **HUB's per-class rate on FRONT's whole classes** (statement only, not
proved). From cc's class outputs (`Section15ClassStatement d Gamma`): for each
`hd` and spatial density bound `rho`, the atom constant and the maximal width
are fixed before `L`; for each `L` the logarithmic powers and `c > 0`; for each
numerical width `0 < width ≤ widthMax` one `ε₀`. Below it, for every
compatible record with this `L` and `Γ` whose physical width is at most
`width` (FRONT chooses `width = τ`, or the fixed payment width `Δ = t_fin/L`
with `τ ≤ Δ`; `ε₀` never depends on the physical `τ`), every layer, every
`s ≤ |log ε|` and every whole class, the ROOT-SCALED whole-class PLUS of
(7.7) is at most the page-178 class rate at FRONT's profile `(|M|, ρ', κ)`. -/
def Section15WholeClassRate (d Gamma : ℕ) : Prop :=
  Section15ClassStatement d Gamma →
    ∀ (hd : 2 ≤ d) (rho : ℝ≥0∞), rho ≠ ⊤ →
      ∃ rateConstant widthMax : ℝ, 0 ≤ rateConstant ∧ 0 < widthMax ∧
        (3125 * 2 ^ 33 : ℝ) * rateConstant * widthMax ^ (1 / 9 : ℝ) ≤ 1 / 2 ∧
        ∀ L : ℕ, ∃ logPower rootLogPower c : ℝ, 0 < c ∧
          ∀ width : ℝ, 0 < width → width ≤ widthMax →
            ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
              ∀ parameters : Proposition325Parameters,
                parameters.DimensionCompatible d → parameters.L = L →
                parameters.Gamma = Gamma → parameters.epsilon ≤ epsilon0 →
                (parameters.tau.1 : ℝ) ≤ width →
                ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
                  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
                  AESpatialDensityBound (fun point => f0 point) rho →
                  ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
                    (s : ℝ) ≤ |Real.log parameters.epsilon| →
                    ∀ target : ActualPositiveTruncationWholeClass (parameters.fParameters ell) s,
                      ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
                          actualPositiveTruncationWholeClassPLUS parameters.epsilon
                            parameters.epsilon_positive parameters.tau
                            (actualMeasurableLayerApproximation parameters hd two f0 finite)
                            .near target ≤
                        ENNReal.ofReal (classRate parameters d rateConstant width logPower
                          rootLogPower c (wholeClassProfile target))

/-! ## The composition -/

section Composition

/-- The class-sum counting exponent `Kc` at root-label exponent `h = 1`, as a
function of `d`, `L` and `Γ` alone. -/
def layerCountingExponent (d L Gamma : ℕ) : ℕ :=
  let e := L + ((10 * d) ^ 2) ^ L * (1 + 20 * d) + 2 + 1
  let b := e + L + 3
  kappaCodeExponent e 1 (2 * Gamma) +
    ((e + 1) * L + (b + 3) * L + (b + 1 + 2) * L + (b + 1))

/-- `truncationCountingExponent` at `h = 1` reads only `d`, `L` and `Γ`. -/
theorem truncationCountingExponent_eq_layerCountingExponent {d L Gamma : ℕ}
    (parameters : Proposition325Parameters) (compatible : parameters.DimensionCompatible d)
    (sameL : parameters.L = L) (sameGamma : parameters.Gamma = Gamma) :
    truncationCountingExponent parameters 1 = layerCountingExponent d L Gamma := by
  have dimension : parameters.scaleDimension = d := compatible
  simp only [truncationCountingExponent, layerCountingExponent,
    Proposition325Parameters.proposition104SizeExponent,
    Proposition325Parameters.layerSizeExponent, Proposition325Parameters.maximalLayerExponent,
    dimension, sameL, sameGamma]

private theorem gamma_add_two_le_absLog (parameters : Proposition325Parameters) {Gamma : ℕ}
    (sameGamma : parameters.Gamma = Gamma)
    (small : parameters.epsilon ≤ Real.exp (-((Gamma : ℝ) + 2))) :
    (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| := by
  have logBound : Real.log parameters.epsilon ≤ -((Gamma : ℝ) + 2) := by
    have := Real.log_le_log parameters.epsilon_positive small
    rwa [Real.log_exp] at this
  rw [abs_of_neg (Real.log_neg parameters.epsilon_positive parameters.epsilon_lt_one), sameGamma]
  linarith

/-- **One truncation layer of (3.20).** GAIN's caps statement, the Chapter 15
threshold on `Γ` and HUB's whole-class rate give, after `L` and the numerical
width, one `ε₀` below which FRONT's root-scaled whole-class PLUS layer mass is
at most `ε^{υ/3}`, for every compatible record whose physical width is at most
that width, every layer, every `s ≤ |log ε|` and FRONT's initial data. -/
theorem exists_pos_wholeClassPLUSLayerMass_le (d Gamma : ℕ) (hd : 2 ≤ d)
    (gammaLarge : section15GammaThreshold d ≤ Gamma)
    (capsGain : Section15CapsGainStatement d Gamma) (rate : Section15WholeClassRate d Gamma)
    (rho : ℝ≥0∞) (rhoFinite : rho ≠ ⊤) :
    ∃ widthMax : ℝ, 0 < widthMax ∧ ∀ L : ℕ, ∀ width : ℝ, 0 < width → width ≤ widthMax →
      ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
        ∀ parameters : Proposition325Parameters,
          parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
          parameters.epsilon ≤ epsilon0 → (parameters.tau.1 : ℝ) ≤ width →
          ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
            (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
            AESpatialDensityBound (fun point => f0 point) rho →
            ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
              (s : ℝ) ≤ |Real.log parameters.epsilon| →
              ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
                  ∑' target : ActualPositiveTruncationWholeClass (parameters.fParameters ell) s,
                    actualPositiveTruncationWholeClassPLUS parameters.epsilon
                      parameters.epsilon_positive parameters.tau
                      (actualMeasurableLayerApproximation parameters hd two f0 finite)
                      .near target ≤
                ENNReal.ofReal (parameters.epsilon ^ (initialLinkUpsilon d / 3)) := by
  obtain ⟨rateConstant, widthMax, rateNonnegative, widthPositive, atomSmall, perL⟩ :=
    rate (section15ClassStatement_of_caps d Gamma gammaLarge capsGain) hd rho rhoFinite
  refine ⟨widthMax, widthPositive, ?_⟩
  intro L width widthPos widthBound
  obtain ⟨logPower, rootLogPower, c, cPositive, perWidth⟩ := perL L
  obtain ⟨rateEpsilon, rateEpsilonPositive, classRateBound⟩ := perWidth width widthPos widthBound
  obtain ⟨sumEpsilon, sumEpsilonPositive, classSum⟩ :=
    exists_pos_truncation_classSum_le d (layerCountingExponent d L Gamma) rateConstant widthMax
      logPower rootLogPower c rateNonnegative atomSmall cPositive
  refine ⟨min (min rateEpsilon sumEpsilon) (Real.exp (-((Gamma : ℝ) + 2))),
    lt_min (lt_min rateEpsilonPositive sumEpsilonPositive) (Real.exp_pos _), ?_⟩
  intro parameters compatible sameL sameGamma small tauBound two f0 finite spatial ell s logRange
  have rateSmall : parameters.epsilon ≤ rateEpsilon :=
    small.trans ((min_le_left _ _).trans (min_le_left _ _))
  have sumSmall : parameters.epsilon ≤ sumEpsilon :=
    small.trans ((min_le_left _ _).trans (min_le_right _ _))
  have gammaSmall := gamma_add_two_le_absLog parameters sameGamma
    (small.trans (min_le_right _ _))
  have dimension : 1 ≤ parameters.scaleDimension := by
    have same : parameters.scaleDimension = d := compatible
    omega
  have labels : ((Finset.Icc 1 s).card : ℝ) ≤ |Real.log parameters.epsilon| ^ (1 : ℕ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel, pow_one]
    exact logRange
  haveI := wholeClass_finite parameters dimension gammaSmall ell s
  haveI := Fintype.ofFinite (ActualPositiveTruncationWholeClass (parameters.fParameters ell) s)
  have bound := classSum parameters dimension gammaSmall ell
    (wholePredicate (parameters.fParameters ell)) (fun M member => wholePredicate_clauses M member)
    (Finset.Icc 1 s) 1 labels sumSmall
    (truncationCountingExponent_eq_layerCountingExponent parameters compatible sameL sameGamma).le
    width widthPos widthBound wholeClassMap wholeClassMap_injective
    (fun target => ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
      actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
        parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite)
        .near target)
    (fun target => by
      rw [truncationProfile_wholeClassMap]
      exact classRateBound parameters compatible sameL sameGamma rateSmall tauBound two f0 finite
        spatial ell s logRange target)
  rw [← ENNReal.tsum_mul_left, tsum_fintype]
  exact bound

end Composition

end

end Boltzmann.Estimates.Section15QuantitativeLayerBound
