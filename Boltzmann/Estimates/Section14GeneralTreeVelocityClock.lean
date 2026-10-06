module

public import Boltzmann.Molecule.Section14GeneralTreeRootBoundary
public import Boltzmann.Estimates.Section14ExactTGaussianClock
public import Boltzmann.Estimates.ActualWholeEndEnergyBalance
public import Boltzmann.Estimates.ActualOriginalEdgeEnergy
public import Boltzmann.Molecule.Section14RegularRelativeSpeed
public import Boltzmann.Molecule.Definition73FixedTopContactSupport
public import Boltzmann.Molecule.Section14NativeBinaryClockDomain
public import Boltzmann.Molecule.Section14TreeClassEmbedding
public import Boltzmann.HardSphere.Section14TErrorCounting

/-!
# Section 14: the velocity/clock prefactor of a general `rho = 0` tree

Locked arXiv:2408.07818v3, Section 14.3 (the `rho = 0` sub-leading trees),
Proposition 9.8 ((9.84)--(9.85)) and (14.9).

For an exact `T` representative `M` with `rho(M) = 0`, the published exact-`T`
velocity/clock prefactor (`section14_exactT_subleading_velocity_clock`) holds
under a speed cap `S`, with the loss `(1 + 2S)^{rho_7.1}` and `rho_7.1 = 1`
(one root crossing, no recollision). On every backward fiber of the root
boundary the cap `S = sqrt E` holds with the actual bottom energy `E`, so the
prefactor can be applied state by state; the clock bound against the positive
finite volume of the original strict time domain bounds it uniformly, and
`1 + 2 sqrt E ≤ e^{1/gamma} e^{gamma E}` returns the speed loss to the Gaussian.

* `ae_backward_bottom_energy`: on every backward fiber the bottom energy is the
  energy of the supplied top tuple;
* `volume_projectedDomain_empty`, `timeDomain_nonempty`,
  `timeDomain_volume_pos`, `timeDomain_volume_ne_top`: the original strict
  single-layer time domain has positive finite volume, equal to that of the
  projected domain with no omitted clock;
* `section14GeneralTree_top_source`: one constant `P` with, at EVERY top tuple,
  the a.e. bound of the outgoing relative-speed product times the input
  Maxwellian and root weight by `P` times the Gaussian of the free tops, and
  `P |D| = e^{10^5 L/beta} e^{32 A^3} (C sqrt(10^5 T/beta) sqrt tau)^n`.

The factor `e^{10^5 L / beta}` is a single `L`-dependent constant (not a power
of `n`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14GeneralTree

open Classical MeasureTheory BackwardPrefixSuccessor RegularJointBackwardAssembly
open RetainedFixedTopDisintegration BackwardRawTopReadback
open scoped ENNReal BigOperators

noncomputable section

/-! ## Energy on every backward fiber -/

/-- On every actual backward fiber, the bottom energy is the energy of the
supplied top tuple. -/
theorem ae_backward_bottom_energy {N : RawIncidence} {d : ℕ}
    (schedule : N.Definition73AtomLinearization) (path : N.LinePathWellFormed)
    (presentations : N.Definition73AtomBranchPresentationFamily) {epsilon : ℝ} (he : 0 < epsilon)
    (top : Definition73LinePhaseConfiguration d N) :
    ∀ᵐ state ∂backwardRegularStateKernel schedule path presentations epsilon top,
      (∑ edge ∈ N.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) = ∑ line, ‖(top line).2‖ ^ 2 := by
  filter_upwards [FixedTopContactSupport.backwardRegularStateKernel_ae_contact schedule path presentations he top,
    backwardRegularStateKernel_ae_originalTop schedule path presentations epsilon top] with state contact readback
  have energy := ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy
    N path presentations (fun edge => (state.1 edge).2)
    (fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      (presentations atom) epsilon state (contact atom))
  have atEnd (edge : N.TopEnd) : state.1 edge.1 = top (N.lineOfEdge edge.1) := by
    have atLine := congrFun readback (N.lineOfEdge edge.1)
    change state.1 (path.lineEnds.topEndOf (N.lineOfEdge edge.1)).1 = _ at atLine
    rw [path.lineEnds.topEndOf_lineOfEdge] at atLine
    exact atLine
  letI : Fintype N.TopEnd := Finset.fintypeCoeSort N.topEndEdges
  have reindex := path.lineEnds.lineEquivTopEnd.symm.sum_comp (fun line => ‖(top line).2‖ ^ 2)
  have coeSum : (∑ edge : N.TopEnd, ‖(top (N.lineOfEdge edge.1)).2‖ ^ 2) =
      ∑ edge ∈ N.topEndEdges, ‖(top (N.lineOfEdge edge)).2‖ ^ 2 := by
    change (∑ edge : ↥N.topEndEdges, ‖(top (N.lineOfEdge edge.1)).2‖ ^ 2) = _
    exact Finset.sum_coe_sort N.topEndEdges (fun edge => ‖(top (N.lineOfEdge edge)).2‖ ^ 2)
  calc
    _ = ∑ edge ∈ N.topEndEdges, ‖(state.1 edge).2‖ ^ 2 := energy.symm
    _ = ∑ edge ∈ N.topEndEdges, ‖(top (N.lineOfEdge edge)).2‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro edge member
      rw [atEnd ⟨edge, member⟩]
    _ = _ := coeSum.symm.trans reindex

/-! ## The original strict clock domain -/

section Clock

variable {N : RawIncidence}

/-- The projected domain with no omitted clock has the volume of the whole
strict domain. -/
theorem volume_projectedDomain_empty (layers : LayerData N) (tau : PositiveLayerWidth) :
    volume (ActualProjectedClockDomain.projectedDomain layers tau ∅) =
      volume (definition73RealAssociatedTimeDomain layers tau) := by
  let σ : ↥((Finset.univ : Finset N.Atom) \ ∅) ≃ N.Atom :=
    Equiv.subtypeUnivEquiv (fun atom => by simp)
  let e := MeasurableEquiv.piCongrLeft (fun _ : N.Atom => ℝ) σ
  have preserving : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : N.Atom => ℝ) σ
  have read (retained : ↥((Finset.univ : Finset N.Atom) \ ∅) → ℝ) (a : ↥((Finset.univ : Finset N.Atom) \ ∅)) :
      e retained a.1 = retained a :=
    MeasurableEquiv.piCongrLeft_apply_apply σ (β := fun _ : N.Atom => ℝ) retained a
  have image : ActualProjectedClockDomain.projectedDomain layers tau ∅ =
      e ⁻¹' definition73RealAssociatedTimeDomain layers tau := by
    ext retained
    rw [Set.mem_preimage]
    constructor
    · rintro ⟨times, member, rfl⟩
      have same : e (fun atom : ↥((Finset.univ : Finset N.Atom) \ ∅) => times atom.1) = times := by
        funext atom
        exact read _ (σ.symm atom)
      rw [same]
      exact member
    · intro member
      exact ⟨e retained, member, funext fun a => read retained a⟩
  rw [image]
  exact preserving.measure_preimage_equiv _

/-- A single-layer strict domain is nonempty: the clocks are spread in the
layer window in the order of an actual linearization. -/
theorem timeDomain_nonempty (schedule : N.Definition73AtomLinearization) (layers : LayerData N)
    (tau : PositiveLayerWidth) (ell : ℕ) (singleLayer : ∀ atom, (layers.atomLayer atom).1 = ell) :
    (definition73RealAssociatedTimeDomain layers tau).Nonempty := by
  have tauPositive : (0 : ℝ) < tau.1 := tau.2
  let n : ℝ := N.atomCount
  let shift := fun atom : N.Atom => (tau.1 : ℝ) * (((schedule.indexOf atom : ℕ) : ℝ) + 1) / (n + 1)
  refine ⟨fun atom => ((ell : ℝ) - 1) * (tau.1 : ℝ) + shift atom, fun atom => ?_, fun parent child relation => ?_⟩
  · rw [singleLayer atom]
    have index : ((schedule.indexOf atom : ℕ) : ℝ) + 1 ≤ n := by
      have := (schedule.indexOf atom).isLt
      dsimp only [n]
      exact_mod_cast this
    have positive : 0 < shift atom := by dsimp only [shift]; positivity
    have small : shift atom < (tau.1 : ℝ) := by
      dsimp only [shift]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    constructor <;> nlinarith
  · have order : (schedule.indexOf child : ℕ) < schedule.indexOf parent := schedule.indexOf_lt_of_parent relation
    have orderReal : ((schedule.indexOf child : ℕ) : ℝ) < ((schedule.indexOf parent : ℕ) : ℝ) := by
      exact_mod_cast order
    have shifts : shift child < shift parent := by
      dsimp only [shift]
      apply div_lt_div_of_pos_right _ (by positivity)
      nlinarith
    linarith

/-- The strict single-layer domain has positive volume. -/
theorem timeDomain_volume_pos (schedule : N.Definition73AtomLinearization) (layers : LayerData N)
    (tau : PositiveLayerWidth) (ell : ℕ) (singleLayer : ∀ atom, (layers.atomLayer atom).1 = ell) :
    0 < volume (definition73RealAssociatedTimeDomain layers tau) :=
  (isOpen_definition73RealAssociatedTimeDomain layers tau).measure_pos volume
    (timeDomain_nonempty schedule layers tau ell singleLayer)

/-- The strict single-layer domain has finite volume. -/
theorem timeDomain_volume_ne_top (layers : LayerData N) (tau : PositiveLayerWidth) (ell : ℕ)
    (singleLayer : ∀ atom, (layers.atomLayer atom).1 = ell) :
    volume (definition73RealAssociatedTimeDomain layers tau) ≠ ⊤ := by
  have subset : definition73RealAssociatedTimeDomain layers tau ⊆
      Set.Icc (fun _ : N.Atom => ((ell : ℝ) - 1) * (tau.1 : ℝ)) (fun _ => (ell : ℝ) * (tau.1 : ℝ)) := by
    intro times member
    constructor
    · intro atom
      have lower := (member.1 atom).1
      rw [singleLayer atom] at lower
      exact lower.le
    · intro atom
      have upper := (member.1 atom).2
      rw [singleLayer atom] at upper
      exact upper.le
  exact ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono subset)

end Clock

/-! ## Exact `T` trees -/

/-- An exact `T` representative has every atom in its physical layer. -/
theorem exactT_atomLayer {p : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
    (member : MoleculeData.ExactIsTRepresentative p M) (atom : M.data.incidence.Atom) :
    (M.data.layers.atomLayer atom).1 = p.ell := by
  have lower := (M.data.layers.atomLayer atom).lower_le
  have upper := (M.data.layers.atomLayer atom).le_upper
  have lo := member.1
  have hi := member.2.1
  omega

/-- Definition 7.1's `rho` of an exact `T` tree is the root crossing alone. -/
theorem exactT_definition71Rho_eq_one {p : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
    (member : MoleculeData.ExactIsTRepresentative p M)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0) :
    M.definition71Rho = 1 := by
  rw [(HardSphere.Section14TErrorCounting.exactT_singleRootShape member).definition71Rho_eq_one_add_recollisionNumber,
    rhoZero]
  rfl

/-- The exact-`T` clock constant of Proposition 9.8 at `rho_7.1 = 1` with no
omitted clock. -/
def exactTClockFactor (Gamma : ℕ) (T beta tau : ℝ) (n : ℕ) : ℝ :=
  Real.exp (32 * ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) * (1 + 8 * (Gamma : ℝ))) ^ 3) *
    (Real.exp (64 * ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) * (1 + 8 * (Gamma : ℝ))) ^ 3) *
      (4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
      Real.sqrt (100000 * T / beta) * Real.sqrt tau) ^ n

theorem exactTClockFactor_nonneg (Gamma : ℕ) (T beta tau : ℝ) (n : ℕ) :
    0 ≤ exactTClockFactor Gamma T beta tau n := by
  have c : 0 ≤ ActualAncestorWeightSummability.ancestorWeightConstant :=
    ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
  unfold exactTClockFactor
  positivity

/-- The general-tree clock factor: the exact-`T` constant and the speed cost
`e^{1/gamma}`, `gamma = beta / (10^5 L)`. -/
def generalTreeClockFactor (L Gamma : ℕ) (T beta tau : ℝ) (n : ℕ) : ℝ :=
  Real.exp (100000 * (L : ℝ) / beta) * exactTClockFactor Gamma T beta tau n

theorem generalTreeClockFactor_nonneg (L Gamma : ℕ) (T beta tau : ℝ) (n : ℕ) :
    0 ≤ generalTreeClockFactor L Gamma T beta tau n :=
  mul_nonneg (Real.exp_pos _).le (exactTClockFactor_nonneg Gamma T beta tau n)

/-- **The exact-`T` prefactor of a tree with no omitted clock.** The published
exact-`T` velocity/clock prefactor at the speed cap `speed`, read at
`rho_7.1 = 1` and with the whole clock domain. -/
theorem exactT_tree_velocity_clock (p : MoleculeData.Definition320TParameters) (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative p M)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {beta T : ℝ} (betaPositive : 0 < beta)
    (betaUpper : beta ≤ 100000 * (p.L : ℝ))
    (timeBudget : (p.L : ℝ) * (tau.1 : ℝ) ≤ T)
    (speed : ℝ) (speedNonnegative : 0 ≤ speed) :
    ∃ Bs : ℝ, 1 ≤ Bs ∧
      (∀ (d : ℕ) (velocity : M.data.incidence.Edge → Velocity d),
        (∀ edge, ‖velocity edge‖ ≤ speed) →
        (∀ atom : M.data.incidence.Atom,
          ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
            ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
        (∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
          velocity ((presentations atom).bottomEdgeAtSlot slot) =
            velocity ((presentations atom).topEdgeAtSlot slot)) →
        (∏ atom : M.data.incidence.Atom,
          (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
            velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
          Bs * Real.exp ((beta / (100000 * (p.L : ℝ))) *
            ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2)) ∧
      ENNReal.ofReal Bs * volume (ActualProjectedClockDomain.projectedDomain M.data.layers tau ∅) ≤
        ENNReal.ofReal ((1 + 2 * speed) *
          exactTClockFactor p.recollisionCap T beta tau.1 M.data.incidence.atomCount) := by
  obtain ⟨Bs, bsOne, velocityBound, clockBound⟩ := section14_exactT_subleading_velocity_clock
    p M member presentations tau betaPositive betaUpper timeBudget speed speedNonnegative
  refine ⟨Bs, bsOne, velocityBound, ?_⟩
  let scale := max (max 1 ((tau.1 : ℝ)⁻¹)) (M.data.incidence.atomCount : ℝ)
  have scaleOne : 1 ≤ scale := (le_max_left _ _).trans (le_max_left _ _)
  have atoms : (M.data.incidence.atomCount : ℝ) ≤ scale ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact le_max_right _ _
  have inverse : (tau.1 : ℝ)⁻¹ ≤ scale := (le_max_right _ _).trans (le_max_left _ _)
  refine (clockBound scale 1 scaleOne zero_le_one atoms inverse ∅).trans_eq ?_
  rw [exactT_definition71Rho_eq_one member rhoZero]
  congr 1
  unfold exactTClockFactor
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one, pow_one]
  ring

/-- The scalar core of the source bound: the state-dependent prefactor of the
capped velocity estimate is paid by the clock volume and the Gaussian. -/
theorem source_arith {prod Bs vr K gamma E Z F inWeight outWeight freeWeight : ℝ}
    (vrPos : 0 < vr) (gammaPos : 0 < gamma) (kNonneg : 0 ≤ K)
    (product : prod ≤ Bs * Real.exp (gamma * E))
    (clock : Bs * vr ≤ (1 + 2 * Real.sqrt E) * K)
    (split : E = Z + F) (zNonneg : 0 ≤ Z) (fNonneg : 0 ≤ F)
    (gapOut : outWeight + 2 * gamma ≤ inWeight) (gapFree : freeWeight + 2 * gamma ≤ inWeight) :
    prod * Real.exp (-inWeight * E + outWeight * Z) ≤
      Real.exp (1 / gamma) * K / vr * Real.exp (-freeWeight * F) := by
  have eNonneg : 0 ≤ E := by rw [split]; linarith
  have bsBound : Bs ≤ (1 + 2 * Real.sqrt E) * K / vr := (le_div_iff₀ vrPos).mpr clock
  have amgm : 2 * Real.sqrt E ≤ gamma * E + 1 / gamma := by
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt E := ⟨_, rfl⟩
    have square : E = s ^ 2 := by rw [hs, Real.sq_sqrt eNonneg]
    rw [← hs, square]
    have expand : gamma * s ^ 2 + 1 / gamma - 2 * s = (gamma * s - 1) ^ 2 / gamma := by
      field_simp
      ring
    have nonneg : 0 ≤ (gamma * s - 1) ^ 2 / gamma := by positivity
    linarith
  have speedCost : 1 + 2 * Real.sqrt E ≤ Real.exp (1 / gamma) * Real.exp (gamma * E) := by
    calc
      1 + 2 * Real.sqrt E ≤ Real.exp (2 * Real.sqrt E) := by
        linarith [Real.add_one_le_exp (2 * Real.sqrt E)]
      _ ≤ Real.exp (gamma * E + 1 / gamma) := Real.exp_le_exp.mpr amgm
      _ = _ := by rw [Real.exp_add, mul_comm]
  have exponent : 2 * gamma * E + (-inWeight * E + outWeight * Z) ≤ -freeWeight * F := by
    rw [split]
    nlinarith
  calc
    prod * Real.exp (-inWeight * E + outWeight * Z) ≤
        (Bs * Real.exp (gamma * E)) * Real.exp (-inWeight * E + outWeight * Z) :=
      mul_le_mul_of_nonneg_right product (Real.exp_pos _).le
    _ ≤ ((1 + 2 * Real.sqrt E) * K / vr * Real.exp (gamma * E)) *
        Real.exp (-inWeight * E + outWeight * Z) := by gcongr
    _ ≤ ((Real.exp (1 / gamma) * Real.exp (gamma * E)) * K / vr * Real.exp (gamma * E)) *
        Real.exp (-inWeight * E + outWeight * Z) := by gcongr
    _ = Real.exp (1 / gamma) * K / vr *
        Real.exp (2 * gamma * E + (-inWeight * E + outWeight * Z)) := by
      rw [show 2 * gamma * E + (-inWeight * E + outWeight * Z) =
          gamma * E + (gamma * E + (-inWeight * E + outWeight * Z)) by ring,
        Real.exp_add (gamma * E) (gamma * E + (-inWeight * E + outWeight * Z)),
        Real.exp_add (gamma * E) (-inWeight * E + outWeight * Z)]
      ring
    _ ≤ _ := by gcongr

/-! ## The source bound -/

section Source

variable (p : MoleculeData.Definition320TParameters) (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "root" => boundaryRootLine M uniqueRoot connected hasAtom

/-- The volume of the strict time domain of the root boundary is that of the
projected domain of `M` with no omitted clock. -/
theorem section14RootBoundary_timeDomain_volume (tau : PositiveLayerWidth) :
    definition73RealAtomTimeLebesgueVolume (B).data.incidence
        (definition73RealAssociatedTimeDomain (B).data.layers tau) =
      volume (ActualProjectedClockDomain.projectedDomain M.data.layers tau ∅) := by
  rw [volume_projectedDomain_empty]
  have same : definition73RealAssociatedTimeDomain (B).data.layers tau =
      definition73RealAssociatedTimeDomain M.data.layers tau := by
    ext times
    exact M.section14RootBoundary_timeDomain_iff uniqueRoot connected hasAtom tau times
  rw [same]
  rfl

include member rhoZero in
/-- **The source bound of a general `rho = 0` exact `T` tree.** For input,
output and free Gaussian weights with gaps `2 gamma`, `gamma = beta/(10^5 L)`,
one constant `P` bounds, at EVERY top tuple and almost every state of its
backward fiber, the outgoing relative-speed product times the input Gaussian
and the output root weight by `P` times the Gaussian of the free tops; `P`
times the original clock volume is the general-tree clock factor. -/
theorem section14GeneralTree_top_source {beta : ℝ} (betaPositive : 0 < beta)
    (betaUpper : beta ≤ 100000 * (p.L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (p.L : ℝ) * (tau.1 : ℝ) ≤ T)
    {epsilon : ℝ} (he : 0 < epsilon) {inWeight outWeight freeWeight : ℝ}
    (gapOut : outWeight + 2 * (beta / (100000 * (p.L : ℝ))) ≤ inWeight)
    (gapFree : freeWeight + 2 * (beta / (100000 * (p.L : ℝ))) ≤ inWeight) :
    ∃ P : ℝ, 0 ≤ P ∧
      (∀ top : Definition73LinePhaseConfiguration d (B).data.incidence,
        ∀ᵐ state ∂backwardRegularStateKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon top,
          (∏ atom : (B).data.incidence.Atom,
            (1 + ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2 -
              (state.1 ((presentations atom).topEdgeAtSlot 1)).2‖)) *
            Real.exp (-inWeight * (∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) +
              outWeight * ‖(top root).2‖ ^ 2) ≤
            P * Real.exp (-freeWeight * ∑ line ∈ Finset.univ \ {root}, ‖(top line).2‖ ^ 2)) ∧
      ENNReal.ofReal P * definition73RealAtomTimeLebesgueVolume (B).data.incidence
          (definition73RealAssociatedTimeDomain (B).data.layers tau) =
        ENNReal.ofReal (generalTreeClockFactor p.L p.recollisionCap T beta tau.1
          M.data.incidence.atomCount) := by
  let path := (B).wellFormed.linePathWellFormed
  let originals : M.data.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => (M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom).symm
      (presentations atom)
  have bottomEdges : (B).data.incidence.bottomEndEdges = M.data.incidence.bottomEndEdges := by
    ext edge
    exact M.section14RootBoundary_isEndOnSide_iff uniqueRoot connected hasAtom .bottom edge
  have singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = p.ell :=
    exactT_atomLayer member
  -- the original clock volume
  obtain ⟨v, hv⟩ : ∃ v, v = volume (ActualProjectedClockDomain.projectedDomain M.data.layers tau ∅) := ⟨_, rfl⟩
  have vEq : v = volume (definition73RealAssociatedTimeDomain M.data.layers tau) :=
    hv.trans (volume_projectedDomain_empty M.data.layers tau)
  have vPos : 0 < v := vEq ▸ timeDomain_volume_pos
    ((M.section14RootBoundaryScheduleEquiv uniqueRoot connected hasAtom).symm schedule)
    M.data.layers tau p.ell singleLayer
  have vTop : v ≠ ⊤ := vEq ▸ timeDomain_volume_ne_top M.data.layers tau p.ell singleLayer
  obtain ⟨vr, hvr⟩ : ∃ vr, vr = v.toReal := ⟨_, rfl⟩
  have vrPos : 0 < vr := hvr ▸ ENNReal.toReal_pos vPos.ne' vTop
  have vOfReal : v = ENNReal.ofReal vr := by rw [hvr, ENNReal.ofReal_toReal vTop]
  obtain ⟨K, hK⟩ : ∃ K, K = exactTClockFactor p.recollisionCap T beta tau.1 M.data.incidence.atomCount :=
    ⟨_, rfl⟩
  have kNonneg : 0 ≤ K := hK ▸ exactTClockFactor_nonneg _ _ _ _ _
  obtain ⟨gamma, hgamma⟩ : ∃ gamma, gamma = beta / (100000 * (p.L : ℝ)) := ⟨_, rfl⟩
  have layersPositive : (0 : ℝ) < p.L := by
    exact_mod_cast lt_of_lt_of_le p.ell_positive p.ell_le_L
  have gammaPositive : 0 < gamma := hgamma ▸ div_pos betaPositive (by positivity)
  refine ⟨Real.exp (1 / gamma) * K / vr, by positivity, ?_, ?_⟩
  · intro top
    filter_upwards [FixedTopContactSupport.backwardRegularStateKernel_ae_contact schedule path presentations he top,
      ae_backward_bottom_energy schedule path presentations he top] with state contact energyTop
    obtain ⟨E, hE⟩ : ∃ E, E = ∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := ⟨_, rfl⟩
    have split : E = ‖(top root).2‖ ^ 2 + ∑ line ∈ Finset.univ \ {root}, ‖(top line).2‖ ^ 2 := by
      rw [hE, energyTop, Finset.sdiff_singleton_eq_erase,
        ← Finset.add_sum_erase Finset.univ (fun line => ‖(top line).2‖ ^ 2) (Finset.mem_univ root)]
    have localEnergy := fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      (presentations atom) epsilon state (contact atom)
    have cutoff : ∀ edge : M.data.incidence.Edge, ‖(state.1 edge).2‖ ≤ Real.sqrt E := by
      intro edge
      have bound := ActualOriginalEdgeEnergy.original_edge_energy_le_bottom (B).data.incidence schedule path
        presentations (fun edge => (state.1 edge).2) localEnergy edge
      rw [← hE] at bound
      simpa only [abs_norm] using Real.abs_le_sqrt bound
    have copies (atom : M.data.incidence.Atom) (kind : M.data.incidence.atomKind atom = .O) (slot : Fin 2) :
        (state.1 ((originals atom).bottomEdgeAtSlot slot)).2 =
          (state.1 ((originals atom).topEdgeAtSlot slot)).2 := by
      have kindB : (B).data.incidence.atomKind atom = .O := kind
      have phases : (presentations atom).outgoingPhasePair state.1 =
          (presentations atom).incomingPhasePair state.1 := by
        simpa only [kindB, definition73SerialOutput] using (contact atom).2.2
      fin_cases slot
      · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) phases).symm
      · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) phases).symm
    obtain ⟨Bs, bsOne, velocityBound, clockBound⟩ := exactT_tree_velocity_clock p M member rhoZero originals tau
      betaPositive betaUpper timeBudget (Real.sqrt E) (Real.sqrt_nonneg E)
    have productBound := velocityBound d (fun edge => (state.1 edge).2) cutoff localEnergy copies
    rw [← bottomEdges] at productBound
    have product : (∏ atom : (B).data.incidence.Atom,
        (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) ≤ Bs * Real.exp (gamma * E) := by
      rw [hE, hgamma]
      exact productBound
    rw [← hv, vOfReal, ← hK, ← ENNReal.ofReal_mul (zero_le_one.trans bsOne)] at clockBound
    have clockReal : Bs * vr ≤ (1 + 2 * Real.sqrt E) * K :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) kNonneg)).mp clockBound
    have speeds : (∏ atom : (B).data.incidence.Atom,
        (1 + ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).topEdgeAtSlot 1)).2‖)) =
        ∏ atom : (B).data.incidence.Atom,
          (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
            (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖) := by
      apply Finset.prod_congr rfl
      intro atom _
      exact congrArg (fun speed : ℝ => 1 + speed)
        (section14_relative_speed_eq_of_regularContact (presentations atom) he state (contact atom))
    rw [speeds, ← hE]
    exact source_arith vrPos gammaPositive kNonneg product clockReal split (sq_nonneg _)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (hgamma ▸ gapOut) (hgamma ▸ gapFree)
  · rw [section14RootBoundary_timeDomain_volume M uniqueRoot connected hasAtom tau, ← hv, vOfReal,
      ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ vrPos.ne']
    congr 1
    rw [hK, hgamma, one_div_div]
    rfl

end Source

end

end Boltzmann.Molecule.Section14GeneralTree
