module

public import Boltzmann.HardSphere.Proposition45
public import Boltzmann.HardSphere.TruncatedDomain
public import Boltzmann.Statistical.Correlation
public import Boltzmann.Statistical.HardSphereEvolution

/-!
# Truncated correlation functions

This file formalizes paper Section 4.3, equations (4.9)-(4.18), with special
emphasis on Definition 4.8.  There are two deliberately distinct density
types.

* Nonnegative sector densities take values in `ENNReal`.  They are used for
  the initial density, the truncated evolution, and the truncated correlation.
  Thus their infinite sums and tail integrals have genuine nonnegative
  extended-real semantics.
* Error sector densities are real-valued and integrable.  They are produced
  by the difference `S_N^E - S_N^ell` and are not declared nonnegative.  Their
  tail integrals and infinite series require explicit integrability and
  summability witnesses.

The products in (4.13)-(4.14) are recursive ordered products: layer `ell+1`
acts after layer `ell`, so the factor with the larger layer number is on the
left, exactly as required by the sentence following (4.13).

No existence theorem for Proposition 4.7, the E-semigroup, a truncated
realization, or any analytic witness is asserted here.  Modified-flow
operators are evaluated only through supplied Proposition-4.5 integral
preservation witnesses.  The comparison used in (4.11) is a separate
`Proposition47Claim` argument.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ## Layer parameters -/

/-- The paper interval `[0:L]`, used at the discrete times `ell * tau`. -/
abbrev Definition48LayerIndex (L : ℕ) := Fin (L + 1)

/-- The paper interval `[L] = [1:L]`. -/
abbrev Definition48PositiveLayerIndex (L : ℕ) :=
  {ell : ℕ // ell ∈ Finset.Icc 1 L}

/-- The parameters from Definition 1.6 which are used in Section 4.3.

`Lambda` is indexed only on the literal positive layer interval.  The
relations defining `Lambda_ell` from `A_ell` in (1.32) belong to the global
parameter package; Section 4.3 uses only the resulting values. -/
structure Definition48Parameters where
  L : ℕ
  L_positive : 1 ≤ L
  tau : ℝ≥0
  tau_positive : 0 < tau
  epsilon : ℝ
  epsilon_positive : 0 < epsilon
  Lambda : Definition48PositiveLayerIndex L → ℕ
  Lambda_positive : ∀ ell, 1 ≤ Lambda ell
  Gamma : ℕ
  Gamma_positive : 1 ≤ Gamma

namespace Definition48Parameters

/-- The discrete time `ell * tau`. -/
def layerTime (parameters : Definition48Parameters)
    (ell : Definition48LayerIndex parameters.L) : ℝ≥0 :=
  (ell.1 : ℝ≥0) * parameters.tau

/-- The final time `t_fin = L * tau`. -/
def finalTime (parameters : Definition48Parameters) : ℝ≥0 :=
  (parameters.L : ℝ≥0) * parameters.tau

/-- The last element of `[0:L]`. -/
def terminalLayer (parameters : Definition48Parameters) :
    Definition48LayerIndex parameters.L :=
  ⟨parameters.L, Nat.lt_succ_self parameters.L⟩

@[simp]
theorem layerTime_terminalLayer (parameters : Definition48Parameters) :
    parameters.layerTime parameters.terminalLayer = parameters.finalTime :=
  rfl

end Definition48Parameters

/-- The `i`th zero-based index of `Fin L` represents paper layer `i+1`. -/
def definition48PositiveLayerOfFin {L : ℕ} (i : Fin L) :
    Definition48PositiveLayerIndex L :=
  ⟨i.1 + 1, by
    rw [Finset.mem_Icc]
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩⟩

/-- The predecessor time index of paper layer `i+1`. -/
def definition48PreviousLayerOfFin {L : ℕ} (i : Fin L) :
    Definition48LayerIndex L :=
  ⟨i.1, lt_trans i.isLt (Nat.lt_succ_self L)⟩

/-! ## Integrable signed sector densities -/

/-- A real-valued sector density together with the integrability needed to
avoid the fallback value of the Bochner integral. -/
structure Definition48IntegrableSectorDensity (d N : ℕ) where
  toFun : Boltzmann.Configuration d N → ℝ
  integrable : Integrable toFun

instance {d N : ℕ} : CoeFun (Definition48IntegrableSectorDensity d N)
    (fun _ => Boltzmann.Configuration d N → ℝ) :=
  ⟨Definition48IntegrableSectorDensity.toFun⟩

@[ext]
theorem Definition48IntegrableSectorDensity.ext
    {d N : ℕ} {first second : Definition48IntegrableSectorDensity d N}
    (h : ∀ z, first z = second z) : first = second := by
  cases first
  cases second
  simp only [mk.injEq]
  funext z
  exact h z

/-- The zero integrable sector density. -/
def definition48DensityZero (d N : ℕ) :
    Definition48IntegrableSectorDensity d N where
  toFun := 0
  integrable := integrable_zero _ _ _

/-- Pointwise addition of integrable sector densities. -/
def definition48DensityAdd {d N : ℕ}
    (first second : Definition48IntegrableSectorDensity d N) :
    Definition48IntegrableSectorDensity d N where
  toFun := fun z => first z + second z
  integrable := first.integrable.add second.integrable

/-- Pointwise subtraction of integrable sector densities. -/
def definition48DensitySub {d N : ℕ}
    (first second : Definition48IntegrableSectorDensity d N) :
    Definition48IntegrableSectorDensity d N where
  toFun := fun z => first z - second z
  integrable := first.integrable.sub second.integrable

@[simp]
theorem definition48DensityZero_apply {d N : ℕ}
    (z : Boltzmann.Configuration d N) :
    definition48DensityZero d N z = 0 :=
  rfl

@[simp]
theorem definition48DensityAdd_apply {d N : ℕ}
    (first second : Definition48IntegrableSectorDensity d N)
    (z : Boltzmann.Configuration d N) :
    definition48DensityAdd first second z = first z + second z :=
  rfl

@[simp]
theorem definition48DensitySub_apply {d N : ℕ}
    (first second : Definition48IntegrableSectorDensity d N)
    (z : Boltzmann.Configuration d N) :
    definition48DensitySub first second z = first z - second z :=
  rfl

/-- Pointwise nonnegativity, kept as a predicate because an error density is
not required to satisfy it. -/
def Definition48IntegrableSectorDensity.Nonnegative {d N : ℕ}
    (density : Definition48IntegrableSectorDensity d N) : Prop :=
  ∀ z, 0 ≤ density z

/-! ## Exact transport of integrable signed densities -/

/-- Apply the exact fiber-sum operator (3.4) to an integrable real density.

The Proposition-4.5(4) premise supplies both fiber summability and
integrability of the result. -/
def definition48ModifiedTransport
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (preservesIntegral : ModifiedFlowPreservesL1Integral realization)
    (t : ℝ≥0) (density : Definition48IntegrableSectorDensity d N) :
    Definition48IntegrableSectorDensity d N := by
  let witness := preservesIntegral t density density.integrable
  exact
    { toFun := modifiedFlowOperator realization t density
        witness.fiberSummable
      integrable := witness.transportedIntegrable }

@[simp]
theorem definition48ModifiedTransport_apply
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (preservesIntegral : ModifiedFlowPreservesL1Integral realization)
    (t : ℝ≥0) (density : Definition48IntegrableSectorDensity d N)
    (z : Boltzmann.Configuration d N) :
    definition48ModifiedTransport realization preservesIntegral t density z =
      modifiedFlowOperator realization t density
        (preservesIntegral t density density.integrable).fiberSummable z :=
  rfl

/-- Equation (4.4) gives the exact integral identity for the bundled
transport. -/
theorem integral_definition48ModifiedTransport
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (preservesIntegral : ModifiedFlowPreservesL1Integral realization)
    (t : ℝ≥0) (density : Definition48IntegrableSectorDensity d N) :
    (∫ z, definition48ModifiedTransport realization preservesIntegral t
        density z ∂volume) = ∫ z, density z ∂volume :=
  (preservesIntegral t density density.integrable).integral_eq

/-- A fiber sum preserves pointwise nonnegativity. -/
theorem definition48ModifiedTransport_nonnegative
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (preservesIntegral : ModifiedFlowPreservesL1Integral realization)
    (t : ℝ≥0) (density : Definition48IntegrableSectorDensity d N)
    (nonnegative : density.Nonnegative) :
    (definition48ModifiedTransport realization preservesIntegral t density).Nonnegative := by
  intro z
  rw [definition48ModifiedTransport_apply,
    modifiedFlowOperator_eq_tsum]
  exact tsum_nonneg fun input => nonnegative input.1

/-- Exact fiber sums are additive on integrable real sector densities. -/
theorem definition48ModifiedTransport_add
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (preservesIntegral : ModifiedFlowPreservesL1Integral realization)
    (t : ℝ≥0) (first second : Definition48IntegrableSectorDensity d N) :
    definition48ModifiedTransport realization preservesIntegral t
        (definition48DensityAdd first second) =
      definition48DensityAdd
        (definition48ModifiedTransport realization preservesIntegral t first)
        (definition48ModifiedTransport realization preservesIntegral t second) := by
  apply Definition48IntegrableSectorDensity.ext
  intro z
  simp only [definition48ModifiedTransport_apply,
    definition48DensityAdd_apply]
  rw [modifiedFlowOperator_eq_tsum, modifiedFlowOperator_eq_tsum,
    modifiedFlowOperator_eq_tsum]
  exact ((preservesIntegral t first first.integrable).fiberSummable z).tsum_add
    ((preservesIntegral t second second.integrable).fiberSummable z)

/-! ## Supplied dynamics in every layer -/

/-- The Section-4.3 dynamics for one fixed particle-number sector.

The realization and integral-preservation fields are data.  In particular,
this structure is not an existence theorem for E- or T-dynamics. -/
structure Definition48SectorDynamics
    (d N : ℕ) (parameters : Definition48Parameters) where
  extended : ExtendedDynamicsRealization d N parameters.epsilon
  truncation : ∀ ell : Definition48PositiveLayerIndex parameters.L,
    SemanticallyCertifiedDefinition43TruncationContext
      d N parameters.epsilon parameters.tau (parameters.Lambda ell)
        parameters.Gamma
  truncated : ∀ ell : Definition48PositiveLayerIndex parameters.L,
    Definition43TruncatedDynamicsRealization .particleLineCount
      (truncation ell).toDefinition43TruncationContext
  extended_preserves_integral : ModifiedFlowPreservesL1Integral extended
  truncated_preserves_integral :
    ∀ ell : Definition48PositiveLayerIndex parameters.L,
      ModifiedFlowPreservesL1Integral (truncated ell)

namespace Definition48SectorDynamics

/-- The Definition-4.6 domain context for layer `ell`, with
`Lambda = Lambda_ell` and the common E-realization. -/
def domainContext
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L) :
    Definition46Context d N parameters.epsilon parameters.tau
      (parameters.Lambda ell) parameters.Gamma where
  truncation := dynamics.truncation ell
  extendedRealization := dynamics.extended

/-- `S_N^E(tau)` on integrable signed densities. -/
def extendedTransport
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (density : Definition48IntegrableSectorDensity d N) :
    Definition48IntegrableSectorDensity d N :=
  definition48ModifiedTransport dynamics.extended
    dynamics.extended_preserves_integral parameters.tau density

/-- `S_N^ell(tau)` on integrable signed densities. -/
def truncatedTransport
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Definition48IntegrableSectorDensity d N) :
    Definition48IntegrableSectorDensity d N :=
  definition48ModifiedTransport (dynamics.truncated ell)
    (dynamics.truncated_preserves_integral ell) parameters.tau density

/-- `S_N^E(tau)` on a nonnegative extended-real density. -/
def extendedPositiveTransport
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (density : Statistical.ConfigurationDensity d N) :
    Statistical.ConfigurationDensity d N :=
  modifiedFlowOperatorENNReal dynamics.extended parameters.tau density

/-- `S_N^ell(tau)` on a nonnegative extended-real density. -/
def truncatedPositiveTransport
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Statistical.ConfigurationDensity d N) :
    Statistical.ConfigurationDensity d N :=
  modifiedFlowOperatorENNReal (dynamics.truncated ell) parameters.tau density

end Definition48SectorDynamics

/-! ## Ordered products -/

/-- Apply layers `1,...,ell` in increasing temporal order.

The recursive clause is `operator (ell+1) (previous product)`.  Therefore
the factor with the larger layer number is on the left in operator notation. -/
def definition48ApplyOrderedLayersAux
    {L : ℕ} {D : Type*}
    (operator : Definition48PositiveLayerIndex L → D → D) :
    (ell : ℕ) → ell ≤ L → D → D
  | 0, _ => id
  | n + 1, hn => fun input =>
      operator ⟨n + 1, Finset.mem_Icc.mpr
        ⟨Nat.succ_le_succ (Nat.zero_le n), hn⟩⟩
        (definition48ApplyOrderedLayersAux operator n
          ((Nat.le_succ n).trans hn) input)

/-- The ordered product through a member of `[0:L]`. -/
def definition48ApplyOrderedLayers
    {L : ℕ} {D : Type*}
    (operator : Definition48PositiveLayerIndex L → D → D)
    (ell : Definition48LayerIndex L) (input : D) : D :=
  definition48ApplyOrderedLayersAux operator ell.1
    (Nat.le_of_lt_succ ell.isLt) input

@[simp]
theorem definition48ApplyOrderedLayers_zero
    {L : ℕ} {D : Type*}
    (operator : Definition48PositiveLayerIndex L → D → D)
    (input : D) :
    definition48ApplyOrderedLayers operator
      (⟨0, Nat.zero_lt_succ L⟩ : Definition48LayerIndex L) input = input :=
  rfl

/-- The defining recursion, exposing the source's larger-layer-on-the-left
composition convention. -/
theorem definition48ApplyOrderedLayersAux_succ
    {L : ℕ} {D : Type*}
    (operator : Definition48PositiveLayerIndex L → D → D)
    (n : ℕ) (hn : n + 1 ≤ L) (input : D) :
    definition48ApplyOrderedLayersAux operator (n + 1) hn input =
      operator ⟨n + 1, Finset.mem_Icc.mpr
        ⟨Nat.succ_le_succ (Nat.zero_le n), hn⟩⟩
        (definition48ApplyOrderedLayersAux operator n
          ((Nat.le_succ n).trans hn) input) :=
  rfl

/-- Ordinary iteration of one fixed operator, used for `(S_N^E(tau))^k`. -/
def definition48IterateOperator {D : Type*} (operator : D → D) :
    ℕ → D → D
  | 0 => id
  | n + 1 => fun input => operator
      (definition48IterateOperator operator n input)

@[simp]
theorem definition48IterateOperator_zero {D : Type*}
    (operator : D → D) (input : D) :
    definition48IterateOperator operator 0 input = input :=
  rfl

@[simp]
theorem definition48IterateOperator_succ {D : Type*}
    (operator : D → D) (n : ℕ) (input : D) :
    definition48IterateOperator operator (n + 1) input =
      operator (definition48IterateOperator operator n input) :=
  rfl

/-- The same iterate with the first application exposed on the right. -/
theorem definition48IterateOperator_succ_right {D : Type*}
    (operator : D → D) (n : ℕ) (input : D) :
    definition48IterateOperator operator (n + 1) input =
      definition48IterateOperator operator n (operator input) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [definition48IterateOperator_succ]
      exact congrArg operator ih

/-- A finite telescoping identity in the indexing convention used by
equation (4.13). -/
theorem definition48_sum_fin_telescope
    {G : Type*} [AddCommGroup G] (L : ℕ) (f : Fin (L + 1) → G) :
    Finset.univ.sum (fun i : Fin L =>
      f (Fin.castSucc i) - f (Fin.succ i)) =
      f ⟨0, Nat.zero_lt_succ L⟩ - f ⟨L, Nat.lt_succ_self L⟩ := by
  induction L with
  | zero =>
      change 0 = f _ - f _
      rw [show (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) =
        ⟨0, Nat.lt_succ_self 0⟩ by apply Fin.ext; rfl, sub_self]
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      have htail := ih (fun i : Fin (n + 1) => f (Fin.succ i))
      have htail' :
          Finset.univ.sum (fun i : Fin n =>
            f (Fin.castSucc (Fin.succ i)) -
              f (Fin.succ (Fin.succ i))) =
            f (Fin.succ ⟨0, Nat.zero_lt_succ n⟩) -
              f (Fin.succ ⟨n, Nat.lt_succ_self n⟩) := by
        simpa only [Fin.succ_castSucc] using htail
      rw [htail']
      have hfirst : Fin.castSucc (0 : Fin (n + 1)) =
          (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) := by
        apply Fin.ext
        rfl
      have hlast : Fin.succ ⟨n, Nat.lt_succ_self n⟩ =
          (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) := by
        apply Fin.ext
        rfl
      have hmiddle : Fin.succ (0 : Fin (n + 1)) =
          Fin.succ ⟨0, Nat.zero_lt_succ n⟩ := by
        apply Fin.ext
        rfl
      rw [hfirst, hlast, hmiddle]
      abel

/-! ## Initial data and equation (4.14) -/

/-- A nonnegative initial sector density with the exact finiteness and
integrability bridge needed for signed operator algebra. -/
structure Definition48InitialSectorDensity (d N : ℕ) where
  positive : Statistical.ConfigurationDensity d N
  pointwise_finite : ∀ z, positive z ≠ ⊤
  toReal_integrable : Integrable fun z => (positive z).toReal

namespace Definition48InitialSectorDensity

/-- The signed real realization of a finite nonnegative initial density. -/
def signed {d N : ℕ} (initial : Definition48InitialSectorDensity d N) :
    Definition48IntegrableSectorDensity d N where
  toFun := fun z => (initial.positive z).toReal
  integrable := initial.toReal_integrable

theorem signed_nonnegative {d N : ℕ}
    (initial : Definition48InitialSectorDensity d N) :
    initial.signed.Nonnegative :=
  fun _ => ENNReal.toReal_nonneg

end Definition48InitialSectorDensity

/-- Equation (4.14), in its canonical nonnegative form. -/
def definition48TruncatedPositiveSectorDensity
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (ell : Definition48LayerIndex parameters.L) :
    Statistical.ConfigurationDensity d N :=
  definition48ApplyOrderedLayers dynamics.truncatedPositiveTransport ell
    initial.positive

/-- The integrable signed realization of the ordered product in (4.14). -/
def definition48TruncatedSignedSectorDensity
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (ell : Definition48LayerIndex parameters.L) :
    Definition48IntegrableSectorDensity d N :=
  definition48ApplyOrderedLayers dynamics.truncatedTransport ell initial.signed

/-- One more ordered factor is applied on the left, as required after
equation (4.13). -/
theorem definition48TruncatedSignedSectorDensity_succ
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (i : Fin parameters.L) :
    definition48TruncatedSignedSectorDensity dynamics initial
        ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩ =
      dynamics.truncatedTransport (definition48PositiveLayerOfFin i)
        (definition48TruncatedSignedSectorDensity dynamics initial
          (definition48PreviousLayerOfFin i)) := by
  rfl

/-- Every power of E-transport is additive on integrable signed densities. -/
theorem definition48IterateExtendedTransport_add
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (n : ℕ) (first second : Definition48IntegrableSectorDensity d N) :
    definition48IterateOperator dynamics.extendedTransport n
        (definition48DensityAdd first second) =
      definition48DensityAdd
        (definition48IterateOperator dynamics.extendedTransport n first)
        (definition48IterateOperator dynamics.extendedTransport n second) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [definition48IterateOperator_succ]
      rw [ih]
      exact definition48ModifiedTransport_add dynamics.extended
        dynamics.extended_preserves_integral parameters.tau
        (definition48IterateOperator dynamics.extendedTransport n first)
        (definition48IterateOperator dynamics.extendedTransport n second)

/-- Source-facing spelling of equation (4.14).  It is definitional, and the
ordered-product recursion above fixes the noncommutative composition order. -/
theorem definition48_equation414
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (ell : Definition48LayerIndex parameters.L) :
    definition48TruncatedPositiveSectorDensity dynamics initial ell =
      definition48ApplyOrderedLayers dynamics.truncatedPositiveTransport ell
        initial.positive :=
  rfl

/-- Equation (4.15): the final truncated density is the layer-`L` density. -/
def definition48TruncatedPositiveFinalSectorDensity
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N) :
    Statistical.ConfigurationDensity d N :=
  definition48TruncatedPositiveSectorDensity dynamics initial
    parameters.terminalLayer

@[simp]
theorem definition48_equation415
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N) :
    definition48TruncatedPositiveFinalSectorDensity dynamics initial =
      definition48TruncatedPositiveSectorDensity dynamics initial
        parameters.terminalLayer :=
  rfl

/-! ## Equations (4.10)-(4.12) -/

/-- Multiplication by the layer error-domain indicator. -/
def definition48ErrorDomainRestriction
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Boltzmann.Configuration d N → ℝ) :
    Boltzmann.Configuration d N → ℝ :=
  (definition46ErrorDomain (dynamics.domainContext ell)).indicator density

/-- Equation (4.10), on every configuration: `1 = 1_D + 1_E`. -/
theorem definition48_equation410
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (z : Boltzmann.Configuration d N) :
    (1 : ℝ) =
      definition46TruncatedDomainIndicator (dynamics.domainContext ell) z +
        definition46ErrorDomainIndicator (dynamics.domainContext ell) z := by
  rw [definition46ErrorDomainIndicator_eq_one_sub]
  ring

/-- The pointwise density form of (4.10). -/
theorem definition48_domain_partition
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Boltzmann.Configuration d N → ℝ)
    (z : Boltzmann.Configuration d N) :
    definition46TruncatedDomainRestriction (dynamics.domainContext ell)
        density z +
      definition48ErrorDomainRestriction dynamics ell density z = density z := by
  classical
  by_cases h : z ∈ definition46TruncatedDomain (dynamics.domainContext ell)
  · have herror : z ∉ definition46ErrorDomain
        (dynamics.domainContext ell) := by
      simpa [definition46ErrorDomain] using h
    simp [definition46TruncatedDomainRestriction,
      definition48ErrorDomainRestriction, h, herror]
  · have herror : z ∈ definition46ErrorDomain
        (dynamics.domainContext ell) := by
      simpa [definition46ErrorDomain] using h
    simp [definition46TruncatedDomainRestriction,
      definition48ErrorDomainRestriction, h, herror]

/-- Integrability of one error-domain restriction.  This is an analytic
input because measurability of the semantic Definition-4.6 domain has not
been proved. -/
structure Definition48ErrorRestrictionIntegrability
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Definition48IntegrableSectorDensity d N) : Prop where
  integrable : Integrable
    (definition48ErrorDomainRestriction dynamics ell density)

/-- The error-domain restriction as an integrable signed density. -/
def definition48ErrorRestrictedDensity
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Definition48IntegrableSectorDensity d N)
    (analytic : Definition48ErrorRestrictionIntegrability dynamics ell density) :
    Definition48IntegrableSectorDensity d N where
  toFun := definition48ErrorDomainRestriction dynamics ell density
  integrable := analytic.integrable

/-- The complementary truncated-domain restriction is integrable whenever
the full density and its error restriction are integrable. -/
def definition48TruncatedRestrictedDensity
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Definition48IntegrableSectorDensity d N)
    (analytic : Definition48ErrorRestrictionIntegrability dynamics ell density) :
    Definition48IntegrableSectorDensity d N where
  toFun := definition46TruncatedDomainRestriction
    (dynamics.domainContext ell) density
  integrable := by
    have hsub : Integrable (fun z => density z -
        definition48ErrorDomainRestriction dynamics ell density z) :=
      density.integrable.sub analytic.integrable
    apply hsub.congr
    filter_upwards [] with z
    linarith [definition48_domain_partition dynamics ell density z]

/-- Equation (4.12):
`S_(ell,N)^err(tau) = (S_N^E(tau) - S_N^ell(tau)) o 1_(E_N^ell)`.

The result is signed; no nonnegativity field is present. -/
def definition48ErrorTransport
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Definition48IntegrableSectorDensity d N)
    (analytic : Definition48ErrorRestrictionIntegrability dynamics ell density) :
    Definition48IntegrableSectorDensity d N :=
  let restricted := definition48ErrorRestrictedDensity dynamics ell density analytic
  definition48DensitySub (dynamics.extendedTransport restricted)
    (dynamics.truncatedTransport ell restricted)

theorem definition48_equation412
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Definition48IntegrableSectorDensity d N)
    (analytic : Definition48ErrorRestrictionIntegrability dynamics ell density) :
    definition48ErrorTransport dynamics ell density analytic =
      definition48DensitySub
        (dynamics.extendedTransport
          (definition48ErrorRestrictedDensity dynamics ell density analytic))
        (dynamics.truncatedTransport ell
          (definition48ErrorRestrictedDensity dynamics ell density analytic)) :=
  rfl

/-- Equation (4.11) as a claim for one layer.  Error-domain integrability is
an implication premise, so the statement does not silently assert
measurability of `E_N^ell`. -/
def Definition48Equation411Claim
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L) : Prop :=
  ∀ (density : Definition48IntegrableSectorDensity d N)
    (analytic : Definition48ErrorRestrictionIntegrability dynamics ell density),
    dynamics.extendedTransport density =
      definition48DensityAdd (dynamics.truncatedTransport ell density)
        (definition48ErrorTransport dynamics ell density analytic)

/-- Proposition 4.7 implies equation (4.11) for one layer, conditional on
the explicit integrability of the error-domain restriction.

The proof uses the exact fiber-sum additivity above, the partition
`1 = 1_D + 1_E`, and equation (4.7) on the `D`-restricted input. -/
theorem definition48Equation411Claim_of_proposition47
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (comparison : Proposition47Claim
      (dynamics.domainContext ell) (dynamics.truncated ell)) :
    Definition48Equation411Claim dynamics ell := by
  intro density analytic
  let errorRestricted :=
    definition48ErrorRestrictedDensity dynamics ell density analytic
  let truncatedRestricted :=
    definition48TruncatedRestrictedDensity dynamics ell density analytic
  have hpartition :
      definition48DensityAdd truncatedRestricted errorRestricted = density := by
    apply Definition48IntegrableSectorDensity.ext
    intro z
    exact definition48_domain_partition dynamics ell density z
  have hextendedAdd :
      dynamics.extendedTransport
          (definition48DensityAdd truncatedRestricted errorRestricted) =
        definition48DensityAdd
          (dynamics.extendedTransport truncatedRestricted)
          (dynamics.extendedTransport errorRestricted) := by
    exact definition48ModifiedTransport_add dynamics.extended
      dynamics.extended_preserves_integral parameters.tau
      truncatedRestricted errorRestricted
  have htruncatedAdd :
      dynamics.truncatedTransport ell
          (definition48DensityAdd truncatedRestricted errorRestricted) =
        definition48DensityAdd
          (dynamics.truncatedTransport ell truncatedRestricted)
          (dynamics.truncatedTransport ell errorRestricted) := by
    exact definition48ModifiedTransport_add (dynamics.truncated ell)
      (dynamics.truncated_preserves_integral ell) parameters.tau
      truncatedRestricted errorRestricted
  let truncatedWitness := dynamics.truncated_preserves_integral ell
    parameters.tau truncatedRestricted truncatedRestricted.integrable
  let extendedWitness := dynamics.extended_preserves_integral
    parameters.tau truncatedRestricted truncatedRestricted.integrable
  have hrestrictedFunctions := proposition47_equation47
    (dynamics.domainContext ell) (dynamics.truncated ell) comparison
    parameters.tau (by exact ⟨bot_le, le_rfl⟩) density
    truncatedWitness.fiberSummable extendedWitness.fiberSummable
  have hrestricted :
      dynamics.truncatedTransport ell truncatedRestricted =
        dynamics.extendedTransport truncatedRestricted := by
    apply Definition48IntegrableSectorDensity.ext
    intro z
    exact congrFun hrestrictedFunctions z
  calc
    dynamics.extendedTransport density =
        dynamics.extendedTransport
          (definition48DensityAdd truncatedRestricted errorRestricted) := by
      rw [hpartition]
    _ = definition48DensityAdd
          (dynamics.extendedTransport truncatedRestricted)
          (dynamics.extendedTransport errorRestricted) := hextendedAdd
    _ = definition48DensityAdd
          (dynamics.truncatedTransport ell truncatedRestricted)
          (dynamics.extendedTransport errorRestricted) := by
      rw [hrestricted]
    _ = definition48DensityAdd
          (definition48DensityAdd
            (dynamics.truncatedTransport ell truncatedRestricted)
            (dynamics.truncatedTransport ell errorRestricted))
          (definition48DensitySub
            (dynamics.extendedTransport errorRestricted)
            (dynamics.truncatedTransport ell errorRestricted)) := by
      apply Definition48IntegrableSectorDensity.ext
      intro z
      simp only [definition48DensityAdd_apply, definition48DensitySub_apply]
      ring
    _ = definition48DensityAdd
          (dynamics.truncatedTransport ell
            (definition48DensityAdd truncatedRestricted errorRestricted))
          (definition48ErrorTransport dynamics ell density analytic) := by
      rw [htruncatedAdd]
      rfl
    _ = definition48DensityAdd (dynamics.truncatedTransport ell density)
          (definition48ErrorTransport dynamics ell density analytic) := by
      rw [hpartition]

/-! ## Equation (4.9) and the decomposition statements -/

/-- The positive E-transport at an arbitrary time, used in (4.9). -/
def definition48ExtendedPositiveTransportAt
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (t : ℝ≥0) (density : Statistical.ConfigurationDensity d N) :
    Statistical.ConfigurationDensity d N :=
  modifiedFlowOperatorENNReal dynamics.extended t density

/-- Equation (4.9), with `W_N(t_fin) = S_N(t_fin) W_(0,N)` represented by
`originalEvolvedSectorDensity` from the statistical hard-sphere evolution.

The first conjunct is the O/E comparison on the supported initial law.  It
is stated almost everywhere: Proposition 4.5(1) defines the E-dynamics only
up to a Lebesgue null set of initial configurations, and the statistical
hard-sphere evolution supplies `originalEvolvedSectorDensity` only as an
almost-everywhere representative, so the paper's derivation of (4.9) from
Proposition 4.5(2) cannot give more than almost-everywhere equality of the
transported densities.  The second conjunct is the E-semigroup iteration
between the concrete total fiber-sum operators of this formalization.  Both
remain explicit propositions; this definition does not assert
Proposition 4.5(2)-(3).  Deriving it from the existing real-valued
Proposition-4.5 specifications additionally needs the positive/signed
fiber-sum compatibility isolated below; no such bridge is silently assumed
here. -/
def Definition48Equation49
    {d N : ℕ} {parameters : Definition48Parameters} {originalBound : ℝ}
    (dynamics : Definition48SectorDynamics d N parameters)
    (original : OriginalHardSphereFlowCertificate
      d N parameters.epsilon originalBound)
    (initial : Definition48InitialSectorDensity d N) : Prop :=
  Statistical.originalEvolvedSectorDensity original parameters.finalTime
        initial.positive =ᵐ[volume]
      definition48ExtendedPositiveTransportAt dynamics parameters.finalTime
        initial.positive ∧
    definition48ExtendedPositiveTransportAt dynamics parameters.finalTime
        initial.positive =
      definition48IterateOperator dynamics.extendedPositiveTransport
        parameters.L initial.positive

/-- Everywhere equality of the transported densities is strictly stronger
than the almost-everywhere comparison that equation (4.9) requires. -/
theorem definition48Equation49_of_eq
    {d N : ℕ} {parameters : Definition48Parameters} {originalBound : ℝ}
    {dynamics : Definition48SectorDynamics d N parameters}
    {original : OriginalHardSphereFlowCertificate
      d N parameters.epsilon originalBound}
    {initial : Definition48InitialSectorDensity d N}
    (hcompare :
      Statistical.originalEvolvedSectorDensity original parameters.finalTime
          initial.positive =
        definition48ExtendedPositiveTransportAt dynamics
          parameters.finalTime initial.positive)
    (hiterate :
      definition48ExtendedPositiveTransportAt dynamics parameters.finalTime
          initial.positive =
        definition48IterateOperator dynamics.extendedPositiveTransport
          parameters.L initial.positive) :
    Definition48Equation49 dynamics original initial :=
  ⟨Filter.EventuallyEq.of_eq hcompare, hiterate⟩

/-- The raw telescoping remainder in the first equality of (4.13). -/
def definition48TelescopingRemainder
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N) :
    Definition48IntegrableSectorDensity d N := by
  let term : Fin parameters.L → Definition48IntegrableSectorDensity d N :=
    fun i => definition48DensitySub
      (definition48IterateOperator dynamics.extendedTransport
        (parameters.L - i.1)
        (definition48TruncatedSignedSectorDensity dynamics initial
          (definition48PreviousLayerOfFin i)))
      (definition48IterateOperator dynamics.extendedTransport
        (parameters.L - (i.1 + 1))
        (definition48TruncatedSignedSectorDensity dynamics initial
          ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩))
  exact
    { toFun := fun z => ∑ i : Fin parameters.L, term i z
      integrable := integrable_finsetSum Finset.univ fun i _ =>
        (term i).integrable }

/-- The first line of equation (4.13), before replacing each telescoping
difference by the layer error operator. -/
def Definition48Equation413Telescoping
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N) : Prop :=
  definition48IterateOperator dynamics.extendedTransport parameters.L
      initial.signed =
    definition48DensityAdd
      (definition48TruncatedSignedSectorDensity dynamics initial
        parameters.terminalLayer)
      (definition48TelescopingRemainder dynamics initial)

/-- The first line of (4.13) is a finite telescoping identity and requires
no dynamical comparison theorem. -/
theorem definition48Equation413Telescoping_proved
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N) :
    Definition48Equation413Telescoping dynamics initial := by
  apply Definition48IntegrableSectorDensity.ext
  intro z
  let sequence : Definition48LayerIndex parameters.L → ℝ := fun layer =>
    definition48IterateOperator dynamics.extendedTransport
      (parameters.L - layer.1)
      (definition48TruncatedSignedSectorDensity dynamics initial layer) z
  have htelescope := definition48_sum_fin_telescope parameters.L sequence
  have hzero : sequence ⟨0, Nat.zero_lt_succ parameters.L⟩ =
      definition48IterateOperator dynamics.extendedTransport parameters.L
        initial.signed z := by
    rfl
  have hterminal :
      sequence parameters.terminalLayer =
        definition48TruncatedSignedSectorDensity dynamics initial
          parameters.terminalLayer z := by
    simp [sequence, Definition48Parameters.terminalLayer]
  have hterminal' :
      sequence ⟨parameters.L, Nat.lt_succ_self parameters.L⟩ =
        definition48TruncatedSignedSectorDensity dynamics initial
          parameters.terminalLayer z := by
    simpa [Definition48Parameters.terminalLayer] using hterminal
  have hremainder :
      definition48TelescopingRemainder dynamics initial z =
        Finset.univ.sum (fun i : Fin parameters.L =>
          sequence (Fin.castSucc i) - sequence (Fin.succ i)) := by
    rfl
  change
    definition48IterateOperator dynamics.extendedTransport parameters.L
        initial.signed z =
      definition48TruncatedSignedSectorDensity dynamics initial
          parameters.terminalLayer z +
        definition48TelescopingRemainder dynamics initial z
  rw [hremainder, htelescope, hzero, hterminal']
  ring

/-- The external compatibility between the nonnegative fiber sums and their
integrable signed realizations.  It is kept separate from the hypotheses
needed for the algebraic decomposition (4.13). -/
structure Definition48PositiveSignedCompatibility
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N) : Prop where
  truncated_pointwise : ∀ (ell : Definition48LayerIndex parameters.L)
    (z : Boltzmann.Configuration d N),
    definition48TruncatedPositiveSectorDensity dynamics initial ell z ≠ ⊤ ∧
      definition48TruncatedSignedSectorDensity dynamics initial ell z =
        (definition48TruncatedPositiveSectorDensity dynamics initial ell z).toReal
  extended_pointwise : ∀ (n : ℕ), n ≤ parameters.L →
    ∀ z : Boltzmann.Configuration d N,
      definition48IterateOperator dynamics.extendedPositiveTransport n
          initial.positive z ≠ ⊤ ∧
        definition48IterateOperator dynamics.extendedTransport n
            initial.signed z =
          (definition48IterateOperator dynamics.extendedPositiveTransport n
            initial.positive z).toReal

/-- The exact analytic and Proposition-4.7 inputs used to form every term in
the second line of (4.13) and in (4.16). -/
structure Definition48DecompositionBoundary
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N) : Prop where
  comparison : ∀ ell : Definition48PositiveLayerIndex parameters.L,
    Proposition47Claim (dynamics.domainContext ell) (dynamics.truncated ell)
  errorRestriction : ∀ i : Fin parameters.L,
    Definition48ErrorRestrictionIntegrability dynamics
      (definition48PositiveLayerOfFin i)
      (definition48TruncatedSignedSectorDensity dynamics initial
        (definition48PreviousLayerOfFin i))

/-- The compatibility boundary makes every signed realization of
`W_tilde_N` nonnegative.  There is intentionally no analogous theorem for
`W_N^err`. -/
theorem Definition48PositiveSignedCompatibility.truncatedSigned_nonnegative
    {d N : ℕ} {parameters : Definition48Parameters}
    {dynamics : Definition48SectorDynamics d N parameters}
    {initial : Definition48InitialSectorDensity d N}
    (compatibility : Definition48PositiveSignedCompatibility dynamics initial)
    (ell : Definition48LayerIndex parameters.L) :
    (definition48TruncatedSignedSectorDensity dynamics initial ell).Nonnegative := by
  intro z
  rw [(compatibility.truncated_pointwise ell z).2]
  exact ENNReal.toReal_nonneg

/-- The same compatibility input rules out an infinite value in every
truncated sector before conversion to a signed real density. -/
theorem Definition48PositiveSignedCompatibility.truncatedPositive_ne_top
    {d N : ℕ} {parameters : Definition48Parameters}
    {dynamics : Definition48SectorDynamics d N parameters}
    {initial : Definition48InitialSectorDensity d N}
    (compatibility : Definition48PositiveSignedCompatibility dynamics initial)
    (ell : Definition48LayerIndex parameters.L)
    (z : Boltzmann.Configuration d N) :
    definition48TruncatedPositiveSectorDensity dynamics initial ell z ≠ ⊤ :=
  (compatibility.truncated_pointwise ell z).1

/-- The signed E-iterate is likewise nonnegative wherever the compatibility
boundary identifies it with the nonnegative fiber sum. -/
theorem Definition48PositiveSignedCompatibility.extendedSigned_nonnegative
    {d N : ℕ} {parameters : Definition48Parameters}
    {dynamics : Definition48SectorDynamics d N parameters}
    {initial : Definition48InitialSectorDensity d N}
    (compatibility : Definition48PositiveSignedCompatibility dynamics initial)
    (n : ℕ) (hn : n ≤ parameters.L) :
    (definition48IterateOperator dynamics.extendedTransport n
      initial.signed).Nonnegative := by
  intro z
  rw [(compatibility.extended_pointwise n hn z).2]
  exact ENNReal.toReal_nonneg

/-- The `ell`th signed summand in (4.16), indexed by `i = ell-1`. -/
def definition48ErrorSectorSummand
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (boundary : Definition48DecompositionBoundary dynamics initial)
    (i : Fin parameters.L) : Definition48IntegrableSectorDensity d N :=
  definition48IterateOperator dynamics.extendedTransport
    (parameters.L - (i.1 + 1))
    (definition48ErrorTransport dynamics (definition48PositiveLayerOfFin i)
      (definition48TruncatedSignedSectorDensity dynamics initial
        (definition48PreviousLayerOfFin i))
      (boundary.errorRestriction i))

/-- Equation (4.11) identifies each adjacent telescoping difference in
(4.13) with the corresponding propagated error-operator term. -/
theorem definition48TelescopingTerm_eq_errorSectorSummand
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (boundary : Definition48DecompositionBoundary dynamics initial)
    (i : Fin parameters.L) :
    definition48DensitySub
        (definition48IterateOperator dynamics.extendedTransport
          (parameters.L - i.1)
          (definition48TruncatedSignedSectorDensity dynamics initial
            (definition48PreviousLayerOfFin i)))
        (definition48IterateOperator dynamics.extendedTransport
          (parameters.L - (i.1 + 1))
          (definition48TruncatedSignedSectorDensity dynamics initial
            ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩)) =
      definition48ErrorSectorSummand dynamics initial boundary i := by
  let layer := definition48PositiveLayerOfFin i
  let previous := definition48PreviousLayerOfFin i
  let density :=
    definition48TruncatedSignedSectorDensity dynamics initial previous
  let errorAnalytic := boundary.errorRestriction i
  let errorDensity :=
    definition48ErrorTransport dynamics layer density errorAnalytic
  let k := parameters.L - (i.1 + 1)
  have hexponent : parameters.L - i.1 = k + 1 := by
    dsimp only [k]
    omega
  have h411 : dynamics.extendedTransport density =
      definition48DensityAdd (dynamics.truncatedTransport layer density)
        errorDensity :=
    definition48Equation411Claim_of_proposition47 dynamics layer
      (boundary.comparison layer) density errorAnalytic
  have hnext :
      definition48TruncatedSignedSectorDensity dynamics initial
          ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩ =
        dynamics.truncatedTransport layer density := by
    exact definition48TruncatedSignedSectorDensity_succ dynamics initial i
  change definition48DensitySub
      (definition48IterateOperator dynamics.extendedTransport
        (parameters.L - i.1) density)
      (definition48IterateOperator dynamics.extendedTransport k
        (definition48TruncatedSignedSectorDensity dynamics initial
          ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩)) =
    definition48IterateOperator dynamics.extendedTransport k errorDensity
  rw [hexponent,
    definition48IterateOperator_succ_right,
    h411,
    definition48IterateExtendedTransport_add,
    hnext]
  apply Definition48IntegrableSectorDensity.ext
  intro z
  simp only [definition48DensitySub_apply, definition48DensityAdd_apply]
  ring

/-- Equation (4.16), the signed error sector density at `t_fin`. -/
def definition48ErrorSectorDensity
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (boundary : Definition48DecompositionBoundary dynamics initial) :
    Definition48IntegrableSectorDensity d N where
  toFun := fun z => ∑ i : Fin parameters.L,
    definition48ErrorSectorSummand dynamics initial boundary i z
  integrable := integrable_finsetSum Finset.univ fun i _ =>
    (definition48ErrorSectorSummand dynamics initial boundary i).integrable

theorem definition48_equation416
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (boundary : Definition48DecompositionBoundary dynamics initial)
    (z : Boltzmann.Configuration d N) :
    definition48ErrorSectorDensity dynamics initial boundary z =
      ∑ i : Fin parameters.L,
        definition48ErrorSectorSummand dynamics initial boundary i z :=
  rfl

/-- The two sums printed in equation (4.13) agree term by term. -/
theorem definition48TelescopingRemainder_eq_errorSectorDensity
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (boundary : Definition48DecompositionBoundary dynamics initial) :
    definition48TelescopingRemainder dynamics initial =
      definition48ErrorSectorDensity dynamics initial boundary := by
  apply Definition48IntegrableSectorDensity.ext
  intro z
  change
    (∑ i : Fin parameters.L,
      definition48DensitySub
        (definition48IterateOperator dynamics.extendedTransport
          (parameters.L - i.1)
          (definition48TruncatedSignedSectorDensity dynamics initial
            (definition48PreviousLayerOfFin i)))
        (definition48IterateOperator dynamics.extendedTransport
          (parameters.L - (i.1 + 1))
          (definition48TruncatedSignedSectorDensity dynamics initial
            ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩)) z) =
      ∑ i : Fin parameters.L,
        definition48ErrorSectorSummand dynamics initial boundary i z
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun density : Definition48IntegrableSectorDensity d N =>
    density z)
    (definition48TelescopingTerm_eq_errorSectorSummand
      dynamics initial boundary i)

/-- The final equality in (4.13): E-evolution equals the ordered truncated
evolution plus (4.16).  It is a named proposition, not an asserted semigroup
or Proposition-4.7 theorem. -/
def Definition48Equation413
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (boundary : Definition48DecompositionBoundary dynamics initial) : Prop :=
  definition48IterateOperator dynamics.extendedTransport parameters.L
      initial.signed =
    definition48DensityAdd
      (definition48TruncatedSignedSectorDensity dynamics initial
        parameters.terminalLayer)
      (definition48ErrorSectorDensity dynamics initial boundary)

/-- Equation (4.13) follows from the proved telescoping identity and the
conditional equation-(4.11) comparison stored in `boundary`. -/
theorem definition48Equation413_proved
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (boundary : Definition48DecompositionBoundary dynamics initial) :
    Definition48Equation413 dynamics initial boundary := by
  unfold Definition48Equation413
  rw [← definition48TelescopingRemainder_eq_errorSectorDensity
    dynamics initial boundary]
  exact definition48Equation413Telescoping_proved dynamics initial

/-! ## Definition 4.8, equations (4.17)-(4.18) -/

/-- Grand-canonical Section-4.3 data: a realization and initial density in
every particle-number sector. -/
structure Definition48GrandCanonicalDynamics
    (d : ℕ) (parameters : Definition48Parameters) where
  sector : ∀ N : ℕ, Definition48SectorDynamics d N parameters
  initial : ∀ N : ℕ, Definition48InitialSectorDensity d N
  initialOneParticleDensity : Statistical.OneParticleProbabilityDensity d
  initial_eq_equation17 : ∀ N : ℕ,
    (initial N).positive = Statistical.initialSectorDensity
      parameters.epsilon initialOneParticleDensity

/-- The equation-(1.7) field gives exactly the support premise used before
equation (4.9). -/
theorem Definition48GrandCanonicalDynamics.initial_supportedOnNonoverlap
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters) (N : ℕ) :
    Statistical.SupportedOnNonoverlap parameters.epsilon
      (data.initial N).positive := by
  rw [data.initial_eq_equation17 N]
  exact Statistical.supportedOnNonoverlap_initialSectorDensity
    parameters.epsilon data.initialOneParticleDensity

/-- Equation (4.9) in every sector, using the original-flow certificates
from the statistical hard-sphere evolution.  The regularity input and the
equation itself remain explicit propositions. -/
def Definition48GrandCanonicalEquation49
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (original : OriginalHardSphereRegularityInput)
    (dimension_at_least_two : 2 ≤ d) : Prop :=
  ∀ N : ℕ,
    Definition48Equation49 (data.sector N)
      (original.sectorCertificate d N parameters.epsilon
        dimension_at_least_two parameters.epsilon_positive)
      (data.initial N)

/-- Grand-canonical comparison and error-restriction input in every sector. -/
structure Definition48GrandCanonicalDecompositionBoundary
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters) : Prop where
  sectorBoundary : ∀ N : ℕ,
    Definition48DecompositionBoundary (data.sector N) (data.initial N)

/-- The nonnegative/signed realization bridge in every grand-canonical
sector.  This is independent of Proposition 4.7 and the telescoping proof. -/
structure Definition48GrandCanonicalPositiveSignedCompatibility
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters) : Prop where
  sectorCompatibility : ∀ N : ℕ,
    Definition48PositiveSignedCompatibility (data.sector N) (data.initial N)

/-- The existing correlation rescaling is exactly the source exponent
`s * (d-1)`; its implementation uses the commuted natural-number product. -/
theorem definition48_correlationRescaling_source_order
    (d : ℕ) (epsilon : ℝ) (s : ℕ) :
    Statistical.correlationRescaling d epsilon s =
      ENNReal.ofReal epsilon ^ (s * (d - 1)) := by
  simp [Statistical.correlationRescaling, Nat.mul_comm]

/-- For positive diameter, the signed and nonnegative correlation
rescalings agree exactly after `ENNReal.toReal`. -/
theorem definition48_correlationRescaling_toReal
    {d s : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (Statistical.correlationRescaling d epsilon s).toReal =
      epsilon ^ (s * (d - 1)) := by
  rw [definition48_correlationRescaling_source_order]
  simp [ENNReal.toReal_ofReal, le_of_lt hepsilon]

/-- The positive `n`th tail integral in equation (4.17). -/
def definition48TruncatedCorrelationTailIntegral
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ zTail : Boltzmann.Configuration d n,
    definition48TruncatedPositiveSectorDensity (data.sector (s + n))
      (data.initial (s + n)) ell
      (Statistical.appendConfiguration z zTail) ∂volume

/-- The exact positive factorial summand in equation (4.17). -/
def definition48TruncatedCorrelationSummand
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ≥0∞ :=
  Statistical.inverseFactorial n *
    definition48TruncatedCorrelationTailIntegral data ell s z n

/-- Equation (4.17), the nonnegative extended-real truncated correlation.

The separate finiteness boundary below is required before this value is read
as an ordinary real number. -/
def definition48TruncatedCorrelationENNReal
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) : ℝ≥0∞ :=
  Statistical.correlationRescaling d parameters.epsilon s *
    ∑' n : ℕ, definition48TruncatedCorrelationSummand data ell s z n

theorem definition48_equation417
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) :
    definition48TruncatedCorrelationENNReal data ell s z =
      ENNReal.ofReal parameters.epsilon ^ (s * (d - 1)) *
        ∑' n : ℕ, Statistical.inverseFactorial n *
          ∫⁻ zTail : Boltzmann.Configuration d n,
            definition48TruncatedPositiveSectorDensity
              (data.sector (s + n)) (data.initial (s + n)) ell
              (Statistical.appendConfiguration z zTail) ∂volume := by
  change Statistical.correlationRescaling d parameters.epsilon s * _ = _
  rw [definition48_correlationRescaling_source_order]
  rfl

/-- The signed `n`th tail integral used in equation (4.18). -/
def definition48ErrorCorrelationTailIntegral
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (s : ℕ) (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  ∫ zTail : Boltzmann.Configuration d n,
    definition48ErrorSectorDensity (data.sector (s + n))
      (data.initial (s + n)) (boundary.sectorBoundary (s + n))
      (Statistical.appendConfiguration z zTail) ∂volume

/-- The real coefficient `1/n!` used for the signed series in (4.18). -/
def definition48InverseFactorialReal (n : ℕ) : ℝ :=
  (Statistical.inverseFactorial n).toReal

/-- The signed coefficient is literally the real reciprocal `1/n!`. -/
theorem definition48InverseFactorialReal_eq (n : ℕ) :
    definition48InverseFactorialReal n = ((n.factorial : ℝ)⁻¹) := by
  simp [definition48InverseFactorialReal, Statistical.inverseFactorial]

/-- The signed `n`th factorial summand in equation (4.18). -/
def definition48ErrorCorrelationSummand
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (s : ℕ) (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  definition48InverseFactorialReal n *
    definition48ErrorCorrelationTailIntegral data boundary s z n

/-- The analytic boundary for Definition 4.8.

The positive correlation needs only finiteness to have an ordinary real
realization.  The signed error correlation additionally needs every tail
slice to be Bochner integrable and its factorial series to be summable. -/
structure Definition48CorrelationAnalyticBoundary
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data) : Prop where
  truncated_finite : ∀ (ell : Definition48LayerIndex parameters.L)
    (s : ℕ) (z : Boltzmann.Configuration d s),
    definition48TruncatedCorrelationENNReal data ell s z ≠ ⊤
  error_tail_integrable : ∀ (s : ℕ)
    (z : Boltzmann.Configuration d s) (n : ℕ),
    Integrable fun zTail : Boltzmann.Configuration d n =>
      definition48ErrorSectorDensity (data.sector (s + n))
        (data.initial (s + n)) (boundary.sectorBoundary (s + n))
        (Statistical.appendConfiguration z zTail)
  error_series_summable : ∀ (s : ℕ)
    (z : Boltzmann.Configuration d s),
    Summable fun n : ℕ =>
      definition48ErrorCorrelationSummand data boundary s z n

/-- The positive series in (4.17) is finite under the supplied analytic
boundary, so its real realization below cannot use `top.toReal = 0`. -/
theorem Definition48CorrelationAnalyticBoundary.truncated_ne_top
    {d : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {boundary : Definition48GrandCanonicalDecompositionBoundary data}
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) :
    definition48TruncatedCorrelationENNReal data ell s z ≠ ⊤ :=
  analytic.truncated_finite ell s z

/-- Every displayed Bochner tail integral in (4.18) is genuine under the
supplied analytic boundary. -/
theorem Definition48CorrelationAnalyticBoundary.errorTailIntegrable
    {d : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {boundary : Definition48GrandCanonicalDecompositionBoundary data}
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (s : ℕ) (z : Boltzmann.Configuration d s) (n : ℕ) :
    Integrable fun zTail : Boltzmann.Configuration d n =>
      definition48ErrorSectorDensity (data.sector (s + n))
        (data.initial (s + n)) (boundary.sectorBoundary (s + n))
        (Statistical.appendConfiguration z zTail) :=
  analytic.error_tail_integrable s z n

/-- The real factorial series in (4.18) has the displayed sum, rather than
Lean's nonsummable-series fallback. -/
theorem Definition48CorrelationAnalyticBoundary.errorSeriesHasSum
    {d : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {boundary : Definition48GrandCanonicalDecompositionBoundary data}
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (s : ℕ) (z : Boltzmann.Configuration d s) :
    HasSum (fun n : ℕ =>
      definition48ErrorCorrelationSummand data boundary s z n)
      (∑' n : ℕ,
        definition48ErrorCorrelationSummand data boundary s z n) :=
  (analytic.error_series_summable s z).hasSum

/-- The ordinary real realization of the nonnegative truncated correlation
in (4.17), defined only with an explicit finiteness witness. -/
def definition48TruncatedCorrelation
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (_analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) : ℝ :=
  (definition48TruncatedCorrelationENNReal data ell s z).toReal

theorem definition48TruncatedCorrelation_nonnegative
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) :
    0 ≤ definition48TruncatedCorrelation data boundary analytic ell s z :=
  ENNReal.toReal_nonneg

/-- Equation (4.18), the signed error correlation at `t_fin`.

Unlike (4.17), this is a real `tsum` and therefore takes the explicit
summability witness as an argument.  No sign condition is imposed. -/
def definition48ErrorCorrelation
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (_analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (s : ℕ) (z : Boltzmann.Configuration d s) : ℝ :=
  parameters.epsilon ^ (s * (d - 1)) *
    ∑' n : ℕ, definition48ErrorCorrelationSummand data boundary s z n

theorem definition48_equation418
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (s : ℕ) (z : Boltzmann.Configuration d s) :
    definition48ErrorCorrelation data boundary analytic s z =
      parameters.epsilon ^ (s * (d - 1)) *
        ∑' n : ℕ, definition48InverseFactorialReal n *
          ∫ zTail : Boltzmann.Configuration d n,
            definition48ErrorSectorDensity (data.sector (s + n))
              (data.initial (s + n)) (boundary.sectorBoundary (s + n))
              (Statistical.appendConfiguration z zTail) ∂volume :=
  rfl

end

end Boltzmann.HardSphere
