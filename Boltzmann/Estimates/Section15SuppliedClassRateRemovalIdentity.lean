module

public import Boltzmann.Estimates.Section15SuppliedClassRateRemovalInput

/-!
# Section 15: the page-178 removal identity at a regular qualified input

Locked source: arXiv:2408.07818v3, printed page 178 (proof of Proposition 6.3
assuming Proposition 15.1): "Suppose a particle line `p ∈ r(M_ℓ) = [s]` is an
empty end in `M` and `p ∉ r(M_{ℓ−1})`; then it can be removed". Every removed
line contributes one factor `‖f^A((ℓ − 1)τ)‖_{L¹}`.

`rootScaled_removal_identity`: for a regular qualified input of `M`, the
root-scaled normalized whole integral of its qualified PLUS magnitude on the
canonical source measure of `M` EQUALS `‖f^A((ℓ − 1)τ)‖_{L¹}^{|J(M)|}` times the
root-scaled normalized whole integral of the qualified PLUS magnitude of
`removalInput` on the canonical source measure of `M° = removal M`:

`ε^{s(d−1)} · ε^{a(M)} ∫ PLUS(M) = ‖f^A((ℓ−1)τ)‖_{L¹}^{|J|} · ε^{s°(d−1)} · ε^{a(M°)} ∫ PLUS(M°)`.

The proof splits the canonical source along the complete components into the
kept block `M°` and the complementary block of `J(M)` (two-block
factorization), factors the PLUS magnitude pointwise
(`originalPlusQ_eq_removal_mul`), integrates the atom-free block as one
free-transported `L¹` norm per removed line, and pays its epsilon factor
`ε^{−(d−1)|J|}` with the root scale (`s = s° + |J|`).

Nonclaims: no estimate is made; only `0 < ε` is used (the input supplies
fullness, `ℓ_lo ≥ 1` and `d ≥ 2`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateRemoval

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open ActualNativeFreeSpine ComponentRestrictionConstruction
open Section15QuantitativeTreeRemoval Section15QuantitativeCount
open Section15SuppliedClassRateBlocks Proposition97Qualified
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ## Measurability of the qualified PLUS magnitude -/

theorem measurable_relaxedFactor (convention : InitialLinkBoundaryConvention) (d : ℕ)
    (epsilon : ℝ) :
    Measurable (Section10.initialLinkRelaxedFactor convention d epsilon) := by
  unfold Section10.initialLinkRelaxedFactor
  apply Measurable.ite measurableSet_Iio measurable_const
  apply Measurable.ite measurableSet_Ioi measurable_const
  cases convention <;> exact measurable_const

section Measurability

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

theorem measurable_qualifiedLinkValue (input : QualifiedSourceInput source family d epsilon) :
    Measurable input.linkValue := by
  cases family with
  | regular =>
      unfold QualifiedSourceInput.linkValue
      exact Finset.measurable_prod _ fun link _ =>
        (measurable_relaxedFactor _ d epsilon).comp
          (measurable_initialLinkDistance source.molecule.wellFormed input.labels link)
  | error => exact input.initialLinks.measurable_value

theorem measurable_qualifiedBottomWeight (input : QualifiedSourceInput source family d epsilon) :
    Measurable input.bottomWeight := by
  unfold QualifiedSourceInput.bottomWeight
  refine ((measurable_qualifiedLinkValue input).comp
    (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      source.molecule.wellFormed.lineEndWellFormed input.labels d).measurable).mul ?_
  refine Finset.measurable_prod _ fun endEdge _ => ?_
  have phase : Measurable (fun bottom : Definition73BottomEndPhaseConfiguration d
      source.molecule.data.incidence =>
      ((bottom endEdge).1 + (definition73BottomEndStartTime input.lowest input.tau endEdge : ℝ) •
          (bottom endEdge).2, (bottom endEdge).2)) := by
    have point := measurable_pi_apply (X := fun _ : source.molecule.data.incidence.BottomEnd =>
      PhasePoint d) endEdge
    exact (point.fst.add (point.snd.const_smul
      (definition73BottomEndStartTime input.lowest input.tau endEdge : ℝ))).prodMk point.snd
  exact ((input.fA.measurable_phase _).comp phase).abs

/-- The qualified PLUS magnitude is measurable. -/
theorem measurable_qualifiedOriginalPlusQ (input : QualifiedSourceInput source family d epsilon) :
    Measurable input.originalPlusQ := by
  unfold QualifiedSourceInput.originalPlusQ
  refine measurable_const.mul (Measurable.ite ?_ ?_ measurable_const)
  · exact (measurableSet_definition73RealAssociatedTimeDomain _ input.tau).preimage measurable_snd
  · exact (measurable_qualifiedBottomWeight input).comp
      ((measurable_definition73BottomEndPhaseRestriction).comp
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).measurable.fst))

end Measurability

/-! ## The two block tests -/

section Tests

variable {d : ℕ}

/-- The kept-block test: the qualified PLUS magnitude of `M°` on its all-edge states. -/
def keptTest {source : InitialGainMolecule} {epsilon : ℝ}
    (input : QualifiedSourceInput source .regular d epsilon) :
    Definition73AllEdgeRealAssociatedVariables d (removal source).molecule.data.incidence → ℝ≥0∞ :=
  fun y => ENNReal.ofReal ((removalInput input).originalPlusQ
    ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (removalInput input).full).symm y))

/-- The isolated-block test: one free-transported `|f^A(t)|` per bottom end. -/
def isolatedTest (fA : ApproximateOneParticleDensity d) (t : ℝ≥0) (P : MoleculeData) :
    Definition73AllEdgeRealAssociatedVariables d P.incidence → ℝ≥0∞ :=
  fun w => ∏ e, ENNReal.ofReal |fA t (Kinetic.freeTransport (t : ℝ)
    (definition73BottomEndPhaseRestriction w.1 e))|

theorem measurable_isolatedFactor (fA : ApproximateOneParticleDensity d) (t : ℝ≥0) :
    Measurable fun z : PhasePoint d => ENNReal.ofReal |fA t (Kinetic.freeTransport (t : ℝ) z)| :=
  ENNReal.measurable_ofReal.comp
    (((fA.measurable_phase t).comp (Kinetic.measurable_freeTransport (t : ℝ))).abs)

theorem measurable_keptTest {source : InitialGainMolecule} {epsilon : ℝ}
    (input : QualifiedSourceInput source .regular d epsilon) : Measurable (keptTest input) :=
  ENNReal.measurable_ofReal.comp ((measurable_qualifiedOriginalPlusQ (removalInput input)).comp
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (removalInput input).full).symm.measurable)

theorem measurable_isolatedTest (fA : ApproximateOneParticleDensity d) (t : ℝ≥0)
    (P : MoleculeData) : Measurable (isolatedTest fA t P) := by
  unfold isolatedTest
  exact Finset.measurable_prod _ fun e _ =>
    (measurable_isolatedFactor fA t).comp ((measurable_pi_apply e.1).comp measurable_fst)

/-- The free-transported `L¹` norm is the `L¹` norm (free transport preserves volume). -/
theorem lintegral_isolatedFactor (fA : ApproximateOneParticleDensity d) (t : ℝ≥0) :
    ∫⁻ z : PhasePoint d, ENNReal.ofReal |fA t (Kinetic.freeTransport (t : ℝ) z)| =
      layerLOneNorm fA t :=
  (Kinetic.measurePreserving_freeTransport (t : ℝ)).lintegral_comp
    (ENNReal.measurable_ofReal.comp (fA.measurable_phase t).abs)

/-- The atom-free block of `J(M)` integrates to `‖f^A(t)‖_{L¹}^{|J(M)|}`. -/
theorem isolatedTest_lintegral (source : InitialGainMolecule) {epsilon : ℝ}
    (fA : ApproximateOneParticleDensity d) (t : ℝ≥0)
    (T : Finset source.molecule.data.incidence.MoleculeComponent)
    (hT : ∀ c, c ∈ T ↔ c ∉ keptComponents source) :
    ∫⁻ w, isolatedTest fA t (componentRestrictionData source.molecule.data
          source.molecule.wellFormed T) w
        ∂actualSource (componentRestrictionData source.molecule.data source.molecule.wellFormed T)
          (canonicalRestrictionWellFormed source.molecule.wellFormed T) d epsilon =
      layerLOneNorm fA t ^ (isoLines source).card := by
  calc
    _ = ∏ _e : (componentRestrictionData source.molecule.data source.molecule.wellFormed
          T).incidence.BottomEnd,
          ∫⁻ z : PhasePoint d, ENNReal.ofReal |fA t (Kinetic.freeTransport (t : ℝ) z)| :=
      lintegral_actualSource_of_isEmpty_atom' _ _ (compl_isEmpty_atom source T hT) d epsilon
        (fun _ z => ENNReal.ofReal |fA t (Kinetic.freeTransport (t : ℝ) z)|)
        (fun _ => measurable_isolatedFactor fA t)
    _ = ∏ _e : (componentRestrictionData source.molecule.data source.molecule.wellFormed
          T).incidence.BottomEnd, layerLOneNorm fA t :=
      Finset.prod_congr rfl fun _ _ => lintegral_isolatedFactor fA t
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, compl_card_bottomEnd source T hT]

end Tests

/-! ## The epsilon bookkeeping -/

/-- `ε^{(s° + |J|) k} · ε^{−k |J|} = ε^{s° k}`. -/
theorem rootScale_mul_isolatedFactor {epsilon : ℝ} (positive : 0 < epsilon)
    (kept isolated k : ℕ) :
    epsilon ^ ((kept + isolated) * k) * epsilon ^ (-(k : ℤ) * (isolated : ℤ)) =
      epsilon ^ (kept * k) := by
  have nonzero : epsilon ^ (isolated * k) ≠ 0 := pow_ne_zero _ positive.ne'
  rw [show -(k : ℤ) * (isolated : ℤ) = -((isolated * k : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, add_mul, pow_add, mul_assoc, mul_inv_cancel₀ nonzero, mul_one]

/-- The epsilon factor of the atom-free block of `J(M)` is `ε^{−(d−1)|J(M)|}`. -/
theorem compl_associatedEpsilonFactor (source : InitialGainMolecule) (d : ℕ) (epsilon : ℝ)
    (full : source.molecule.data.IsFull)
    (T : Finset source.molecule.data.incidence.MoleculeComponent)
    (hT : ∀ c, c ∈ T ↔ c ∉ keptComponents source) :
    definition73AssociatedEpsilonFactor d
        (componentRestrictionData source.molecule.data source.molecule.wellFormed T).incidence
        epsilon =
      epsilon ^ (-((d - 1 : ℕ) : ℤ) * ((isoLines source).card : ℤ)) := by
  unfold definition73AssociatedEpsilonFactor
  rw [definition73AssociatedEpsilonExponent_eq_particleLines_of_full d _
    (canonicalRestrictionWellFormed source.molecule.wellFormed T) (compl_isFull source T full),
    RawIncidence.particleLineNumber_eq_lineCount, compl_lineCount source T hT]

/-! ## The removal identity -/

/-- **The page-178 removal identity at a regular qualified input.** The
root-scaled normalized whole integral of the qualified PLUS magnitude of `M` on
its canonical source measure equals `‖f^A((ℓ − 1)τ)‖_{L¹}^{|J(M)|}` times the
root-scaled normalized whole integral of the qualified PLUS magnitude of
`removalInput input` on the canonical source measure of `M°`. -/
theorem rootScaled_removal_identity (source : InitialGainMolecule) {d : ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon)
    (input : Proposition97Qualified.QualifiedSourceInput source .regular d epsilon) :
    ENNReal.ofReal (epsilon ^ (Proposition97Blueprint.rootCard source * (d - 1))) *
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence epsilon) *
        ∫⁻ raw, ENNReal.ofReal (input.originalPlusQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
          ∂ActualNativeFreeSpine.actualSource source.molecule.data source.molecule.wellFormed d epsilon) =
    layerLOneNorm input.fA (topStartTime source input.tau) ^ (isoLines source).card *
      (ENNReal.ofReal (epsilon ^ (Proposition97Blueprint.rootCard (removal source) * (d - 1))) *
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (removal source).molecule.data.incidence epsilon) *
          ∫⁻ raw, ENNReal.ofReal ((removalInput input).originalPlusQ
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
              (removalInput input).full).symm raw))
            ∂ActualNativeFreeSpine.actualSource (removal source).molecule.data
              (removal source).molecule.wellFormed d epsilon)) := by
  obtain ⟨T, hT⟩ : ∃ T : Finset source.molecule.data.incidence.MoleculeComponent,
      ∀ c, c ∈ T ↔ c ∉ keptComponents source :=
    ⟨(keptComponents source)ᶜ, fun _ => Finset.mem_compl⟩
  have pointwise : ∀ raw : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence,
      ENNReal.ofReal (input.originalPlusQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw)) =
        keptTest input ((canonicalComponentRestrictionRealization source.molecule.wellFormed
            (keptComponents source)).pullbackAllEdgeRealAssociatedState raw) *
          isolatedTest input.fA (topStartTime source input.tau)
            (componentRestrictionData source.molecule.data source.molecule.wellFormed T)
            ((canonicalComponentRestrictionRealization source.molecule.wellFormed
              T).pullbackAllEdgeRealAssociatedState raw) := by
    intro raw
    rw [originalPlusQ_eq_removal_mul source T hT input raw,
      ENNReal.ofReal_mul' (Finset.prod_nonneg fun _ _ => abs_nonneg _),
      ENNReal.ofReal_prod_of_nonneg fun _ _ => abs_nonneg _]
    rfl
  have blocks := normalized_actualSource_compl_blocks_lintegral source.molecule.data
    source.molecule.wellFormed (keptComponents source) T hT d epsilon positive (keptTest input)
    (isolatedTest input.fA (topStartTime source input.tau)
      (componentRestrictionData source.molecule.data source.molecule.wellFormed T))
    (measurable_keptTest input) (measurable_isolatedTest _ _ _)
  have scale : ENNReal.ofReal (epsilon ^ (Proposition97Blueprint.rootCard source * (d - 1))) *
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (componentRestrictionData source.molecule.data source.molecule.wellFormed T).incidence
          epsilon) =
      ENNReal.ofReal (epsilon ^ (Proposition97Blueprint.rootCard (removal source) * (d - 1))) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg positive.le _),
      compl_associatedEpsilonFactor source d epsilon input.full T hT, ← removal_rootCard source,
      rootScale_mul_isolatedFactor positive]
  rw [lintegral_congr pointwise, blocks,
    isolatedTest_lintegral source input.fA (topStartTime source input.tau) T hT]
  calc
    _ = layerLOneNorm input.fA (topStartTime source input.tau) ^ (isoLines source).card *
          ((ENNReal.ofReal (epsilon ^ (Proposition97Blueprint.rootCard source * (d - 1))) *
            ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (componentRestrictionData source.molecule.data source.molecule.wellFormed T).incidence
              epsilon)) *
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (componentRestrictionData source.molecule.data source.molecule.wellFormed
                (keptComponents source)).incidence epsilon) *
            ∫⁻ x, keptTest input x
              ∂actualSource (componentRestrictionData source.molecule.data
                source.molecule.wellFormed (keptComponents source))
                (canonicalRestrictionWellFormed source.molecule.wellFormed
                  (keptComponents source)) d epsilon)) := by
      ring
    _ = _ := congrArg (fun scalar => layerLOneNorm input.fA (topStartTime source input.tau) ^
        (isoLines source).card * (scalar *
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (componentRestrictionData source.molecule.data source.molecule.wellFormed
                (keptComponents source)).incidence epsilon) *
            ∫⁻ x, keptTest input x
              ∂actualSource (componentRestrictionData source.molecule.data
                source.molecule.wellFormed (keptComponents source))
                (canonicalRestrictionWellFormed source.molecule.wellFormed
                  (keptComponents source)) d epsilon))) scale

end

end Boltzmann.Estimates.Section15SuppliedClassRateRemoval
