module

public import Boltzmann.HardSphere.Section5ActualInitialGainCumulantBound
public import Boltzmann.HardSphere.Section5ActualFullSourcePaperSum
public import Boltzmann.HardSphere.Section5InitialGainForestIntegrable
public import Boltzmann.HardSphere.Equation588CandidateTerminalRootCap

/-!
# The actual first PAPER row with its corrected initial forest inputs

The genuine initial cumulant estimate is inserted only on the previous
subsets read by the original first-layer choices. Their cardinality bound
follows from the actual particle cap. Existing weighted finite-fiber
linearity and prior AE transport expand the finite forest sum, retaining
the original full/no-link restriction, flow, epsilon factor and root chart.
No initial-cumulant estimate or output-integrability premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFirstPaperExpansion
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.Estimates
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Section5FullSourcePaperHistory (normalizedSections)
open Section5ActualRawCumulantPaperSum Section5ActualFullSourcePaperSum
open Section5InitialGainForestWeight
open scoped NNReal ENNReal BigOperators
noncomputable section

private abbrev StepChoice (parameters : Proposition325Parameters) (Q : Finset ℕ) :=
  Choice (normalizedSections parameters 1 Q)

private instance choiceFinite (parameters : Proposition325Parameters) (Q : Finset ℕ) :
    Finite (StepChoice parameters Q) := choice_finite _
private instance choiceFintype (parameters : Proposition325Parameters) (Q : Finset ℕ) :
    Fintype (StepChoice parameters Q) := Fintype.ofFinite _
private instance forestFintype (H : Finset ℕ) : Fintype (Equation571InitialGainForest H) :=
  Fintype.ofFinite _

private def marked (parameters : Proposition325Parameters) (Q : Finset ℕ)
    (choice : StepChoice parameters Q) : Definition514MarkedExactFAtRoot (layerCaps parameters 1) 1 Q where
  molecule := (normalizedSections parameters 1 Q).choose choice.1
  previousLabels := (choiceLiteralEquiv (normalizedSections parameters 1 Q) choice).2.1
  previousLabels_subset := (choiceLiteralEquiv (normalizedSections parameters 1 Q) choice).2.2.1

private def deleted (parameters : Proposition325Parameters) (Q : Finset ℕ)
    (choice : StepChoice parameters Q) (full : (marked parameters Q choice).molecule.1.data.IsFull) :
    AllODeletedCMolecule (marked parameters Q choice).molecule.1.data :=
  Classical.choice (allODeletedCMolecule_nonempty_of_isFull _
    (marked parameters Q choice).molecule.1.wellFormed full)

private theorem bounds (parameters : Proposition325Parameters) (Q : Finset ℕ)
    (positiveQ : ∀ label ∈ Q, 1 ≤ label) (choice : StepChoice parameters Q)
    (line : (marked parameters Q choice).molecule.1.data.incidence.Line) :
    (marked parameters Q choice).molecule.1.labels line ∈
      Finset.Icc 1 ((marked parameters Q choice).molecule.1.labels.labelSet.sup id) := by
  let M := (marked parameters Q choice).molecule.1
  have member : M.labels line ∈ M.labels.labelSet := (M.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  refine Finset.mem_Icc.mpr ⟨?_, Finset.le_sup (f := id) member⟩
  change M.labels line ∈ (definition514QNormalizedLabeledMolecule
    (⟨Quotient.out choice.1, ∅, Finset.empty_subset _⟩ :
      Definition514MarkedExactFAtRoot (layerCaps parameters 1) 1 Q)).labels.labelSet at member
  rw [definition514QNormalizedLabeledMolecule_labelSet] at member
  rcases Finset.mem_union.mp member with root | nonroot
  · exact positiveQ _ root
  · have lower : Q.sup id + 1 ≤ M.labels line := (Finset.mem_Icc.mp nonroot).1
    exact (by omega : 1 ≤ Q.sup id + 1).trans lower

private theorem previousBound (parameters : Proposition325Parameters) (active : 1 ≤ parameters.L)
    (Q : Finset ℕ) (rootCap : Q.card ≤ parameters.A 1) (choice : StepChoice parameters Q) :
    (marked parameters Q choice).previousLabels.card ≤ parameters.A 0 := by
  let M := marked parameters Q choice
  have hierarchy := equation587Parameter_strictParticleCap_le_previous parameters
    (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, active⟩⟩ : PositiveCumulantLayerIndex parameters.L)
  calc
    M.previousLabels.card ≤ M.molecule.1.labels.labelSet.card :=
      Finset.card_le_card M.previousLabels_subset
    _ = M.molecule.1.data.incidence.particleLineNumber := M.molecule.1.labels.card_labelSet
    _ ≤ Q.card * (parameters.Lambda 1 - 1) * parameters.Lambda 1 :=
      definition57ExactFAtRoot_particleLineNumber_le M.molecule
    _ ≤ parameters.A 1 * (parameters.Lambda 1 - 1) * parameters.Lambda 1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rootCap)
    _ ≤ parameters.A 0 := hierarchy

private def previousSubset (parameters : Proposition325Parameters) (Q : Finset ℕ)
    (positiveQ : ∀ label ∈ Q, 1 ≤ label) (choice : StepChoice parameters Q) :
    PaperLabelSubset ((marked parameters Q choice).molecule.1.labels.labelSet.sup id) :=
  ⟨(marked parameters Q choice).previousLabels, by
    apply Finset.mem_powerset.mpr
    intro label member
    obtain ⟨line, naming⟩ := ((marked parameters Q choice).molecule.1.labels.mem_labelSet label).mp
      ((marked parameters Q choice).previousLabels_subset member)
    rw [← naming]
    exact bounds parameters Q positiveQ choice line⟩

private def initialFactor {d : ℕ} (f0 : OneParticleProbabilityDensity d) : ApproximateOneParticleDensity d where
  toFun := fun _ point => (f0 point).toReal
  measurable_phase := fun _ => f0.measurable_toFun.ennreal_toReal

private def choiceForestRow (parameters : Proposition325Parameters) (Q : Finset ℕ)
    (positiveQ : ∀ label ∈ Q, 1 ≤ label) {d : ℕ} (hd : 2 ≤ d) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d)
    (boundaries : ∀ H (forest : Equation571InitialGainForest H), forest.Edge → InitialLinkBoundaryConvention)
    (choice : StepChoice parameters Q) (root : Definition514RootLabelConfiguration d Q) : ℝ :=
  if supported : (marked parameters Q choice).molecule.1.data.IsFull ∧
      (marked parameters Q choice).molecule.1.data.incidence.linkCount = 0 then
    ∑ forest : Equation571InitialGainForest (marked parameters Q choice).previousLabels,
      ∫ nonroot, markedPaperStepKernel (marked parameters Q choice) (deleted parameters Q choice supported.1)
        (bounds parameters Q positiveQ choice) hd parameters.epsilon_positive tau
        (fun point => |(f0 point).toReal|)
        (initialGainForestInput forest parameters.epsilon (initialFactor f0) (boundaries _ forest)) root nonroot
  else 0

/-- The unchanged first-layer full/no-link PAPER choices with every
corrected initial forest, before physical attachment and source reindexing. -/
def firstGainForestPaperSum (parameters : Proposition325Parameters) (Q : Finset ℕ)
    (positiveQ : ∀ label ∈ Q, 1 ≤ label) {d : ℕ} (hd : 2 ≤ d) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d)
    (boundaries : ∀ H (forest : Equation571InitialGainForest H), forest.Edge → InitialLinkBoundaryConvention)
    (root : Definition514RootLabelConfiguration d Q) : ℝ :=
  ∑ choice : StepChoice parameters Q, choiceForestRow parameters Q positiveQ hd tau f0 boundaries choice root

private theorem choice_expand (parameters : Proposition325Parameters) (Q : Finset ℕ)
    (positiveQ : ∀ label ∈ Q, 1 ≤ label) {d : ℕ} (hd : 2 ≤ d) (two : 2 ≤ parameters.Lambda 1)
    (tau : PositiveLayerWidth) (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (boundaries : ∀ H (forest : Equation571InitialGainForest H), forest.Edge → InitialLinkBoundaryConvention)
    (choice : StepChoice parameters Q)
    (initialBound : ∀ᵐ previous : LabelConfiguration d (marked parameters Q choice).previousLabels ∂volume,
      |(actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite).coherent.value
          (marked parameters Q choice).previousLabels previous| ≤
        (∏ label : Equation571InitialVertex (marked parameters Q choice).previousLabels,
          (f0 (previous label)).toReal) *
            ∑ forest : Equation571InitialGainForest (marked parameters Q choice).previousLabels,
              initialGainForestWeight forest parameters.epsilon (boundaries _ forest) previous) :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      (if supported : (marked parameters Q choice).molecule.1.data.IsFull ∧
          (marked parameters Q choice).molecule.1.data.incidence.linkCount = 0 then
        ∫ nonroot, markedPaperStepKernel (marked parameters Q choice) (deleted parameters Q choice supported.1)
          (bounds parameters Q positiveQ choice) hd parameters.epsilon_positive tau (fun point => |(f0 point).toReal|)
          (fun previous => |(actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite).coherent.value
            (marked parameters Q choice).previousLabels previous|) root nonroot
      else 0) ≤ choiceForestRow parameters Q positiveQ hd tau f0 boundaries choice root := by
  by_cases supported : (marked parameters Q choice).molecule.1.data.IsFull ∧
      (marked parameters Q choice).molecule.1.data.incidence.linkCount = 0
  · have initial := actualInitialCoherentCumulant_spec hd parameters.epsilon_positive f0 finite
    let family := fun forest : Equation571InitialGainForest (marked parameters Q choice).previousLabels =>
      initialGainForestInput forest parameters.epsilon (initialFactor f0) (boundaries _ forest)
    have each (forest : Equation571InitialGainForest (marked parameters Q choice).previousLabels) :=
      initialGainForestInput_nonnegative_integrable forest parameters.epsilon_positive
        parameters.epsilon_lt_one.le (initialFactor f0) initial.1 (boundaries _ forest)
    have bounded : ∀ᵐ previous ∂volume,
        |(actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite).coherent.value
          (marked parameters Q choice).previousLabels previous| ≤ ∑ forest, family forest previous := by
      filter_upwards [initialBound] with previous bounded
      simpa only [family, initialGainForestInput, initialFactor,
        abs_of_nonneg ENNReal.toReal_nonneg, ← Finset.mul_sum] using bounded
    have comparison := ae_markedPaperStep_le_finite_sum (marked parameters Q choice)
      (deleted parameters Q choice supported.1) (bounds parameters Q positiveQ choice)
      hd parameters.epsilon_positive tau (fun point => |(f0 point).toReal|) (fun _ => abs_nonneg _)
      (by omega : 1 ≤ parameters.Lambda 1) f0 finite initial.1.abs
      (fun previous => |(actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite).coherent.value
        (marked parameters Q choice).previousLabels previous|) (fun _ => abs_nonneg _)
      family (fun forest => (each forest).2) (fun forest previous => ((each forest).1 previous).1) bounded
    simpa only [choiceForestRow, dite_eq_left supported, family] using comparison
  · exact Filter.Eventually.of_forall (fun _ => by
      simp only [choiceForestRow, dite_eq_right supported, le_refl])

/-- The genuine actual first raw cumulant enters its complete corrected
forest PAPER expansion. The initial estimate is proved from the spatial
density bound, uniformly below the original cutoff; it is not a premise. -/
theorem exists_pos_ae_actualFirstRawCumulant_le_forestPaperSum_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L → parameters.epsilon ≤ epsilon0 →
        ∀ (Q : Finset ℕ) (positiveQ : ∀ label ∈ Q, 1 ≤ label), Q.card ≤ parameters.A 1 →
        ∀ (two : 2 ≤ parameters.Lambda 1) (tau : PositiveLayerWidth)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ boundaries : ∀ H (forest : Equation571InitialGainForest H), forest.Edge → InitialLinkBoundaryConvention,
          ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
            |actualNextLayerRawCumulant (layerCaps parameters 1) 1 two hd parameters.epsilon_positive tau
                (fun point => (f0 point).toReal)
                (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) Q root| ≤
              firstGainForestPaperSum parameters Q positiveQ hd tau f0 boundaries root := by
  obtain ⟨epsilon0, positive0, initialBound⟩ :=
    exists_pos_ae_actualInitialCumulant_le_initialGainForestSum_fixedScales d L rho hd rhoFinite
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters dimension sameL small Q positiveQ rootCap two tau f0 finite spatial boundaries
  have initial := actualInitialCoherentCumulant_spec hd parameters.epsilon_positive f0 finite
  have original := ae_abs_actualNextLayerRawCumulant_le_normalizedNoLinkChoicePaperSum
    parameters Q positiveQ two hd parameters.epsilon_positive tau (fun point => (f0 point).toReal)
    (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) f0 finite initial.1 initial.2.1
  have each := ae_all_iff.mpr (fun choice : StepChoice parameters Q =>
    choice_expand parameters Q positiveQ hd two tau f0 finite boundaries choice
      (initialBound parameters dimension sameL small (previousSubset parameters Q positiveQ choice)
        (previousBound parameters parameters.L_positive Q rootCap choice) f0 finite spatial (boundaries _)))
  filter_upwards [original, each] with root bounded comparisons
  apply bounded.trans
  unfold normalizedNoLinkChoicePaperSum firstGainForestPaperSum
  apply Finset.sum_le_sum
  intro choice _
  by_cases supported : (marked parameters Q choice).molecule.1.data.IsFull ∧
      (marked parameters Q choice).molecule.1.data.incidence.linkCount = 0
  · have comparison := comparisons choice
    rw [dite_eq_left supported] at comparison
    change (if (marked parameters Q choice).molecule.1.data.IsFull ∧
        (marked parameters Q choice).molecule.1.data.incidence.linkCount = 0 then
      (if full : (marked parameters Q choice).molecule.1.data.IsFull then _ else 0) else 0) ≤ _
    rw [ite_eq_left supported, dite_eq_left supported.1]
    exact comparison
  · change (if (marked parameters Q choice).molecule.1.data.IsFull ∧
        (marked parameters Q choice).molecule.1.data.incidence.linkCount = 0 then _ else 0) ≤ _
    rw [ite_eq_right supported]
    simp only [choiceForestRow, dite_eq_right supported, le_refl]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFirstPaperExpansion
