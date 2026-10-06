module

public import Boltzmann.Molecule.Proposition104NoTwoOvSegments
public import Boltzmann.Kinetic.FreeTransport
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# A measurable incoming-contact time with the original non-strict sign

Nonzero relative velocity makes the actual affine incoming-contact time
unique by the existing two-contact lemma. Its Borel graph therefore gives
a measurable inverse selector. Grazing contacts and time zero are retained.
The selector is extended by zero off its graph, with no physical assertion
there. No strict-incoming replacement or first-contact premise is imposed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical MeasureTheory Set Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem precollisional_iff_canonicalNormal
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (first second : PhasePoint d) :
    Precollisional epsilon first second ↔
      PrecollisionalAtNormal epsilon first second
        (epsilon⁻¹ • (position first - position second)) := by
  constructor
  · rintro ⟨normal, contact⟩
    have normalEq : epsilon⁻¹ • (position first - position second) = normal := by
      rw [contact.1.1, smul_smul, inv_mul_cancel₀ positive.ne', one_smul]
    rwa [normalEq]
  · exact fun contact => ⟨_, contact⟩

/-- The original existential-normal incoming condition is Borel; the
positive diameter uniquely fixes the normal, including at grazing. -/
theorem measurableSet_precollisionalPhasePair
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) :
    MeasurableSet {pair : PhasePoint d × PhasePoint d | Precollisional epsilon pair.1 pair.2} := by
  simp only [precollisional_iff_canonicalNormal positive, PrecollisionalAtNormal,
    ContactAtNormal, Set.ofPred_and]
  apply MeasurableSet.inter
  · apply MeasurableSet.inter
    · apply measurableSet_eq_fun <;> (try dsimp only [position]) <;> fun_prop
    · apply measurableSet_eq_fun <;> (try dsimp only [position]) <;> fun_prop
  · apply measurableSet_le <;> (try dsimp only [position, velocity, collisionCoefficient]) <;> fun_prop

/-- A measurable time reader equals every actual nonnegative incoming
contact time whenever the two original virtual velocities differ. -/
theorem exists_measurable_affinePrecollision_time
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) :
    ∃ reader : PhasePoint d × PhasePoint d → ℝ≥0,
      Measurable reader ∧ ∀ (first second : PhasePoint d) (time : ℝ≥0),
        velocity first ≠ velocity second →
        Precollisional epsilon (Kinetic.freeTransport (time : ℝ) first)
          (Kinetic.freeTransport (time : ℝ) second) → reader (first, second) = time := by
  letI : StandardBorelSpace (PhasePoint d) := by infer_instance
  let transport := fun state : (PhasePoint d × PhasePoint d) × ℝ≥0 =>
    (Kinetic.freeTransport (state.2 : ℝ) state.1.1,
      Kinetic.freeTransport (state.2 : ℝ) state.1.2)
  have transportMeasurable : Measurable transport := by
    dsimp only [transport, Kinetic.freeTransport, position, velocity]
    fun_prop
  let graph : Set ((PhasePoint d × PhasePoint d) × ℝ≥0) :=
    {state | velocity state.1.1 ≠ velocity state.1.2 ∧
      Precollisional epsilon (transport state).1 (transport state).2}
  have graphMeasurable : MeasurableSet graph := by
    apply MeasurableSet.inter
    · exact (measurableSet_eq_fun (by unfold velocity; fun_prop)
        (by unfold velocity; fun_prop)).compl
    · exact (measurableSet_precollisionalPhasePair positive).preimage transportMeasurable
  letI : StandardBorelSpace graph := graphMeasurable.standardBorel
  let project : graph → PhasePoint d × PhasePoint d := fun state => state.1.1
  have projectMeasurable : Measurable project := measurable_fst.comp measurable_subtype_coe
  have projectInjective : Function.Injective project := by
    rintro ⟨⟨pair, firstTime⟩, firstGood⟩ ⟨⟨other, secondTime⟩, secondGood⟩ equal
    change pair = other at equal
    subst other
    apply Subtype.ext
    change (pair, firstTime) = (pair, secondTime)
    apply congrArg (fun time : ℝ≥0 => (pair, time))
    by_contra unequal
    obtain ⟨firstNormal, firstContact⟩ := firstGood.2
    obtain ⟨secondNormal, secondContact⟩ := secondGood.2
    apply firstGood.1
    rcases lt_or_gt_of_ne unequal with earlier | later
    · exact relativeVelocity_eq_zero_of_two_affine_contacts hd positive
        (by exact_mod_cast earlier : (firstTime : ℝ) < (secondTime : ℝ))
        firstContact.1 secondContact
    · exact relativeVelocity_eq_zero_of_two_affine_contacts hd positive
        (by exact_mod_cast later : (secondTime : ℝ) < (firstTime : ℝ))
        secondContact.1 firstContact
  have embedding := projectMeasurable.measurableEmbedding projectInjective
  refine ⟨Function.extend project (fun state => state.1.2) (fun _ => 0),
    embedding.measurable_extend (measurable_snd.comp measurable_subtype_coe) measurable_const, ?_⟩
  intro first second time different contact
  exact embedding.injective.extend_apply _ _ ⟨((first, second), time), different, contact⟩

end
end Boltzmann.HardSphere
