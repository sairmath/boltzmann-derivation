module

public import Boltzmann.Molecule.Section14TreeCanonicalRetainedInput
public import Boltzmann.Estimates.Section14NormalizedInputLimit

/-! # Proposition 14.4: canonical original zero-tree inputs are representative independent -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
open scoped ENNReal Topology
noncomputable section

variable {n m : ℕ} {M N : LabeledMolecule}
  (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)

local notation "B" => M.section14RootBoundary source.uniqueRoot source.connected source.hasAtom
local notation "C" => N.section14RootBoundary target.uniqueRoot target.connected target.hasAtom

private theorem singleLayer (tree : Section14DescendantTree n M) (atom : M.data.incidence.Atom) :
    (M.data.layers.atomLayer atom).val = 1 := by
  have bounds := Finset.mem_Icc.mp (M.data.layers.atomLayer atom).property
  have lower := tree.lowerLayer
  have upper := tree.upperLayer
  omega

/-- The existing actual zero-tree integral, using the original canonical
schedule and ports. This is a choice of already available coordinates,
not a recursively defined replacement integral. -/
def canonicalZeroInput {d : ℕ} (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d) : ℝ :=
  M.section14ZeroTreeInputIntegral source.uniqueRoot source.connected source.hasAtom source.allDescendants source.rhoZero
    source.canonicalSchedule (B).section14CanonicalPresentations tau time (fun _ => input) rootPhase

/-- Original isomorphic representatives have the same actual zero-tree
integral in their canonical coordinates. This follows from the proved
positive-radius source transport and uniqueness of its proved limit. -/
theorem canonicalZeroInput_map (iso : LabeledMoleculeIso M N)
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ)
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
    (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤) (rootPhase : PhasePoint d) :
    source.canonicalZeroInput tau time input rootPhase = target.canonicalZeroInput tau time input rootPhase := by
  have first := M.section14_normalized_input_tendsto source.uniqueRoot source.connected source.hasAtom
    source.allDescendants source.rhoZero source.canonicalSchedule (B).section14CanonicalPresentations
    hd positiveLayers betaPositive largeLayers tau timeBudget (singleLayer source) previous inRange time
    (fun _ => input) (fun _ => measurable) (fun _ => spatial) (fun _ => finite) rootPhase
  have second := N.section14_normalized_input_tendsto target.uniqueRoot target.connected target.hasAtom
    target.allDescendants target.rhoZero target.canonicalSchedule (C).section14CanonicalPresentations
    hd positiveLayers betaPositive largeLayers tau timeBudget (singleLayer target) previous inRange time
    (fun _ => input) (fun _ => measurable) (fun _ => spatial) (fun _ => finite) rootPhase
  exact tendsto_nhds_unique first (second.congr' (Filter.Eventually.of_forall (fun epsilon =>
    (source.canonical_normalized_input_map target iso epsilon tau time input rootPhase).symm)))

/-- The original overlap-signed zero-tree term in the paper's sum. -/
def canonicalSignedZeroInput {d : ℕ} (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d) : ℝ :=
  (-1 : ℝ) ^ M.data.incidence.overlapAtoms.card * source.canonicalZeroInput tau time input rootPhase

/-- The actual signed term is unchanged by every original representative
change; both the integral and the original overlap count are retained. -/
theorem canonicalSignedZeroInput_map (iso : LabeledMoleculeIso M N)
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ)
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
    (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤) (rootPhase : PhasePoint d) :
    source.canonicalSignedZeroInput tau time input rootPhase = target.canonicalSignedZeroInput tau time input rootPhase := by
  have count : M.data.incidence.overlapAtoms.card = N.data.incidence.overlapAtoms.card := by
    apply Finset.card_equiv iso.dataIso.incidenceIso.atomEquiv
    intro atom
    simp only [RawIncidence.mem_overlapAtoms, iso.dataIso.incidenceIso.atomKind_map]
  unfold canonicalSignedZeroInput
  rw [count, source.canonicalZeroInput_map target iso hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time input measurable spatial finite rootPhase]

end
end Boltzmann.Molecule.Section14DescendantTree
