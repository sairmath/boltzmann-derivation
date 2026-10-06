module

public import Boltzmann.HardSphere.Section5InitialGainForestRelabeling
public import Boltzmann.HardSphere.Section5InitialGainForestWeight

/-!
# The actual corrected initial input under source relabeling

The first-source injection moves the entire previous-label carrier and
every original edge. Isolated vertices move under that same map, so its
epsilon gain is unchanged. Each original edge keeps its own boundary
convention. This is the input reader for the actual first PAPER step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialGainForestWeightRelabeling
open Classical Boltzmann.Molecule Boltzmann.Estimates
open Section5InitialGainForestRelabeling Section5InitialGainForestWeight
open scoped BigOperators
noncomputable section

variable {H K : Finset ℕ} (forest : Equation571InitialGainForest H)
  (names : Equation571InitialVertex H ≃ Equation571InitialVertex K)

private theorem vertex_gain_iff {Q : Finset ℕ} (F : Equation571InitialGainForest Q)
    (vertex : Equation571InitialVertex Q) :
    vertex.1 ∈ F.gainSet ↔ ¬ ∃ edge : F.Edge, vertex ∈ edge.1 := by
  rw [F.mem_gainSet_iff, and_iff_right vertex.2]
  apply not_congr
  constructor
  · rintro ⟨edge, incident⟩
    obtain ⟨owner, belongs, equal⟩ := Sym2.mem_map.mp incident
    exact ⟨edge, (Subtype.ext equal : owner = vertex) ▸ belongs⟩
  · rintro ⟨edge, incident⟩
    exact ⟨edge, Sym2.mem_map.mpr ⟨vertex, incident, rfl⟩⟩

private theorem gain_read (vertex : Equation571InitialVertex H) :
    (names vertex).1 ∈ (relabelForest forest names).gainSet ↔ vertex.1 ∈ forest.gainSet := by
  rw [vertex_gain_iff, vertex_gain_iff]
  constructor
  · intro isolated incident
    obtain ⟨edge, belongs⟩ := incident
    apply isolated
    exact ⟨relabelEdgeEquiv forest names edge, Sym2.mem_map.mpr ⟨vertex, belongs, rfl⟩⟩
  · intro isolated incident
    obtain ⟨edge, belongs⟩ := incident
    obtain ⟨original, rfl⟩ := (relabelEdgeEquiv forest names).surjective edge
    change names vertex ∈ Sym2.map names original.1 at belongs
    obtain ⟨owner, member, equal⟩ := Sym2.mem_map.mp belongs
    exact isolated ⟨original, names.injective equal ▸ member⟩

private def gainEquiv : {label // label ∈ forest.gainSet} ≃
    {label // label ∈ (relabelForest forest names).gainSet} :=
  Equiv.ofBijective (fun label =>
    let vertex : Equation571InitialVertex H :=
      ⟨label.1, ((forest.mem_gainSet_iff label.1).mp label.2).1⟩
    ⟨(names vertex).1, (gain_read forest names vertex).mpr label.2⟩) (by
      constructor
      · intro first second equal
        have values :
            (names ⟨first.1, ((forest.mem_gainSet_iff first.1).mp first.2).1⟩).1 =
              (names ⟨second.1, ((forest.mem_gainSet_iff second.1).mp second.2).1⟩).1 :=
          congrArg (fun label : {label : ℕ // label ∈ (relabelForest forest names).gainSet} => label.1) equal
        have same := names.injective (Subtype.ext values)
        exact Subtype.ext (congrArg (fun vertex : Equation571InitialVertex H => vertex.1) same)
      · intro label
        let target : Equation571InitialVertex K :=
          ⟨label.1, (((relabelForest forest names).mem_gainSet_iff label.1).mp label.2).1⟩
        let original := names.symm target
        have member : original.1 ∈ forest.gainSet := by
          apply (gain_read forest names original).mp
          change (names (names.symm target)).1 ∈ _
          rw [names.apply_symm_apply]
          exact label.2
        refine ⟨⟨original.1, member⟩, ?_⟩
        apply Subtype.ext
        change (names (names.symm target)).1 = target.1
        exact congrArg (fun vertex : Equation571InitialVertex K => vertex.1)
          (names.apply_symm_apply target))

/-- Every original isolated gain is retained exactly once by the same
source relabeling that transports its ordinary forest edges. -/
theorem relabelForest_gainSet_card :
    (relabelForest forest names).gainSet.card = forest.gainSet.card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (gainEquiv forest names)).symm

/-- Transport each boundary convention with its original actual edge. -/
def relabelBoundary (boundary : forest.Edge → InitialLinkBoundaryConvention) :
    (relabelForest forest names).Edge → InitialLinkBoundaryConvention :=
  boundary ∘ (relabelEdgeEquiv forest names).symm

private theorem distance_map {d : ℕ} (phases : LabelConfiguration d K)
    (pair : Sym2 (Equation571InitialVertex H)) :
    Section5Equation588.literalInitialForestDistance phases (Sym2.map names pair) =
      Section5Equation588.literalInitialForestDistance (phases ∘ names) pair := by
  obtain ⟨⟨first, second⟩, rfl⟩ := Sym2.mk_surjective pair
  rfl

/-- The complete actual initial density and forest weight, including the
single isolated-vertex gain and every link boundary, survives relabeling. -/
theorem initialGainForestInput_relabel {d : ℕ} (epsilon : ℝ)
    (fA : ApproximateOneParticleDensity d)
    (boundary : forest.Edge → InitialLinkBoundaryConvention)
    (phases : LabelConfiguration d K) :
    initialGainForestInput (relabelForest forest names) epsilon fA
        (relabelBoundary forest names boundary) phases =
      initialGainForestInput forest epsilon fA boundary (phases ∘ names) := by
  unfold initialGainForestInput initialGainForestWeight
  rw [relabelForest_gainSet_card]
  apply congrArg₂ (fun first second : ℝ => first * second)
  · symm
    exact Fintype.prod_equiv names _ _ (fun _ => rfl)
  · apply congrArg (fun value : ℝ => initialLinkFarFactor d epsilon ^ forest.gainSet.card * value)
    symm
    apply Fintype.prod_equiv (relabelEdgeEquiv forest names)
    intro edge
    have convention : relabelBoundary forest names boundary (relabelEdgeEquiv forest names edge) =
        boundary edge := congrArg boundary ((relabelEdgeEquiv forest names).symm_apply_apply edge)
    rw [convention]
    exact congrArg (initialLinkDistanceFactor (boundary edge) d epsilon)
      (distance_map names phases edge.1).symm

end
end Boltzmann.HardSphere.Section5InitialGainForestWeightRelabeling
