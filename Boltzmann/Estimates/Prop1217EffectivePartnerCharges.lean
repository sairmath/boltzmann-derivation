module

public import Boltzmann.Estimates.Prop1217EffectiveLinkEndpointDegree

/-!
# Bound charges to exceptional endpoints of the effective link family

Remark 10.2's OWN pair identities give at most two distinct partners at
every actual original bottom end. Consequently an actual set of bad
endpoints can receive at most twice its cardinality in distinct endpoint
charges. This is a concrete finite-fiber lemma for the replacement, never
a degree claim for the raw original links or a final good-piece count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.Section10

/-- Actual original-bottom partners for this replacement's own pairs. -/
noncomputable def q1217EffectivePartners (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (bottom : M.data.incidence.BottomEnd) : Finset M.data.incidence.BottomEnd :=
  Finset.univ.filter fun other => Sym2.mk bottom other ∈ initialLinkReplacementBottomPairs M lowest candidate

/-- The distinct partner count inherits the proved actual pair degree,
by the injective map other -> {bottom,other}. -/
theorem q1217_effective_partner_card (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (bottom : M.data.incidence.BottomEnd) : (q1217EffectivePartners M lowest candidate bottom).card ≤ 2 := by
  have injective : Function.Injective (Sym2.mk bottom) := by
    intro first second same
    rcases Sym2.eq_iff.mp same with ⟨_, equal⟩ | ⟨firstEq, secondEq⟩
    · exact equal
    · exact secondEq.trans firstEq
  have subset : (q1217EffectivePartners M lowest candidate bottom).image (Sym2.mk bottom) ⊆
      (initialLinkReplacementBottomPairs M lowest candidate).filter (fun pair => bottom ∈ pair) := by
    intro pair member
    obtain ⟨other, partner, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp partner).2, Sym2.mem_mk_left _ _⟩
  have bound := (Finset.card_le_card subset).trans (q1217_effective_bottom_degree_le_two M lowest candidate bottom)
  rwa [Finset.card_image_of_injective _ injective] at bound

/-- The union of partners of an actual exceptional endpoint set has at
most twice its size, regardless of overlaps or support outside the set. -/
theorem q1217_effective_exception_partner_card (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (bad : Finset M.data.incidence.BottomEnd) :
    (bad.biUnion (q1217EffectivePartners M lowest candidate)).card ≤ 2 * bad.card := by
  have bound := Finset.card_biUnion_le_card_mul bad (q1217EffectivePartners M lowest candidate) 2
    (fun bottom _ => q1217_effective_partner_card M lowest candidate bottom)
  simpa only [Nat.mul_comm] using bound

/-- Any injective actual endpoint charging into these exceptional
partners obeys the concrete 2|bad| bound. The actual charging map must
still be constructed by its consumer; no target count is an assumption. -/
theorem q1217_effective_exception_charges (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {ι : Type*} (chosen : Finset ι) (endpoint : ι → M.data.incidence.BottomEnd)
    (injective : Set.InjOn endpoint chosen) (bad : Finset M.data.incidence.BottomEnd)
    (charged : ∀ i ∈ chosen, ∃ other ∈ bad,
      Sym2.mk (endpoint i) other ∈ initialLinkReplacementBottomPairs M lowest candidate) :
    chosen.card ≤ 2 * bad.card := by
  have subset : chosen.image endpoint ⊆ bad.biUnion (q1217EffectivePartners M lowest candidate) := by
    intro bottom member
    obtain ⟨i, selected, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨other, exceptional, paired⟩ := charged i selected
    apply Finset.mem_biUnion.mpr
    refine ⟨other, exceptional, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have swap : Sym2.mk other (endpoint i) = Sym2.mk (endpoint i) other := Sym2.eq_swap
    rwa [swap]
  have bound := (Finset.card_le_card subset).trans (q1217_effective_exception_partner_card M lowest candidate bad)
  rwa [Finset.card_image_of_injOn injective] at bound

end Boltzmann.HardSphere
