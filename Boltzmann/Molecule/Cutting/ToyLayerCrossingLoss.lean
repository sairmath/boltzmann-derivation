module

public import Boltzmann.Molecule.Cutting.ToyLayerCountedComponents

/-!
# Pointwise accounting for missing counted-line partners

An auxiliary subset of the original crossing lines retains all of its
lines that still have a partner or a cycle. Every additional lost line is
charged to an actual omitted counted line in its original component.
Component uniqueness makes that charge injective. The original counted
carrier is the domain throughout; it is never replaced in a source count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

/-- An actual omitted counted crossing accounts for itself and at most
one further retained crossing that loses its only available partner. The
two loss kinds are distinguished by a literal `Fin 2` tag, after their
component witnesses have established injectivity. -/
theorem toyConnectedCrossings_pruning_embedding (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower upper : AtomLayer data.bounds) (R G : Finset M.Line) (_hGR : G ⊆ R) :
    Nonempty
      (↥(data.toyConnectedCrossings orientation (data.toyConnectionAtoms lower upper) R) ↪
        (↥(data.toyConnectedCrossings orientation (data.toyConnectionAtoms lower upper) G) ⊕
          (↥(data.toyConnectedCrossings orientation (data.toyConnectionAtoms lower upper) R \ G) ×
            Fin 2))) := by
  classical
  let A := data.toyConnectionAtoms lower upper
  let Q := data.toyConnectedCrossings orientation A R
  let K := data.toyConnectedCrossings orientation A G
  let B := Q \ G
  let E := (Q ∩ G) \ K
  have missing_partner : ∀ q : ↥E, ∃ b : ↥B,
      ∃ component : (M.inducedBondMultigraph orientation A).Component,
        data.LineMeetsToyComponent orientation A component q.1 ∧
        data.LineMeetsToyComponent orientation A component b.1 := by
    intro q
    have hq := Finset.mem_sdiff.mp q.2
    have hqQ := (Finset.mem_inter.mp hq.1).1
    have hqG := (Finset.mem_inter.mp hq.1).2
    obtain ⟨hqR, component, hqMeet, hpartner | hcycle⟩ :=
      (data.mem_toyConnectedCrossings orientation A R q.1).mp hqQ
    · obtain ⟨b, hbR, hne, hbMeet⟩ := hpartner
      have hbQ : b ∈ Q :=
        (data.mem_toyConnectedCrossings orientation A R b).mpr
          ⟨hbR, component, hbMeet, Or.inl ⟨q.1, hqR, hne.symm, hqMeet⟩⟩
      have hbG : b ∉ G := by
        intro hmem
        exact hq.2 ((data.mem_toyConnectedCrossings orientation A G q.1).mpr
          ⟨hqG, component, hqMeet, Or.inl ⟨b, hmem, hne, hbMeet⟩⟩)
      exact ⟨⟨b, Finset.mem_sdiff.mpr ⟨hbQ, hbG⟩⟩, component, hqMeet, hbMeet⟩
    · exact False.elim (hq.2 ((data.mem_toyConnectedCrossings orientation A G q.1).mpr
        ⟨hqG, component, hqMeet, Or.inr hcycle⟩))
  let charge : ↥E → ↥B := fun q => Classical.choose (missing_partner q)
  have charge_injective : Function.Injective charge := by
    intro q q' heq
    obtain ⟨component, hqMeet, hbMeet⟩ := Classical.choose_spec (missing_partner q)
    obtain ⟨component', hq'Meet, hb'Meet⟩ := Classical.choose_spec (missing_partner q')
    have hb : (charge q).1 = (charge q').1 := congrArg Subtype.val heq
    change data.LineMeetsToyComponent orientation A component (charge q).1 at hbMeet
    change data.LineMeetsToyComponent orientation A component' (charge q').1 at hb'Meet
    rw [← hb] at hb'Meet
    have hc : component = component' :=
      data.toyConnection_component_unique hdata hpath orientation lower upper hbMeet hb'Meet
    have hq := Finset.mem_sdiff.mp q.2
    have hqG := (Finset.mem_inter.mp hq.1).2
    have hq'G := (Finset.mem_inter.mp (Finset.mem_sdiff.mp q'.2).1).2
    apply Subtype.ext
    by_contra hne
    apply hq.2
    exact (data.mem_toyConnectedCrossings orientation A G q.1).mpr
      ⟨hqG, component, hqMeet, Or.inl ⟨q'.1, hq'G, (fun he => hne he.symm), hc.symm ▸ hq'Meet⟩⟩
  let tag : ↥Q → ↥K ⊕ (↥B × Fin 2) := fun q =>
    if hk : q.1 ∈ K then Sum.inl ⟨q.1, hk⟩
    else if hg : q.1 ∈ G then
      Sum.inr (charge ⟨q.1, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨q.2, hg⟩, hk⟩⟩, 1)
    else Sum.inr (⟨q.1, Finset.mem_sdiff.mpr ⟨q.2, hg⟩⟩, 0)
  have htag : Function.Injective tag := by
    intro q q' heq
    by_cases hk : q.1 ∈ K
    · by_cases hk' : q'.1 ∈ K
      · simp only [tag, dite_eq_left hk, dite_eq_left hk', Sum.inl.injEq] at heq
        exact Subtype.ext (congrArg (fun z : ↥K => z.1) heq)
      · by_cases hg' : q'.1 ∈ G <;>
          simp [tag, hk, hk', hg'] at heq
    · by_cases hk' : q'.1 ∈ K
      · by_cases hg : q.1 ∈ G <;>
          simp [tag, hk, hk', hg] at heq
      · by_cases hg : q.1 ∈ G
        · by_cases hg' : q'.1 ∈ G
          · simp only [tag, dite_eq_right hk, dite_eq_right hk', dite_eq_left hg, dite_eq_left hg',
              Sum.inr.injEq, Prod.mk.injEq] at heq
            exact Subtype.ext (congrArg (fun z : ↥E => z.1) (charge_injective heq.1))
          · have htags := congrArg (fun z : ↥K ⊕ (↥B × Fin 2) =>
                match z with | .inl _ => 2 | .inr b => b.2.val) heq
            simp only [tag, dite_eq_right hk, dite_eq_right hk', dite_eq_left hg, dite_eq_right hg'] at htags
            contradiction
        · by_cases hg' : q'.1 ∈ G
          · have htags := congrArg (fun z : ↥K ⊕ (↥B × Fin 2) =>
                match z with | .inl _ => 2 | .inr b => b.2.val) heq
            simp only [tag, dite_eq_right hk, dite_eq_right hk', dite_eq_right hg, dite_eq_left hg'] at htags
            contradiction
          · simp only [tag, dite_eq_right hk, dite_eq_right hk', dite_eq_right hg, dite_eq_right hg',
              Sum.inr.injEq, Prod.mk.injEq] at heq
            exact Subtype.ext (congrArg (fun z : ↥B => z.1) heq.1)
  exact ⟨⟨tag, htag⟩⟩

/-- The component-wise loss estimate follows from the constructed
original-line injection. It is an auxiliary estimate, not a replacement
for the exact no-loss statement of Proposition 11.24. -/
theorem toyConnectedCrossings_card_le_pruned_add_twice_missing (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower upper : AtomLayer data.bounds) (R G : Finset M.Line) (hGR : G ⊆ R) :
    (data.toyConnectedCrossings orientation (data.toyConnectionAtoms lower upper) R).card ≤
      (data.toyConnectedCrossings orientation (data.toyConnectionAtoms lower upper) G).card +
        2 * (data.toyConnectedCrossings orientation (data.toyConnectionAtoms lower upper) R \ G).card := by
  obtain ⟨embedding⟩ := data.toyConnectedCrossings_pruning_embedding
    hdata hpath orientation lower upper R G hGR
  simpa only [Fintype.card_coe, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Nat.mul_comm] using Fintype.card_le_of_injective embedding embedding.injective

end
end Boltzmann.Molecule.LayerData
