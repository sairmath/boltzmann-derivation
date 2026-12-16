module

public import Boltzmann.Molecule.InitialLinkFactor
public import Boltzmann.Statistical.ContactBoundary

/-!
# Almost-everywhere independence of initial-link boundary conventions

Equation (5.72), referring to equation (3.9), prints overlapping non-strict
branches at contact equality.  Positive diameter makes each fixed
configuration-pair contact set null.  Therefore all deterministic choices of
the equality value give the same complete finite initial-link product almost
everywhere.

This theorem is an almost-everywhere representation bridge only.  Both
pointwise values and the relational source model remain unchanged.  It does
not prove the pointwise identity used near equation (5.76), the forest or
cumulant estimate of Proposition 5.18, or the zero-time correlation bound.
-/

@[expose] public section

namespace Boltzmann.Molecule

open MeasureTheory

noncomputable section

set_option autoImplicit false

private theorem initialLinkSingleFactor_near_ae_eq_far
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (link : data.incidence.Link) :
    (fun z : Boltzmann.Configuration d data.incidence.lineCount ↦
      initialLinkSingleFactor wellFormed labels .near epsilon z link) =ᵐ[volume]
      (fun z : Boltzmann.Configuration d data.incidence.lineCount ↦
        initialLinkSingleFactor wellFormed labels .far epsilon z link) := by
  generalize hp : data.links.linkLines wellFormed.lineEndWellFormed link = pair
  induction pair using Sym2.inductionOn with
  | _ first second =>
      have hnot :
          ∀ᵐ z : Boltzmann.Configuration d data.incidence.lineCount ∂volume,
            z ∉ {z : Boltzmann.Configuration d data.incidence.lineCount |
              dist (Boltzmann.position (z (labels first)))
                (Boltzmann.position (z (labels second))) = epsilon} :=
        measure_eq_zero_iff_ae_notMem.mp
          (Boltzmann.Statistical.configurationContactSet_volume_zero
            (d := d) hepsilon (labels first) (labels second))
      filter_upwards [hnot] with z hz
      have hne :
          dist (Boltzmann.position (z (labels first)))
            (Boltzmann.position (z (labels second))) ≠ epsilon := by
        simpa using hz
      have hfactor := initialLinkDistanceFactorRelation_unique_of_ne hne
        (initialLinkDistanceFactor_satisfies_printed_relation .near d epsilon _)
        (initialLinkDistanceFactor_satisfies_printed_relation .far d epsilon _)
      simpa [initialLinkSingleFactor, initialLinkDistance,
        particleLinePairDistance, hp] using hfactor

/-- For positive diameter, the complete finite initial-link factor is almost
everywhere independent of every deterministic choice at the overlapping
contact-equality branch of equations (3.9) and (5.72). -/
theorem initialLinkFactor_boundaryConvention_ae_eq
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (first second : data.incidence.Link → InitialLinkBoundaryConvention)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    initialLinkFactor (d := d) wellFormed labels first epsilon =ᵐ[volume]
      initialLinkFactor (d := d) wellFormed labels second epsilon := by
  have hall :
      ∀ᵐ z : Boltzmann.Configuration d data.incidence.lineCount ∂volume,
        ∀ link ∈ data.incidence.linkFinset,
          initialLinkSingleFactor wellFormed labels (first link) epsilon z link =
            initialLinkSingleFactor wellFormed labels (second link) epsilon z link := by
    apply (Finset.eventually_all data.incidence.linkFinset).2
    intro link _hlink
    cases hfirst : first link <;> cases hsecond : second link
    · filter_upwards [] with z
      rfl
    · have hlink := initialLinkSingleFactor_near_ae_eq_far
          (d := d) wellFormed labels hepsilon link
      filter_upwards [hlink] with z hz
      exact hz
    · have hlink := (initialLinkSingleFactor_near_ae_eq_far
          (d := d) wellFormed labels hepsilon link).symm
      filter_upwards [hlink] with z hz
      exact hz
    · filter_upwards [] with z
      rfl
  filter_upwards [hall] with z hz
  apply Finset.prod_congr rfl
  intro link hlink
  exact hz link hlink

end

end Boltzmann.Molecule
