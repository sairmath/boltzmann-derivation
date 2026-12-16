module

public import Boltzmann.Molecule.Definition73FixedEventTimeNullity

/-!
# Regular layer endpoint avoidance for ordinary almost-every bottom data

Locked source: arXiv:2408.07818v3, Definition 3.8(4), equation (7.5),
Proposition 7.5 and Remark 7.6, printed pages 28 and 64--67.
The fixed-event-time nullity proved using an independent real clock shift
and ordinary bottom volume gives simultaneous avoidance of one prescribed
real time for every original atom. The exceptional bottom set is chosen
BEFORE quantifying over all complete regular states with that same bottom.

Apply the result to the literal lower and upper layer endpoints. For almost
every actual bottom tuple, EVERY complete regular extension satisfies the
whole strict real associated domain exactly when it has closed layer
bounds and the SAME strict parent ordering. No total-order sector or
atom-time tie deletion is introduced. All bottom ends, including empty
ends, all real diameters and dimensions are retained.

This uses the proved bottom-volume nullity, not ambient atom-time nullity
pulled through a Dirac measure and not Proposition 7.5 or Remark 7.6 as
a premise. The result concerns complete REGULAR states only; it does not
eliminate grazing physical O-events, establish the prescribed physical
indicator, resolve unrelated event ties, or identify the two input signs.
Positive lowest layer remains necessary separately for the source positive
orthant interpretation; the real-domain equivalence itself does not need it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

-- Match the existing actual bottom-volume enumeration used in the nullity theorem.
attribute [local instance 2000] Fintype.ofFinite

/-- Simultaneously avoid prescribed real times at every original atom.
One almost-everywhere bottom condition controls ALL its regular extensions. -/
theorem ae_regularContact_avoids_atomTimes
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (excludedTimes : M.Atom → ℝ) :
    ∀ᵐ bottom ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)),
      ∀ state : Definition73AllEdgeRealAssociatedVariables d M,
        definition73BottomEndPhaseRestriction state.1 = bottom →
          (∀ atom : M.Atom,
            state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
          ∀ atom : M.Atom, state.2 atom ≠ excludedTimes atom := by
  have hperAtom : ∀ atom : M.Atom,
      ∀ᵐ bottom ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)),
        bottom ∉ definition73RegularTimeExtensionBottomSet presentations epsilon
          {times | times atom = excludedTimes atom} := by
    intro atom
    exact measure_eq_zero_iff_ae_notMem.mp
      (schedule.volume_definition73RegularTimeExtensionBottomSet_fixedTime
        hpath presentations epsilon atom (excludedTimes atom))
  have hsimultaneous := ae_all_iff.mpr hperAtom
  filter_upwards [hsimultaneous] with bottom hbottom
  intro state hboundary hregular atom hequal
  exact hbottom atom ⟨state, hboundary, hregular, hequal⟩

/-- Closed layer bounds may be replaced by the exact strict real source
bounds for every complete regular state at almost every ordinary bottom.
The strict parent inequalities remain identical on both sides. -/
theorem ae_regularContact_realAssociatedTimeDomain_iff_closedLayers
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    ∀ᵐ bottom ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)),
      ∀ state : Definition73AllEdgeRealAssociatedVariables d M,
        definition73BottomEndPhaseRestriction state.1 = bottom →
          (∀ atom : M.Atom,
            state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
          (state.2 ∈ definition73RealAssociatedTimeDomain layers tau ↔
            (∀ atom : M.Atom,
              (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) ≤ state.2 atom ∧
                state.2 atom ≤ ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)) ∧
            ∀ parent child : M.Atom, M.Parent parent child →
              state.2 child < state.2 parent) := by
  have hlower := schedule.ae_regularContact_avoids_atomTimes
    (d := d) hpath presentations epsilon
    (fun atom ↦ (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ))
  have hupper := schedule.ae_regularContact_avoids_atomTimes
    (d := d) hpath presentations epsilon
    (fun atom ↦ ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ))
  filter_upwards [hlower, hupper] with bottom hbottomLower hbottomUpper
  intro state hboundary hregular
  have hnotLower := hbottomLower state hboundary hregular
  have hnotUpper := hbottomUpper state hboundary hregular
  constructor
  · intro hstrict
    exact ⟨fun atom ↦ ⟨(hstrict.1 atom).1.le, (hstrict.1 atom).2.le⟩, hstrict.2⟩
  · rintro ⟨hclosed, hparent⟩
    refine ⟨?_, hparent⟩
    intro atom
    exact ⟨lt_of_le_of_ne (hclosed atom).1 (hnotLower atom).symm,
      lt_of_le_of_ne (hclosed atom).2 (hnotUpper atom)⟩

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
