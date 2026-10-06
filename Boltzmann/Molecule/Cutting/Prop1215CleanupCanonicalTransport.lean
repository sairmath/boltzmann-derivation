module

public import Boltzmann.Molecule.Cutting.Prop1217ActualUDReductionTransport
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoNextAnchor

/-!
# Canonical structure and the exact upper count after actual component cleanup

Source: Proposition 12.15(3a)--(3b) and Reduction 2, printed pp.147--151.
The actual zero-component cleanup retains the whole original upper carrier
and preserves the forms and degrees of every survivor. These concrete output
equalities prove canonical structure on the literal restricted partition and
preserve the full-upper-component count exactly. No output canonical or count
certificate is supplied. The lower classification is not recomputed.

The finite cleanup producer supplies the inputs below. The remaining lower
alternative, connection count and prefix/residual alignment are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence} {hbond : M.BondOrientationWellFormed}

/-- The actual cleanup's survivor equalities retain canonical structure and
the identical full upper-component count on the literal restricted state. -/
theorem q1215_cleanupCanonicalTransport
    (U : M.proposition1217UD) (canonical : M.proposition1217IsCanonicalUD hbond U)
    {T : Finset M.Atom} (subset : T ⊆ U.state) (keep : U.upper ⊆ T)
    (forms : ∀ p : M.Port, M.portAtom p ∈ T →
      M.portForm T p = M.portForm U.state p)
    (degrees : ∀ n ∈ T, M.degreeIn T n = M.degreeIn U.state n) :
    (U.restrictTo T subset).upper = U.upper ∧
      M.proposition1217IsCanonicalUD hbond (U.restrictTo T subset) ∧
      M.proposition1217FullComponentNumber (U.restrictTo T subset) =
        M.proposition1217FullComponentNumber U := by
  classical
  refine ⟨Finset.inter_eq_left.mpr keep, ?_, ?_⟩
  · refine ⟨⟨M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left canonical.1.1,
      M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left canonical.1.2.1,
      ?_, ?_, p1218_noReverse_restrictTo subset canonical.1.2.2.2.2⟩, ?_, ?_⟩
    · intro a ha
      change M.degreeIn T a ≠ 2
      rw [degrees a (Finset.mem_inter.mp ha).2]
      exact canonical.1.2.2.1 a (Finset.mem_inter.mp ha).1
    · intro a ha
      change M.degreeIn T a ≠ 2
      rw [degrees a (Finset.mem_inter.mp ha).2]
      exact canonical.1.2.2.2.1 a (Finset.mem_inter.mp ha).1
    · intro p hp hC hside
      change M.portForm T p ≠ .nonemptyEnd .fixed
      rw [forms p (Finset.mem_inter.mp hp).2]
      exact canonical.2.1 p (Finset.mem_inter.mp hp).1 hC hside
    · intro p hp hC hside
      change M.portForm T p ≠ .nonemptyEnd .fixed
      rw [forms p (Finset.mem_inter.mp hp).2]
      exact canonical.2.2 p (Finset.mem_inter.mp hp).1 hC hside
  · change Nat.card {c : M.BondComponent (U.upper ∩ T) //
        ∀ a ∈ M.componentOfClass (U.upper ∩ T) c, M.degreeIn T a = 4} =
      Nat.card {c : M.BondComponent U.upper //
        ∀ a ∈ M.componentOfClass U.upper c, M.degreeIn U.state a = 4}
    rw [Finset.inter_eq_left.mpr keep]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro c
    constructor
    · intro full a ha
      rw [← degrees a (keep (M.componentOfClass_subset U.upper c ha))]
      exact full a ha
    · intro full a ha
      rw [degrees a (keep (M.componentOfClass_subset U.upper c ha))]
      exact full a ha

/-- Consume the source UD object directly, retaining its original finite
full-component counter rather than requiring a target canonical/count record. -/
theorem q1217_udSource_cleanupCanonicalTransport (U : M.UDMolecule hbond)
    {T : Finset M.Atom} (subset : T ⊆ U.carrier) (keep : U.up ⊆ T)
    (forms : ∀ p : M.Port, M.portAtom p ∈ T → M.portForm T p = M.portForm U.carrier p)
    (degrees : ∀ n ∈ T, M.degreeIn T n = M.degreeIn U.carrier n) :
    (U.toProposition1217UD.restrictTo T subset).upper = U.up ∧
      M.proposition1217IsCanonicalUD hbond (U.toProposition1217UD.restrictTo T subset) ∧
      M.proposition1217FullComponentNumber (U.toProposition1217UD.restrictTo T subset) =
        U.fullUpComponentNumber := by
  obtain ⟨upper, canonical, full⟩ := q1215_cleanupCanonicalTransport
    U.toProposition1217UD (q1217_udSource_canonical U) subset keep forms degrees
  exact ⟨upper, canonical, full.trans (q1217_udSource_fullComponentNumber U)⟩

end Boltzmann.Molecule.RawIncidence
