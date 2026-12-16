module

public import Boltzmann.Estimates.Section14TErrorZeroClassRate
public import Boltzmann.Molecule.Section14TErrorInputIntegral
public import Boltzmann.Molecule.MixedFixedRootCompositionTopFixedLaw
public import Boltzmann.Kinetic.BolNorm

/-!
# `T^err` classes with a positive-`rho` source: the deletion comparison (node B6a)

Locked arXiv:2408.07818v3, Section 14.3 (printed pp. 175--177), the error case
of Point 5: "If `rho(M') > 0` ...". An error molecule `M ∈ T^err` is an exact
`T` source `M'` with one inserted O-atom joining two of its edges
(`ExactDefinition320TErrorGeneration`), so `|M| = |M'| + 1` and
`rho(M) = rho(M') + 1`. Deleting the inserted O-atom bounds the error's own-root
mass by the source's at every root phase; when `rho(M') > 0` the source's own
(14.28) bound then pays the error class.

## What is proved

* `singleRootClassMass_error_le_source`: at EVERY root phase, the single-root
  class mass of the error representative (with the certificates of its
  generation) is at most the single-root class mass of its exact `T` source
  (with the exact-`T` certificates). Epsilon factors are included: both root
  boundaries carry the same literal epsilon factor
  (`ExactDefinition320TErrorGeneration.section14_error_epsilonFactor`). The two
  root charts `freeTransport (-(ellHi tau))` agree because the creation keeps
  the layer bounds. The kernels `K_B` are the retained fixed-top kernels of the
  root boundaries (`section14TopFixedKernel_eq`), on which the proved every-root
  deletion comparison `section14_retained_inputQ_lintegral_le` acts.
* `singleRootClassMass_error_bolNorm_le_source`: the same in every Bol norm.
* `singleRootClassMass_error_eq_zero_of_source_not_noTwo`: a source violating
  NoTwo has zero mass at every root phase, hence so has the error.
* The source/error relations used by the rate: equal layer bounds
  (`error_layers_bounds_eq`, `error_ellHi_eq`), `ellHi = ellLo = ell` for the
  source, `|M| = |M'| + 1` (`error_atomCount_eq`), the natural `rho` relation
  `rho(M) = rho(M') + 1` (`error_recollisionNumber_toNat_eq`), and an atom in
  every source with positive `rho` (`source_hasAtom_of_recollisionNumber_pos`).

## Nonclaims

No rate, count or piece bound is proved or assumed here. The comparison needs a
measurable density; the covered layer factors are measurable by construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14TErrorPositiveClassRate

open Classical MeasureTheory
open Boltzmann.Molecule
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open Boltzmann.Estimates.Section14TErrorZeroClassRate
open scoped ENNReal NNReal

noncomputable section

variable {p : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
  (g : ExactDefinition320TErrorGeneration p M)

/-! ## Source and error statistics -/

/-- The O-creation keeps the layer bounds: the error and its source have the
same layer interval. -/
theorem error_layers_bounds_eq : M.data.layers.bounds = g.source.data.layers.bounds :=
  g.created.creation.bounds_eq

/-- The error and its source have the same top layer, hence the same root
chart `freeTransport (-(ellHi tau))`. -/
theorem error_ellHi_eq : M.data.layers.bounds.ellHi = g.source.data.layers.bounds.ellHi := by
  rw [error_layers_bounds_eq g]

/-- The exact `T` source lies in the single layer `ell` of the parameters. -/
theorem source_ellHi_eq : g.source.data.layers.bounds.ellHi = p.ell :=
  g.source_isExactT.2.1

/-- The exact `T` source's lowest layer is `ell ≥ 1`. -/
theorem source_lowest : 1 ≤ g.source.data.layers.bounds.ellLo := by
  rw [g.source_isExactT.1]
  exact p.ell_positive

/-- The O-creation adds exactly one atom: `|M| = |M'| + 1`. -/
theorem error_atomCount_eq :
    M.data.incidence.atomCount = g.source.data.incidence.atomCount + 1 :=
  g.section14_data.2.2.1

/-- The natural recollision numbers (Definition 3.13's `rho`, as natural
numbers) satisfy `rho(M) = rho(M') + 1`. -/
theorem error_recollisionNumber_toNat_eq :
    (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ).toNat =
      (g.source.data.incidence.recollisionNumber g.source.wellFormed.bondOrientation
        Finset.univ).toNat + 1 := by
  have read := g.section14_data.2.2.2
  have nonnegative := g.source.data.incidence.recollisionNumber_nonneg
    g.source.wellFormed.bondOrientation Finset.univ
  rw [read]
  omega

/-- A source with positive `rho` has an atom: by the connected Euler count
`rho = |M'| - #lines + 1` and the root line, `|M'| ≥ #lines ≥ 1`. -/
theorem source_hasAtom_of_recollisionNumber_pos
    (positive : 0 < g.source.data.incidence.recollisionNumber g.source.wellFormed.bondOrientation
      Finset.univ) :
    Nonempty g.source.data.incidence.Atom := by
  have euler := LabeledMolecule.section14_connected_rho_card g.source
    (g.source.section14RootLine g.source_isExactT.2.2.2.1)
    (section14_exact_T_connected g.source_isExactT)
  have lines : 0 < g.source.data.incidence.lineCount :=
    (Nat.zero_le _).trans_lt (g.source.section14RootLine g.source_isExactT.2.2.2.1).val.isLt
  have atoms : 0 < g.source.data.incidence.atomCount := by omega
  exact ⟨⟨⟨0, atoms⟩⟩⟩

/-! ## The deletion comparison of the single-root class masses -/

variable (hasAtom : Nonempty g.source.data.incidence.Atom)

/-- **The error mass is at most the source mass at EVERY root phase.** The
single-root class mass of the error representative, with the certificates of
its generation, is at most the single-root class mass of the exact `T` source,
with the exact-`T` certificates: the same literal epsilon factor, the literal
(14.1) integrands, the kernels `K_B` (the retained fixed-top kernels of the two
root boundaries) and the same root chart. -/
theorem singleRootClassMass_error_le_source {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (density : PhasePoint d → ℝ) (measurableDensity : Measurable density)
    (phase : PhasePoint d) :
    singleRootClassMass M g.section14_unique_root g.section14_connected g.section14_data.1 epsilon tau
        density phase ≤
      singleRootClassMass g.source g.source_isExactT.2.2.2.1
        (section14_exact_T_connected g.source_isExactT) hasAtom epsilon tau density phase := by
  let E := M.section14RootBoundary g.section14_unique_root g.section14_connected g.section14_data.1
  let S := g.source.section14RootBoundary g.source_isExactT.2.2.2.1
    (section14_exact_T_connected g.source_isExactT) hasAtom
  have chart : ((M.data.layers.bounds.ellHi : ℕ) : ℝ) =
      ((g.source.data.layers.bounds.ellHi : ℕ) : ℝ) := by
    rw [error_ellHi_eq g]
  have comparison := g.section14_retained_inputQ_lintegral_le hasAtom
    E.wellFormed.parentAcyclic.definition73AtomLinearization
    S.wellFormed.parentAcyclic.definition73AtomLinearization
    M.wellFormed.definition73AtomBranchPresentationFamily
    g.source.wellFormed.definition73AtomBranchPresentationFamily positive
    (Kinetic.freeTransport (-((g.source.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) phase)
    tau density measurableDensity
  unfold singleRootClassMass
  rw [section14TopFixedKernel_eq M g.section14_unique_root g.section14_connected g.section14_data.1 d
      positive E.wellFormed.parentAcyclic.definition73AtomLinearization
      (fun atom => M.section14RootBoundaryPresentationEquiv g.section14_unique_root
        g.section14_connected g.section14_data.1 atom
        (M.wellFormed.definition73AtomBranchPresentationFamily atom)),
    section14TopFixedKernel_eq g.source g.source_isExactT.2.2.2.1
      (section14_exact_T_connected g.source_isExactT) hasAtom d positive
      S.wellFormed.parentAcyclic.definition73AtomLinearization
      (fun atom => g.source.section14RootBoundaryPresentationEquiv g.source_isExactT.2.2.2.1
        (section14_exact_T_connected g.source_isExactT) hasAtom atom
        (g.source.wellFormed.definition73AtomBranchPresentationFamily atom)),
    ← M.section14RootBoundary_epsilonFactor g.section14_unique_root g.section14_connected
      g.section14_data.1 d epsilon,
    ← g.source.section14RootBoundary_epsilonFactor g.source_isExactT.2.2.2.1
      (section14_exact_T_connected g.source_isExactT) hasAtom d epsilon, chart]
  refine le_of_eq_of_le ?_ (comparison.trans_eq ?_)
  · congr 1
    refine lintegral_congr fun state => ?_
    rw [M.section14RootBoundary_inputQ g.section14_unique_root g.section14_connected g.section14_data.1
      tau density state]
  · congr 1
    refine lintegral_congr fun state => ?_
    rw [g.source.section14RootBoundary_inputQ g.source_isExactT.2.2.2.1
      (section14_exact_T_connected g.source_isExactT) hasAtom tau density state]

/-- **The comparison in every Bol norm** (the ordinary supremum over all root
phases, no exceptional set). -/
theorem singleRootClassMass_error_bolNorm_le_source {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (density : PhasePoint d → ℝ) (measurableDensity : Measurable density)
    (beta : ℝ) :
    Kinetic.bolNorm beta (singleRootClassMass M g.section14_unique_root g.section14_connected
        g.section14_data.1 epsilon tau density) ≤
      Kinetic.bolNorm beta (singleRootClassMass g.source g.source_isExactT.2.2.2.1
        (section14_exact_T_connected g.source_isExactT) hasAtom epsilon tau density) :=
  Kinetic.bolNorm_mono fun phase =>
    singleRootClassMass_error_le_source g hasAtom positive tau density measurableDensity phase

include hasAtom in
/-- A source violating NoTwo has zero single-root class mass at every root
phase, so the error mass vanishes there too. -/
theorem singleRootClassMass_error_eq_zero_of_source_not_noTwo {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (density : PhasePoint d → ℝ)
    (measurableDensity : Measurable density)
    (failure : ¬ g.source.data.incidence.NoTwoOvSegments) (phase : PhasePoint d) :
    singleRootClassMass M g.section14_unique_root g.section14_connected g.section14_data.1 epsilon tau
      density phase = 0 := by
  have zero := singleRootClassMass_eq_zero_of_not_noTwo g.source g.source_isExactT.2.2.2.1
    (section14_exact_T_connected g.source_isExactT) hasAtom hd positive (source_lowest g) tau density
    failure phase
  exact le_antisymm ((singleRootClassMass_error_le_source g hasAtom positive tau density
    measurableDensity phase).trans_eq zero) zero_le

end

end Boltzmann.Estimates.Section14TErrorPositiveClassRate
