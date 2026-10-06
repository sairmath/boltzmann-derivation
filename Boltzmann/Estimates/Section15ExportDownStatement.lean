module

public import Boltzmann.Estimates.Section15ExportDownProducer
public import Boltzmann.Molecule.Cutting.Section15ExportDownWordNativeSource
public import Boltzmann.Estimates.Section15SuppliedClassRateExports
public import Boltzmann.Estimates.Section15QuantitativeTreeDownStatement

/-!
# Section 15 DOWN exports: the DOWN branch statement with the per-leaf facts

Source: arXiv:2408.07818v3, printed page 178, proof of Proposition 6.3
assuming Proposition 15.1, Case 2 ("first cut `Mℓ` as free, then cut it using
Proposition 15.1, then cut `M<ℓ` using DOWN"), Proposition 15.1 (printed
p. 177), Proposition 15.10(2) (printed p. 185: "all {33B} molecules are good"),
the lower gaps (9.23) of Proposition 9.3(2) (printed pp. 78–82) and the per-leaf
(9.81) of Section 9.2 (printed p. 90); Definition 1.6(3) (printed p. 14:
`Γ = Γ(d)` is fixed large depending only on `d`).

`downBranchExportedProducer_of_constants` is the twin of
`downBranchProducer_of_constants`, with the same constants, premises and proof,
except that Proposition 15.1 on each profile cell of the E-word core is
`section15WordComponent_native_gain_strong` (the full (9.23) gaps on every
`{33B}` leaf of the same native tree), and the output is
`DownExport.branchOutput`, whose word carries `WordPerLeafExports`:
the `{33B}` separation on GAIN's goodness restriction (`DownExport.separated`)
and no deletion prefix splicing an empty end (`DownExport.traces`).

`downBranchExportedStatement` is the twin of `downBranchStatement`: the
case base `2^82` before `L`; per `L` the constants `downConstants` and
`ε₀ = e⁻¹`; the only relation is `Γ ≥ section15GammaThreshold d`. It
discharges the named hypothesis `DownBranchExportedStatement` of the supplied
class rate.

Nonclaims: nothing about the artificial-root branch, the selection, the
Section 9.2 rate or Proposition 6.3 is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval
open Boltzmann.Estimates.Section15SuppliedClassRateExports

noncomputable section
attribute [local instance] Classical.propDecidable

/-- **The DOWN branch producer with the per-leaf facts** (page 178, Case 2,
(15.5)): exactly `DownBranchExportedProducer` of the supplied class rate, for
every `L` and `ε₀`, when `Γ` is above the Proposition 15.1 threshold
`section15GammaThreshold d` and the case base is at least `2^82`. The output is
`DownExport.branchOutput`, the DOWN sequence on the strong-chosen native trees;
its word carries `WordPerLeafExports` (`DownExport.separated`,
`DownExport.traces`). -/
theorem downBranchExportedProducer_of_constants (d Gamma L : ℕ) (constants : Constants)
    (epsilonZero : ℝ) (gammaLarge : section15GammaThreshold d ≤ Gamma)
    (caseBaseLarge : (2 : ℝ) ^ 82 ≤ constants.caseBase) :
    DownBranchExportedProducer d Gamma L constants epsilonZero := by
  intro parameters _ _ sameGamma _ ell source qualified large links provenance input _
  obtain ⟨prov⟩ := provenance
  have hfullS : source.molecule.data.IsFull := source_isFull_of_removal source input.full
  have hCS : source.molecule.data.incidence.IsCAtomSet
      (TopMolecule.topAtoms source.molecule.data) := qualified.1.top.2.1
  have hN := prov.core_wellFormed
  have hC := prov.core_isCMolecule hCS
  -- the rank window of Proposition 15.1
  have hrank : (Gamma : ℤ) < prov.core.incidence.recollisionNumber hN.bondOrientation
        Finset.univ ∧
      prov.core.incidence.recollisionNumber hN.bondOrientation Finset.univ ≤ 2 * (Gamma : ℤ) := by
    rw [prov.core_recollisionNumber hN.bondOrientation, ← sameGamma]
    refine ⟨large, ?_⟩
    have htop := qualified.1.top.2.2.2.1
    push_cast at htop
    exact htop
  have hgain : ∀ P : prov.core.incidence.Section15CombinedProfile hN.bondOrientation,
      Section15NativeCellGainStrong prov.core d parameters.epsilon
        (coreSupport hN.bondOrientation parameters.epsilon P) := fun P =>
    Section15.section15WordComponent_native_gain_strong prov.certificate prov.regular prov.ell
      prov.ellPositive prov.tau prov.queryBound prov.noTerminal
      Section15.subintervalSubsystemBFKInput prov.component P _
      (coreSupport_subset hN.bondOrientation parameters.epsilon P)
      (coreSupport_ordered hN.bondOrientation parameters.epsilon P) Gamma
      (section15_gammaLarge_of_threshold_le gammaLarge) hrank
  -- the core and the top layer of `M°` have atoms
  have hNne : (Finset.univ : Finset prov.core.incidence.Atom) ≠ ∅ := by
    intro hempty
    have hzero : prov.core.incidence.recollisionNumber hN.bondOrientation Finset.univ = 0 := by
      rw [hempty]
      simp [RawIncidence.recollisionNumber, RawIncidence.bondNumberWithin,
        RawIncidence.bondsWithin, RawIncidence.toy_bondComponentNumber_empty]
    have hpos := hrank.1
    rw [hzero] at hpos
    omega
  have hT : (TopMolecule.topAtoms (removal source).molecule.data).Nonempty := by
    obtain ⟨a, _⟩ := Finset.nonempty_iff_ne_empty.mpr hNne
    exact ⟨_, (prov.coreBase hfullS hCS).atomOf_mem a⟩
  -- DOWN on `M<ℓ` of `M°`
  have clauses := removal_truncationCountClauses source (parameters.fParameters ell)
    qualified.1 (Or.inr large)
  obtain ⟨run, hstart, hremaining, hcount, -, hshapes, hfour⟩ :=
    DownBranch.belowTop_legacyRun_count (removal source).molecule.data
      (removal source).molecule.wellFormed input.full (removal_noTwoOvSegments source links.1) Unit
      (parameters.fParameters ell) (fun layer below => clauses.lowerB layer (clauses.highest ▸ below))
      clauses.lifespans clauses.top
  have logOne : 1 ≤ |Real.log parameters.epsilon| :=
    le_trans (by exact_mod_cast parameters.A_positive parameters.L le_rfl)
      parameters.A_terminal_cast_le_log
  refine ⟨DownExport.branchOutput (prov.coreBase hfullS hCS) hN hC input.full hN.bondOrientation
    hgain run constants input hT hNne hstart hremaining prov.core_noLinks
    (prov.coreBase_layerShift hfullS hCS) hshapes hfour hcount caseBaseLarge logOne, ?_⟩
  exact ⟨fun leaf => DownExport.separated (prov.coreBase hfullS hCS) hN hC input.full
      hN.bondOrientation hgain run hT hNne hstart hremaining input hshapes leaf,
    fun leaf => DownExport.traces (prov.coreBase hfullS hCS) hN hC input.full hN.bondOrientation
      hgain run leaf⟩


end
end Boltzmann.Estimates.Section15QuantitativeTree

namespace Boltzmann.Estimates.Section15QuantitativeTreeAssembly

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeTree
open Boltzmann.Estimates.Section15SuppliedClassRateExports

noncomputable section

/-- **The DOWN branch with its constants and the per-leaf facts**: the case base
`2^82` before `L`, and for every `L` the constants `downConstants` and
`ε₀ = e⁻¹`. The named hypothesis `DownBranchExportedStatement` of the supplied
class rate, for every `Γ` at least the Proposition 15.1 threshold. -/
theorem downBranchExportedStatement (d Gamma : ℕ)
    (gammaLarge : section15GammaThreshold d ≤ Gamma) : DownBranchExportedStatement d Gamma :=
  ⟨2 ^ 82, one_le_pow₀ (by norm_num), fun L =>
    ⟨downConstants, rfl, Real.exp (-1), Real.exp_pos _, Real.exp_le_one_iff.mpr (by norm_num),
      downBranchExportedProducer_of_constants d Gamma L downConstants _ gammaLarge le_rfl⟩⟩

end

end Boltzmann.Estimates.Section15QuantitativeTreeAssembly
