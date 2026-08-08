import Boltzmann.HardSphere.Remark513Equation532PhysicalChartCriterion
import Boltzmann.HardSphere.Remark513Equation532PhysicalDefinition511

/-!
# Family criterion for the physical equation-(5.32) charts

The physical chart sends particle label `j` to coordinate `j - 1`.
Physical-label preservation therefore transports that chart through the
value-preserving cast between the equal finite coordinate counts.  The
chart-compatibility families used for Definition-5.11 descent ask for the
stored molecule-data coordinate equivalence to be that same cast.

This file records the exact family-level criterion.  It is enough to quantify
normalization on the source representative: a physical labeled-molecule
isomorphism preserves the normalized complete label set in both directions.
No raw-index preservation, and hence no physical-chart compatibility, is
inferred from a physical isomorphism alone.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Raw-index preservation families -/

/-- On normalized exact regular representatives, every supplied physical
isomorphism induces the value-preserving cast on finite line coordinates.

Only source normalization is quantified.  Target normalization follows
canonically as a proposition from the physical isomorphism; no representative
or isomorphism is chosen by this predicate. -/
def Definition57ExactFEquation532PhysicalRawIndexPreservingFamily
    (parameters : Definition57Parameters) (ell s : ℕ) : Prop :=
  ∀ (source target : Definition57ExactF parameters ell s)
    (iso : PhysicalLabeledMoleculeIso source.1 target.1)
    (_sourceNormalized : Remark513NormalizedLabelSet source.1),
    iso.dataIso.lineFinEquiv =
      finCongr iso.dataIso.lineCount_eq.symm

/-- The corresponding raw finite-index criterion on normalized exact error
representatives. -/
def Definition57ExactFErrorEquation532PhysicalRawIndexPreservingFamily
    (parameters : Definition57Parameters) (ell s : ℕ) : Prop :=
  ∀ (source target : Definition57ExactFError parameters ell s)
    (iso : PhysicalLabeledMoleculeIso source.1 target.1)
    (_sourceNormalized : Remark513NormalizedLabelSet source.1),
    iso.dataIso.lineFinEquiv =
      finCongr iso.dataIso.lineCount_eq.symm

/-! ## Exact equivalence with chart compatibility -/

/-- The regular physical-chart compatibility family is exactly raw finite
index preservation on normalized source representatives. -/
theorem
    definition57ExactFEquation532PhysicalChartCompatibleFamily_iff_rawIndexPreserving
    (parameters : Definition57Parameters) (ell s : ℕ) :
    Definition57ExactFEquation532PhysicalChartCompatibleFamily
        parameters ell s ↔
      Definition57ExactFEquation532PhysicalRawIndexPreservingFamily
        parameters ell s := by
  constructor
  · intro compatibleFamily source target iso sourceNormalized
    have targetNormalized : Remark513NormalizedLabelSet target.1 :=
      (remark513NormalizedLabelSet_physicalIso_iff iso).2 sourceNormalized
    exact
      (remark513PhysicalNormalizedLineLabelingCompatible_iff_lineFinEquiv_eq_finCongr
        iso sourceNormalized targetNormalized).1
        (compatibleFamily source target iso sourceNormalized targetNormalized)
  · intro rawIndexPreserving source target iso sourceNormalized targetNormalized
    exact
      (remark513PhysicalNormalizedLineLabelingCompatible_iff_lineFinEquiv_eq_finCongr
        iso sourceNormalized targetNormalized).2
        (rawIndexPreserving source target iso sourceNormalized)

/-- The error physical-chart compatibility family has the same exact
raw-index characterization. -/
theorem
    definition57ExactFErrorEquation532PhysicalChartCompatibleFamily_iff_rawIndexPreserving
    (parameters : Definition57Parameters) (ell s : ℕ) :
    Definition57ExactFErrorEquation532PhysicalChartCompatibleFamily
        parameters ell s ↔
      Definition57ExactFErrorEquation532PhysicalRawIndexPreservingFamily
        parameters ell s := by
  constructor
  · intro compatibleFamily source target iso sourceNormalized
    have targetNormalized : Remark513NormalizedLabelSet target.1 :=
      (remark513NormalizedLabelSet_physicalIso_iff iso).2 sourceNormalized
    exact
      (remark513PhysicalNormalizedLineLabelingCompatible_iff_lineFinEquiv_eq_finCongr
        iso sourceNormalized targetNormalized).1
        (compatibleFamily source target iso sourceNormalized targetNormalized)
  · intro rawIndexPreserving source target iso sourceNormalized targetNormalized
    exact
      (remark513PhysicalNormalizedLineLabelingCompatible_iff_lineFinEquiv_eq_finCongr
        iso sourceNormalized targetNormalized).2
        (rawIndexPreserving source target iso sourceNormalized)

/-! ## Direct projections -/

/-- A regular raw-index family supplies the existing physical-chart family
without any additional choice or compatibility hypothesis. -/
theorem
    Definition57ExactFEquation532PhysicalRawIndexPreservingFamily.chartCompatible
    {parameters : Definition57Parameters} {ell s : ℕ}
    (rawIndexPreserving :
      Definition57ExactFEquation532PhysicalRawIndexPreservingFamily
        parameters ell s) :
    Definition57ExactFEquation532PhysicalChartCompatibleFamily
      parameters ell s :=
  (definition57ExactFEquation532PhysicalChartCompatibleFamily_iff_rawIndexPreserving
    parameters ell s).2 rawIndexPreserving

/-- The analogous projection for the exact error family. -/
theorem
    Definition57ExactFErrorEquation532PhysicalRawIndexPreservingFamily.chartCompatible
    {parameters : Definition57Parameters} {ell s : ℕ}
    (rawIndexPreserving :
      Definition57ExactFErrorEquation532PhysicalRawIndexPreservingFamily
        parameters ell s) :
    Definition57ExactFErrorEquation532PhysicalChartCompatibleFamily
      parameters ell s :=
  (definition57ExactFErrorEquation532PhysicalChartCompatibleFamily_iff_rawIndexPreserving
    parameters ell s).2 rawIndexPreserving

end

end Boltzmann.HardSphere
