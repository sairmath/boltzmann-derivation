module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPostL1Assembly
public import Boltzmann.HardSphere.Proposition512Equation536PhysicalActualErrorPaperRootMajorant

/-!
# Where the paper-root and generic actual-error sector families meet

The generic and paper-root presentations of the equation-(5.33) actual error
are built by the same post-`L1` orbit construction applied to the same
post-`L1` output, and differ only in which sector family that output is taken
of.  This module pins down exactly where the two agree and where they do not.

They agree from the sector-boundary level onwards.  The paper-root sector
family is the generic ambient-source sector family of the sector boundaries
that the paper-root data produces, and that identity is definitional.

They do not agree below it.  The generic Tonelli assembly stores a
`Definition536Equation517PhysicalActualErrorMajorantBoundaryFamily`, whose
members are full-flow majorant boundaries carrying the complete complementary
flow at `parameters.tau`.  The paper-root assembly instead stores a
support-only paper-root majorant with an exact finite enumeration of the
realized complement fiber, together with a separate full-flow bridge.  Turning
the paper-root data into a generic assembly would therefore require
manufacturing a full-flow majorant boundary, which is precisely the object the
paper-root refactor was designed not to need; and indeed the existing adapters
run the other way, producing paper-root assemblies rather than generic ones.

So the two error presentations cannot be identified by a sector-family
rewriting alone.  What would connect them is a full-flow majorant boundary
family derived from the paper-root majorants and the full-flow bridge, which is
not available and is not constructed here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false

noncomputable section

/-- The paper-root sector family is the generic ambient-source sector family of
the sector boundaries produced by the paper-root data.

Everything downstream of the sector-boundary level therefore coincides between
the two presentations; only the majorant level differs. -/
theorem definition536Equation517PhysicalActualErrorPaperRootSectorFamily_eq_ofAmbientSource
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (majorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks)
    (fullFlow :
      Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
        realizedSupport majorants) :
    definition536Equation517PhysicalActualErrorPaperRootSectorFamily sources
        unsignedBlocks realizedSupport majorants fullFlow =
      definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource
        sources unsignedBlocks
        (fun M support k ↦
          definition536Equation517PhysicalActualErrorPaperRoot_toSectorBoundary
            (realizedSupport M support k)
            (majorants M support k (realizedSupport M support k))
            (fullFlow M support k)) :=
  rfl

end

end Boltzmann.HardSphere
