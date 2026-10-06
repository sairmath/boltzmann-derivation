module

public import Boltzmann.Molecule.AllLineAtomPrefixOriginalLayers
public import Boltzmann.Molecule.AllLineAtomPrefixRegularState
public import Boltzmann.Molecule.Definition73RegularClockCoordinates
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Exact prefix restriction, clock change and ORIGINAL-bounds time domain

Locked source: arXiv:2408.07818v3, Definitions 3.1(1a),(2),(5c),
7.3(1),(3) and 8.1(3), with Remark 7.4(1), printed pages 25--26,
64--65 and 67--68. Literal associated-state restriction to the actual
all-line raw prefix commutes with simultaneous inverse clock change.
Every retained edge reads its original coordinate. Every synthetic empty
edge reads its original line's actual original bottom phase on BOTH sides
of the equality, so that coordinate is transported as well.

The restricted time tuple stays in the whole real associated domain for
the FULL ORIGINAL layer bounds and literal original atom layers. Actual
target parents reflect to original parents. Original time injectivity
also restricts to the actual inverse-named retained atom carrier.

All three statements hold without descendant closure or a target path,
layer-well-formedness or contact premise. The source well-formedness
parameter is the one already used by the actual state restriction to
select each original bottom end. No dimension or diameter restriction
is added. These are original-bounds statements, not clock invariance of
the fixed domain D, shortened Footnote 6 layers, a volume identity or a
history oracle. Empty selections and every original particle line remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- Restriction commutes with inverse clock change on every actual edge
and time coordinate, including the original bottom phase of each synthetic
empty edge. The real origin is arbitrary and is shared on both carriers. -/
theorem allLineAtomPrefixRealAssociatedState_clockOrigin_symm
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data) (origin : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    data.allLineAtomPrefixRealAssociatedState hWF selected
        ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm state) =
      (definition73AllEdgeClockOriginMeasurableEquiv origin).symm
        (data.allLineAtomPrefixRealAssociatedState hWF selected state) := by
  apply Prod.ext
  · funext namedEdge
    change (data.allLineAtomPrefixRealAssociatedState hWF selected
        ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm state)).1 namedEdge =
      Kinetic.freeTransport origin
        ((data.allLineAtomPrefixRealAssociatedState hWF selected state).1 namedEdge)
    obtain ⟨edge, rfl⟩ :=
      (data.allLineAtomPrefixEdgeEquivIdentity selected).surjective namedEdge
    cases edge with
    | inl retained =>
        exact (data.allLineAtomPrefixRealAssociatedState_retained hWF selected _ retained).trans
          (congrArg (Kinetic.freeTransport origin)
            (data.allLineAtomPrefixRealAssociatedState_retained hWF selected state retained).symm)
    | inr line =>
        exact (data.allLineAtomPrefixRealAssociatedState_synthetic hWF selected _ line).trans
          (congrArg (Kinetic.freeTransport origin)
            (data.allLineAtomPrefixRealAssociatedState_synthetic hWF selected state line).symm)
  · rfl

/-- Exact atom-layer and time readers preserve the WHOLE original-bounds
real domain, with its same strict parent inequalities and no total sector. -/
theorem allLineAtomPrefixRealAssociatedState_mem_originalBoundsRealDomain
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    (data.allLineAtomPrefixRealAssociatedState hWF selected state).2 ∈
      definition73RealAssociatedTimeDomain
        (data.allLineAtomPrefixOriginalBoundsLayerData selected) tau := by
  constructor
  · intro atom
    exact hD.1 ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1
  · intro parent child relation
    exact hD.2 _ _
      (data.allLineAtomPrefixRawIncidence_parent_decode selected parent child relation)

/-- The actual retained atom-time tuple inherits original injectivity;
there is no new assumption about target clocks or a chosen atom order. -/
theorem allLineAtomPrefixRealAssociatedState_time_injective
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hinjective : Function.Injective state.2) :
    Function.Injective (data.allLineAtomPrefixRealAssociatedState hWF selected state).2 := by
  intro first second equal
  apply (data.allLineAtomPrefixAtomEquivIdentity selected).symm.injective
  apply Subtype.ext
  exact hinjective equal

end

end Boltzmann.Molecule.MoleculeData
