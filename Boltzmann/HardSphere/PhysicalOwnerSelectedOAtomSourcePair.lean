module

public import Boltzmann.HardSphere.PhysicalOwnerSourceDeletedEdge
public import Boltzmann.HardSphere.PhysicalOwnerSelectedOAtomEquiv

/-!
# Full source-pair law for the physical owner selected-O-atom equivalence

The actual retained O-joined owner molecule and its canonical physical
BASE C-restriction remain distinct. The source-deleted-edge lift is the
unchanged supplied original source map, encoded in that base restriction.
The selected-O-atom equivalence targets the independently computed actual
physical local forest, not an O-atom image definition of the forest.

The full local source-pair law follows by decoding BOTH physical base raw
edges. The genuine base restriction decoder is injective. The full original
O-atom source-pair law and the exact ordered selected-pair reader identify
the decoded unordered pairs, so injectivity returns the required local law.
No injectivity of the supplied source map, serial creation-trace identity,
port ordering, endpoint-only surrogate, or new alignment premise is used.
The existing full physical split link remains explicit. This proves one
structural field, not a local retained boundary or any dynamical/operator
identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

namespace Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

variable {N ell s d : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
    {regular : Definition57PhysicalExactIsFRepresentative parameters ell s
      split.realization.retainedWithExternalRoots}
    (link : Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
      (d := d) split regular epsilon tau)
    (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot link.realization.retainedExactFAtRoot Hprev))

local notation "Base" => definition510Equation525PhysicalUnderlyingBase (Sigma.fst split.source)
local notation "Region" => link.retainedOwnerBaseRegion Hprev part
local notation "PhysicalBase" => link.physicalOwnerBaseMolecule Hprev part
local notation "OwnerM" => definition514ActualComponentOneLayerMolecule
  link.realization.retainedExactFAtRoot Hprev part
local notation "OwnerRestriction" => definition514ActualComponentRestriction
  link.realization.retainedExactFAtRoot Hprev part
local notation "BaseRestriction" => canonicalComponentRestrictionRealization
  (LabeledMolecule.wellFormed (definition510BaseLabeledMolecule Base)) Region

/-- The full actual owner O-atom pair maps to BOTH raw edges of its actual
physical local selected overlap. The equation is unordered, so it neither
chooses nor assumes a correspondence with an ordering of the atom's ports. -/
theorem physicalOwnerSelectedOAtom_source_pair
    (atom : (OwnerM).molecule.data.incidence.OAtom) :
    Sym2.map (fun endpoint : Definition57ExactClusterEdge OwnerM =>
      link.physicalOwnerSourceDeletedEdge Hprev part endpoint.2.1)
      (definition57ExactOAtomClusterEdgePair OwnerM ((OwnerM).layerOAtom atom)) =
      Sym2.mk
        (link.physicalOwnerSelectedOAtomEquiv Hprev part atom).1.1.1.1
        (link.physicalOwnerSelectedOAtomEquiv Hprev part atom).1.1.1.2 := by
  let decode : (PhysicalBase).data.incidence.Edge → (Base).1.data.incidence.Edge :=
    fun edge => ((BaseRestriction).edgeEquiv.symm edge).1
  have decodeInjective : Function.Injective decode := by
    intro first second equal
    apply (BaseRestriction).edgeEquiv.symm.injective
    exact Subtype.ext equal
  let pair := definition57ExactOAtomClusterEdgePair OwnerM ((OwnerM).layerOAtom atom)
  let selected := (link.physicalOwnerSelectedOAtomEquiv Hprev part atom).1
  let original := (link.realization.selectedOAtomEquiv
    ((OwnerRestriction).oAtomEquivSelectedSource atom).1).1
  have rawPair : (decode selected.1.1.1, decode selected.1.1.2) =
      (original.firstEdge, original.secondEdge) :=
    link.physicalOwnerSelectedOAtomEquiv_raw_pair Hprev part atom
  apply Sym2.map.injective decodeInjective
  calc
    Sym2.map decode (Sym2.map
        (fun endpoint : Definition57ExactClusterEdge OwnerM =>
          link.physicalOwnerSourceDeletedEdge Hprev part endpoint.2.1) pair) =
        Sym2.map (fun endpoint : Definition57ExactClusterEdge OwnerM =>
          link.realization.sourceDeletedEdge
            (definition57ExactClusterEdgeEmbeddingSelectedSource
              OwnerRestriction endpoint).2.1) pair := by
      rw [Sym2.map_map]
      apply congrArg (fun reader => Sym2.map reader pair)
      funext endpoint
      exact link.physicalOwnerSourceDeletedEdge_decode_endpoint Hprev part endpoint
    _ = Sym2.mk original.firstEdge original.secondEdge := by
      simpa only [link.retainedOwnerOAtomEquivSelectedInternal_apply Hprev part atom] using
        link.retainedOwnerOAtomEquivSelectedInternal_sourcePair Hprev part atom
    _ = Sym2.mk (decode selected.1.1.1) (decode selected.1.1.2) :=
      congrArg (fun edges : (Base).1.data.incidence.Edge × (Base).1.data.incidence.Edge =>
        Sym2.mk edges.1 edges.2) rawPair.symm
    _ = Sym2.map decode (Sym2.mk selected.1.1.1 selected.1.1.2) :=
      (Sym2.map_mk decode selected.1.1.1 selected.1.1.2).symm

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
