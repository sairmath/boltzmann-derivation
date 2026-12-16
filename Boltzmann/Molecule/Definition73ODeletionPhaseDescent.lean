module

public import Boltzmann.Molecule.Definition75UpperRepresentativePhaseTransport
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases

/-!
# Actual O-deletion preserves every original regular edge phase

Locked source: arXiv:2408.07818v3, Definitions 3.10--3.11,
Definition 7.3(2)(b), equation (7.4), and Remark 7.4(1), printed
pages 28--29 and 64--65. The two original edges on each serial O-strand
have the same virtual phase. Therefore the existing actual deletion
transport, which selects the upper representative of each spliced strand,
also reads the original phase of each excluded lower edge.

The first theorem proves the reader for EVERY source edge under the
certified deletion's actual edge map. The second specializes it to the
actual bottom-end equivalence, retaining empty ends and all existing end
statuses. The source line-path certificate is derived from the deletion;
there is no supplied target phase or bottom alignment.

All real diameters, natural dimensions and original real atom times remain
unchanged. No time order, time injectivity, nonnegative-time, fullness or
positive-diameter hypothesis is added. These are pointwise phase identities,
not trajectory preservation, target regularity, a measure transport,
grazing nullity, prescribed dynamics or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Classical

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- The actual upper-representative transport descends the original phase
on every deletion fiber, including both original lower representatives. -/
theorem upperRepresentativePhaseTransport_apply_edgeMap_of_regular
    (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (edge : source.incidence.Edge) :
    deletion.upperRepresentativePhaseTransport state.1 (deletion.edgeMap edge) =
      state.1 edge := by
  have hpath := deletion.sourceWellFormed.linePathWellFormed
  by_cases first : edge = deletion.site.first.lower
  · rw [first, deletion.edgeMap_first_lower,
      deletion.upperRepresentativePhaseTransport_firstReplacement]
    exact (hpath.definition73EdgePhase_eq_of_regular_oSerialNext
      presentations epsilon state hregular
      (deletion.site.first.oSerialNext deletion.site.isO)).symm
  · by_cases second : edge = deletion.site.second.lower
    · rw [second, deletion.edgeMap_second_lower,
        deletion.upperRepresentativePhaseTransport_secondReplacement]
      exact (hpath.definition73EdgePhase_eq_of_regular_oSerialNext
        presentations epsilon state hregular
        (deletion.site.second.oSerialNext deletion.site.isO)).symm
    · exact deletion.upperRepresentativePhaseTransport_apply_edgeMap state.1
        ⟨edge, first, second⟩

/-- The literal target bottom end reads the phase of its corresponding
original bottom end under the actual certified bottom-end equivalence. -/
theorem upperRepresentativePhaseTransport_bottomEndEquiv_of_regular
    (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (endEdge : source.incidence.BottomEnd) :
    deletion.upperRepresentativePhaseTransport state.1
        (deletion.bottomEndEquiv endEdge).1 = state.1 endEdge.1 := by
  rw [deletion.bottomEndEquiv_edge]
  exact deletion.upperRepresentativePhaseTransport_apply_edgeMap_of_regular
    presentations epsilon state hregular endEdge.1

end

end Boltzmann.Molecule.ODeletion
