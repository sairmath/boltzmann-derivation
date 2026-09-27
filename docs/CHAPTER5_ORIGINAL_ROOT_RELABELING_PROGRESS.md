# Chapter 5: original classes and choices on changed root carriers

The next-layer root transport required by recursive change of section now
has explicit maps on original representatives, original classes, and their
legal previous-subset choices. Each transported choice also supplies the
actual incoming-label equivalence for the following layer, through the
same selected physical lines and molecule isomorphism.

[Equation587OriginalRootRelabeling](../Boltzmann/HardSphere/Equation587OriginalRootRelabeling.lean)
extends the specified finite root-label bijection to an ambient permutation
of natural-number labels. The extension agrees with the prescribed map on
every root and has exactly the target root image, including empty carriers.
Postcomposition preserves all molecule data, fixed/free endpoint forms and
exact-F conditions. Its inverse gives a bijection of the entire original
representative carriers. The original Definition-3.3 relation is preserved
and reflected, yielding a bijection of the EXISTING Definition-5.11 classes.
The class map is proved to send each representative to its actual relabeling.

The module then relabels a complete representative section and all its
class/subset choices. Combining that map with the accepted one-layer section
change gives `rootChoiceEquiv` for two arbitrary sections on the two actual
root carriers. Its class component is exactly the proved original class
image. Every original admissible physical subset remains a distinct choice.

`choiceRelabel_previous` identifies the incoming numerical root set as the
exact ambient image of the original selected-label set. The associated
`relabeledPreviousEquiv` uses that actual label map. `sectionPreviousEquiv`
passes from original previous labels to their selected physical lines,
through the SAME upper molecule isomorphism used in `choiceEquiv`, and back
to target previous labels. Their composite `rootChoicePreviousEquiv` is the
actual correspondence to use in the next recursive step. A bare cardinality
equality is not substituted for this correspondence.

This module supplies the one-step maps needed for recursive construction.
It does not yet assemble an equivalence of complete recursive `SourceChoice`
carriers, prove preservation of the bottom forest realization under that
recursive map, or prove the corresponding weight law. The
[full finite-sum and weighted-fiber transport](CHAPTER5_ORIGINAL_WEIGHTED_FIBERS_PROGRESS.md)
remains conditional on the supplied original deletion family. Its existence,
target coverage and evaluation of the full fibers as the printed target
terms remain open. No new quotient or restriction on the original domain
has been introduced.

The strict frontend `ch5-original-root-relabel05` passes in 39.078 seconds
with `--trust=0`, `warningAsError=true`, `autoImplicit=false` and default
resources. The source SHA-256 is
`778d1482873ade35b7158095ec98b50fd86de49af7889928eda0547faa4a9a99`.
The 15 public declarations are registered in the central declaration and
axiom lists, with the module in the umbrella import. Frozen sources and
evidence are in `tmp/CHAPTER5_ORIGINAL_ROOT_RELABELING_BATCH`. Full-project
verification and publication remain with the integration reviewer.

The complete `ch5-original-root-relabel-axioms01` audit passes in
19.123 seconds. All 15 public declarations use only `propext`,
`Classical.choice` and `Quot.sound`, and all registrations are unique.
Documentation links pass (965 files, 6898 local links), and
`git diff --check` passes. No new axioms, `sorry`, resource increases or
linter suppressions were added.
