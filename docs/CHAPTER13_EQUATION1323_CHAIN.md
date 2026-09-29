# Equation (13.23) on the actual retained-source execution

[The public entry](../Boltzmann/Molecule/Cutting/Prop1218RetainedOriginalIntermediate.lean)
keeps the actual native tally, its replay to the original state, the terminal
molecule, the original splitting datum, both terminal alternatives, and all
previous cost bounds. The small alternative now states the full chain
`rho3 / 35 <= (goodUD - (fullUpper + overlapX1)) / 5 <= originalGoodCount`.

The intermediate comparison uses the unrounded original crossing and full
component estimates and the original hundredth-power constants. The existing
power threshold supplies the older scalar budget internally. No cutting,
physical object, final count or source geometry premise is changed.

This supplements the accepted actual Stage 6 route; it does not assert the
standalone general Proposition 13.13. The agreed Chapters 12-13 scope remains
legal combinatorial cutting, geometry and counts, reusing Chapter 8 and the
Chapter 9 estimates. No new integral backend is included. Proposition 12.17
and the standalone Proposition 12.18 core have already been integrated.
