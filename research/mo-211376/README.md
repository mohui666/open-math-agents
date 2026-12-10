# Radial measures of circumscribed polygons and simplices

For a fixed inradius and number of sides, the regular tangential polygon minimizes the angular length inside each concentric circle. With side-normal gaps $g_i$ and an excluded half-angle $\theta$, the occupied length is $\sum_i(g_i-2\theta)_+$. At the regular polygon's circumradius, equality forces all the $g_i$ to be equal. The finite-sum inequality and its equality criterion are proved in [TangentialPolygonShells.lean](TangentialPolygonShells.lean).

In arbitrary dimension Jin, Li, Tan and Wang proved the simplex comparison for locally finite rotation-invariant Borel measures. The accompanying manuscript extends the inequality to arbitrary rotation-invariant Borel measures. Unless the competing simplex is regular, it has an interior point beyond the regular circumradius. Rotations of its interior therefore cover the regular circumdisk or circumball. A finite subcover shows that if the competitor has finite mass, the restriction to this ball is finite and the cited comparison applies. The proof includes the extremal-radius equality case using barycentric coordinates. The two manuscripts contain this argument and the separate direct planar proof for every number of sides. [Jin et al., Corollaries 4.5 and 4.6](https://arxiv.org/html/2612.06442v2#S4.SS4) · [Registered statement](../../statements/mo-211376.lean)

[English manuscript](en/TangentialPolygonShells.tex) · [中文稿](zh/TangentialPolygonShells.tex)

To typeset either source, run <code>tectonic -Z search-path=.. TangentialPolygonShells.tex</code> from its language directory. The shared style comes from the personal [math repository](https://github.com/mohui666/math/blob/main/preprints/mathpaper.sty).
