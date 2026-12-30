# Lean formalization of `ot_dft.tex`

This Lean 4.37.0 project uses Mathlib 4.37.0. The manuscript uses three spatial dimensions and spinless
particles, represented by `GC 3 1 s`. `thm:exc_exclusion` allows general spin multiplicity `q`. The library retains
dimension and spin parameters where the proofs permit them. All names below are in the `GCOT` namespace.

**Scope.** The indirect-energy estimates in `cor:indirect` hold for both statistics, including
minimizers with infinitely many occupied sectors. The exchange identity in Theorem C.1
holds for both statistics, including its formulation as a weighted double series.
Theorem 3.21 (`thm:exc_linear`) holds for both statistics. The proof gives one
positive coefficient for all minimizers with the same density on B and a common
particle cutoff. The [proof with three marked particles](#kinetic-energy-density)
also gives the two-sided Coulomb bound on balls.
For the [Kantorovich potentials note](#quantum-kantorovich-potentials), Lean proves existence
of a supporting functional, finiteness and attainment of the removal rate, and the unweighted
sector bounds. The general representation by a function 𝔲 still needs the sector comparison.
See also [Differences with the paper](#differences-with-the-paper).

The project uses no `sorry` or custom axiom. The only permitted dependencies are `propext`,
`Classical.choice` and `Quot.sound`. An extra Coulomb estimate takes the Lieb–Oxford inequality
as an explicit hypothesis. The current Poisson proposition does not use it.

## Building

    export PATH="$HOME/.elan/bin:$PATH"
    cd lean
    lake exe cache get   # only if .lake/ was deleted
    lake build
    lake env lean Audit.lean
    LEAN_NUM_THREADS=2 lake env leanchecker --verbose GCOT

`Audit.lean` checks that the umbrella module imports every Lean source under `GCOT/` and that the transitive
axiom dependencies of each declaration are contained in the list above. `leanchecker` replays each module's
declarations with Lean's kernel. These checks validate the formal statements. The tables and modelling notes
below describe how those statements correspond to the paper.

## Results

The tables use the labels in [the manuscript](../ot_dft.tex). Files are under `GCOT/`. “Both” means bosons and fermions.

### Preliminaries (Section 2)

| Paper | Statistics | Lean | File |
|---|---|---|---|
| `lem:HO` | both | `hoffmann_ostenhof`, `hoffmann_ostenhof_chain`, `lower_bound_classical` | `Finite`, `Prelim` |
| `prop:bosons` | bosons | `bosons_fisherE`, `fisherE_min`, `ampS_min` | `Prelim` |
| `ex:Poisson` | bosons | `exists_coherent` | `Coherent` |
| `thm:str_Poisson` | bosons | `str_identity_full`, `str_relative_family` | `Complements`, `PaperPrelim` |
| `ex:one_particle` | both | `zeroOneState`, `one_particle`, `one_particle_support` | `PaperPrelim` |
| `thm:existence` | both | `exists_minimizer_superStable`, `exists_minimizer_fermion`, `exists_minimizer_coul`, `universalE_convex` | `Existence`, `ExistFermi`, `UEGSqrt`, `Convex` |
| `cor:convex_hull` | both | `convex_hull` | `Convex` |
| `prop:str_face` | both | `GC.str_faceE`, `GC.componentE`, `GC.mix_optimalE` | `PaperFace` |

### Quantum exchange monotonicity, uniform exchange and Coulomb cost

| Paper | Statistics | Lean | File |
|---|---|---|---|
| `thm:qmonot` | bosons | `exchange_monotonicity_boson` | `Exchange` |
| `thm:qmonot` | fermions | `exchange_monotonicity_fermion` | `FermiExact` |
| `cor:uniform` | bosons | `random_exchange_boson` | `Random` |
| `cor:uniform` | fermions | `random_exchange_fermion_exact` | `FermiExact` |
| `cor:indirect` (i), (ii) | both | `GC.IsMinimizer.indirect_sector`, `GC.IsMinimizer.indirect_total` | `Indirect` |
| Kernel and exchange series in `eq:indirect_total` | both | `GC.weightedKer_summable`, `GC.exchangeIntegrand_sum`, `GC.excX_oneBodyKernel` | `ExchangeSum` |
| `cor:vacuum` | both | `vacuum_boson`, `vacuum_boson'`, `vacuum_fermion`, `vacuum_fermion'` | `Random`, `Minimizers` |
| `thm:support_bounded_quantum`, finiteness of `F` | both | `universalF_lt_top_iff` | `FinFermi` |
| `thm:support_bounded_quantum`, support | both | `support_bounded_boson`, `support_bounded_fermion`, `support_bounded_fermion_posType` | `Random`, `Minimizers` |
| `thm:support_Coulomb_quantum` (i), (ii) | both | `universalF_coul_lt_top_iff`, `coulomb_pairs_three`, `coulomb_support_three`, `coulomb_finite_support` | `FinFermi`, `PaperCoulomb`, `Minimizers` |
| `eq:support_rho` | both | `coulomb_support_rho_three`, `coulomb_support_rho_interval` | `PaperCoulomb` |
| `eq:variance`, `eq:variance_3D` | both | `coulomb_variance_three`, `coulomb_variance_inverse_sq` | `PaperCoulomb`, `PaperHardy` |
| `eq:Hardy` | both | `HardyThree.coulomb` | `PaperHardyFirst` |
| Inverse-square Hardy inequality | both | `HardyThree.hardy`, `coulSqD_ne_top` | `PaperHardy` |
| `thm:necessity` (Appendix A) | both | `necessity` | `Necessity` |
| `cor:necessity` (a), (b), (c) | both | `necessity_a`, `necessity_a'`, `necessity_b`, `necessity_c`, `necessity_fixed_mean` | `Necessity` |

`mutW` and `Stat.exchange` equal twice the paper's direct and exchange energies.
The total inequality reads `2 * Γ.cost w + ENNReal.ofReal (s.exchange w γ γ) ≤ mutW w Γ.dens Γ.dens`,
where `γ = Γ.oneBodyKernel` is the sum of the normalized sector kernels multiplied by
their traces. Finite mass gives absolute convergence almost everywhere. Finite direct
energy justifies interchanging the double series and the exchange integral. Self-adjointness
gives nonnegativity of the diagonal exchange term for every nonnegative interaction.

`necessity_fixed_mean` constructs a minimizer supported on {1, N} for arbitrarily large N
at any prescribed mean μ > 1. Every minimizer at the constructed density has variance
at least (μ − 1)(N − μ). The case μ = 2 gives `necessity_c`.

### Transfer of one particle

| Paper | Statistics | Lean | File |
|---|---|---|---|
| `thm:transfer` | bosons | `transferBound_boson` | `Transfer` |
| `thm:transfer_fermions` | fermions | `transferBound_fermion_three`, `transferBound_fermion_const_three` | `PaperLocalizationVariable`, `PaperLocalization` |
| `thm:support_asymp_doubling` (i) | both | `weighted_diagonal_three`, `diagBound_three` | `PaperDiagonal`, `Marked` |
| `eq:diagonal_estimate` | both | `diagonal_estimate_three` | `PaperDiagonal` |
| `thm:support_asymp_doubling` (ii) | both | `support_asymp_doubling`, `finite_support_asymp_doubling`, `support_asymp_doubling_fermion_three` | `DoublingSupport`, `PaperLocalizationVariable` |
| `cor:exponential_diagonal` | both | `exponential_diagonal_sector`, `exponential_diagonal_three`, `exponential_diagonal_limit` | `Complements`, `PaperDiagonal`, `Consequences` |
| Riesz application after `thm:support_asymp_doubling` | both | `riesz_finite_support` | `Consequences` |

`weighted_diagonal_three` and `canonical_diagonal_three` hold for every bounded Lipschitz G and any marked particle.
The case where G is symmetric in the other particles is `GC.DiagBound.marked_symm`. The reduction to this case is in
`GC.DiagBound.marked`. It uses the sum of the G_σ² instead of their average.

`GC.Cdiag` is the paper's C_{ρ,r}. It uses `Stat.bThree`, equal to zero for bosons and 4π² for fermions.
`lam1_three_le` proves the needed Rayleigh upper bound with an explicit radial test.
The variable-scale localization proof uses the same radial test at the scale ℓ/(2+L), for an arbitrary
Lipschitz constant L of ℓ. It gives C_loc = 4π²(1+L)². In `thm:support_asymp_doubling` (ii) we have L = 1/16
and C_loc ≤ 5π².

### Canonical estimates

| Paper | Statistics | Lean | File |
|---|---|---|---|
| `thm:canonical_diagonal`, weighted bound | both | `canonical_diagonal_three`, `canonical_diagBound_three`, `canonical_diagonal` | `PaperDiagonal`, `CanDiag` |
| Pair bound after `thm:canonical_diagonal` | both | `canonical_pair_le`, `canonical_pair_three` | `CanDiag`, `PaperDiagonal` |
| `eq:canonical_exponential` and the Coulomb limit | both | `canonical_exponential_three`, `canonical_exponential_limit`, `canonical_coulomb_limit` | `PaperDiagonal`, `CanSuppress` |

`Comp.isCanonical_iff` in `CanBase` identifies `C.IsCanonical ħ w` with a normalized state of finite energy
attaining `canonicalE` at its own density. The competing states have exactly `N` particles. Writing
`GC.single N C` lets us reuse the definitions of the excess and diagonal estimates without requiring
grand-canonical optimality.

`CanScale C r R p` in `CanCut` allows any nonnegative upper bound `p < 1/2` on
`(N − 1) ρ(B_R(x)) / N` uniform in `x`, with `0 < r < R`. The lemma `CanScale.of_concentration`
in `CanDiag` takes the exact supremum from the paper. `Ccan` in `PaperDiagonal` uses the same
explicit fermionic constant as `GC.Cdiag`. The two-copy argument uses `canonical_exchange` in
`CanSwap`. The exponential bound assumes `ħ > 0` and uses independent radii `0 < a < t`, where
`t` denotes the paper's `s`.

### Structure of the optimizers

| Paper | Statistics | Lean | File |
|---|---|---|---|
| `thm:str_unique` (i) | bosons | `GC.IsMinimizer.positive`, `GC.IsMinimizer.log_H1loc` | `Unique`, `LogLoc` |
| `thm:str_unique` (ii) | bosons | `str_unique` | `Unique` |
| `thm:fer_multipliers` | both | `GC.IsMinimizer.multipliers`, `GC.IsMinimizer.multipliers_min_iff` | `MultipliersC` |
| `eq:fer_truncated` | both | `truncFisher_fin`, `truncFisher_mono`, `tendsto_truncFisher` | `Truncation` |
| `thm:fer_stability` | both | `GC.fer_stability`, `iSup_fisherGain`, `OccupiedReal.fisher_le` | `CompetitorStability`, `Truncation` |
| Occupied real waves | both | `exists_occupiedReal_iff`, `GC.IsMinimizer.exists_occupiedReal` | `Occupied` |
| `thm:fer_nodes` (i) | both | `nodes_ratio`, `nodes_truncFisher`, `ratio_constant_eq_zero`, `nodes`, `nodes_proportional` | `Ratio`, `RatioFisher`, `Nodes` |
| `thm:fer_nodes` (ii) | both | `nodes_split_continuous`, `Comp.kinetic_nodal_le`, `nodes_split` | `NodalCut`, `Nodes` |
| `thm:str_stability` (Lemma 4.3) | bosons | `GC.IsMinimizer.stability` | `Stability` |
| `eq:str_Poisson` | bosons | `GC.IsMinimizer.str_Poisson` | `Poisson` |

**Normalization.** `fisher` and `truncFisher` are one quarter of the paper's information.
`Comp.stabilityGain` takes the supremum over every occupied normalized real wave and every
positive radius. It vanishes for the vacuum and for empty reference families. The proof in
`TentEnergy` bounds the finite-weight error by 36R²/c times the truncated integral at 2R,
where c is the unnormalized weight on the reference wave. `Comp.dropAmp` handles mixed states.
`GC.IsMinimizer.sector_savings` allows the optimizing state to vary with the sector.
The signed-ratio proof uses two Lipschitz phase rotations and gives `eq:fer_linear`; the constant `c` in Lean is `c/8` in the paper.
For `thm:fer_nodes` (ii), `nodes_split_continuous` takes a continuous wave and a
permutation-invariant union of its nodal domains. It proves finite kinetic energy
for both pieces. The proof subdivides line segments into dyadic intervals and
uses continuity at a zero whenever the endpoints lie on different sides of the cut.
The more general `nodes_split` accepts any invariant measurable set for which the
first piece has finite kinetic energy.

### Kinetic energy density

| Paper | Statistics | Lean | File |
|---|---|---|---|
| `prop:exc_theta` (i) | both | `GC.tau_eq`, `GC.theta_zero`, `GC.current_le`, `GC.kinetic_eq_weiz_add` | `Excess` |
| `prop:exc_theta` (ii) | bosons | `GC.IsMinimizer.lintegral_theta_mul`, `GC.IsMinimizer.lintegral_theta` | `BosonExcess` |
| `lem:exc_transfer` | both | `excBound_const`, `excBound_boson` | `ExcDiagonal`, `ExcFermi` |
| `thm:exc_diagonal` | both | `exc_diagonal_sector_three`, `exc_diagonal_three`, `exc_per_particle`, `exc_speed` | `PaperDiagonal`, `ExcUpper` |
| `eq:exc_per_particle` for Riesz interactions | both | `riesz_excess_three` | `PaperExcess` |
| `thm:exc_vanishing` and the boson consequence | both | `GC.IsMinimizer.exc_vanishing`, `GC.IsMinimizer.exc_positive` | `ExcVanish`, `ExcPositive` |
| `thm:exc_exclusion` | fermions, arbitrary spin count | `GC.exclusion`, `GC.exclusion'` | `Exclusion` |
| `thm:exc_linear` | spinless fermions | `GC.linear_excess_fermion`, `GC.linear_excess_fermion_coulomb` | `LinearExcess` |
| Coulomb bound uniform over minimizers at fixed density | spinless fermions | `GC.linear_excess_coulomb_uniform` | `LinearCoulomb` |
| Positivity of the weighted gap on balls | both | `exists_ball_gap_lower_bound`, `ball_gap_pos`, `ball_gap_continuous` | `BallGap` |
| Positive coefficient for the Coulomb bound on balls | spinless fermions | `GC.linear_excess_coulomb_ball` | `BallGap` |
| Coulomb moments and particle cutoff | both | `SqrtDens.coulSup_le`, `SqrtDens.omegaSq_le`, `coulombCutoff_bound` | `LinearCoulomb` |
| Riesz moment for 0 < s < 3/2 and bounded density on B | both | `riesz_omegaSq_le`, `riesz_omegaSq_ne_top` | `RieszMoment` |
| Theorem 3.21 (`thm:exc_linear`), including uniformity at fixed local density | both | `GC.IsMinimizer.linear_excess`, `GC.IsMinimizer.linear_excess_uniform` | `TriplePaper` |
| Positive lower bound and two-sided estimate on balls for Coulomb minimizers | both | `GC.IsMinimizer.linear_excess_coulomb_ball`, `GC.IsMinimizer.exc_ball_coulomb` | `TriplePaper`, `TripleCoulomb` |
| Fixed-test bound and positive coefficient | both | `Triple.local_bound`, `Triple.coef_pos`, `Triple.coef_absorb` | `TripleBound`, `TripleAbsorb` |
| Selection of three particles and their stationary equation | both | `Triple.select_triple`, `GC.IsMinimizer.exc_swaps_odd`, `GC.IsMinimizer.exc_swaps_triple` | `TripleComparison`, `SwapOdd`, `TripleTest` |
| Gap, variance and current bounds | both | `GC.gap_local`, `Triple.resample_bound`, `Triple.overlap_bounds`, `Swap.triple_current_le` | `TripleLocal`, `TripleGap`, `TripleVariance`, `TripleCurrent` |
| Interaction of the marked particles | both | `Triple.transform_potential`, `Triple.kernel_average`, `Triple.integrated_bound`, `Triple.compare_triple` | `TripleTransform`, `TripleAverage`, `TripleIntegrated`, `TripleComparison` |
| Conditional bound for the specific coefficient in Remark 4 | both | `GC.IsMinimizer.linear_excess_three` | `PaperExcess` |
| Conditional estimate with the coefficient of `rmk:exc_constant` | both | `GC.linear_excess_of_swap_estimates`, `Linear.SwapEstimates.linear`, `Linear.Tests.coeff_eq`, `Linear.Tests.coeff_pos` | `LinearAbsorption` |
| Compactly supported tests for `thm:exc_linear` | both | `exists_linear_test`, `exists_linear_test_compact`, `exists_linear_tests` | `LinearTest`, `LinearCompact`, `LinearWitness` |
| Test parameters and the projected interaction weight | both | `Linear.exists_test_data`, `Linear.Realizes.row_estimate`, `Linear.Realizes.interaction_bound`, `Linear.Realizes.projected_weight` | `LinearEstimatesTests` |
| Nonconstancy of Riesz interactions and uniform Coulomb test data on balls | both | `riesz_nonconstant`, `Linear.coulomb_ball_tests` | `CoulombTests` |
| Gradient and small interaction terms | both | `Linear.kinetic_bound`, `Linear.kernel_bound`, `Linear.SmallTerm.bound`, `Linear.small_terms` | `LinearEstimates` |
| Centering and two-coordinate projection | both | `Linear.bilinear_centered_bound`, `Linear.projection_bounds`, `Linear.bilinear_projection_bound` | `LinearProjection` |
| Pairwise variance and projected integral | both | `Linear.pair_variance`, `Linear.projected_integral_bound`, `Linear.Realizes.projected_bound` | `LinearVariance`, `LinearEstimates` |
| Assembly of the swap estimates | both | `Linear.SwapEstimates.of_terms`, `Linear.SwapEstimates.projected_error`, `Linear.SwapEstimates.interaction_bound` | `LinearEstimates`, `LinearAbsorption` |
| Theorem C.1 (`lem:exc_swaps`), general minimizers | both | `GC.IsMinimizer.exc_swaps`, `Swap.tagged_stationary` | `SwapIdentity`, `SwapVariation` |
| `eq:exc_swaps`, weighted double series | both | `GC.IsMinimizer.exc_swaps_series`, `Swap.integrand` | `SwapSpectral`, `SwapSeries` |
| Consequences for the local mass and collision probability | both | `GC.linear_excess_consequences` | `LinearExcess` |
| Ordered pair identity and two-sided ball estimate given the linear lower bound | both | `GC.pairS_prod_self`, `exc_ball_three` | `PaperExcess` |
| Two-sided estimate at the end of Section 3.6 | spinless fermions | `exc_ball_fermion_three`, `exc_ball_fermion_coulomb` | `PaperExcess` |

The spinless fermion estimate holds for every state under the kinetic, mass and particle
cutoff hypotheses, with coefficient `gap / N`. For Coulomb minimizers, `coulombCutoff`
depends only on ħ and the density. On a ball where the density is bounded above and
bounded away from zero, `BallGap` propagates the weighted Poincaré inequality from an
interior cube by coordinate translations. For a continuous density positive on the
closed ball this yields one strictly positive finite coefficient for all minimizers.
Hardy's inequality gives ω_ρ² ≤ 4 ∫ |∇√ρ|².
For the finite measure ν on B, `exists_linear_tests` constructs both Lipschitz tests with
compact support inside B. It proves that ψ has zero mean and nonzero interaction, that
0 ≤ χ ≤ 1 and that ∫ χ dν > 0. It uses absolute continuity of Lebesgue measure on B
with respect to ν, evenness and nonconstancy of the cost, and finite interaction on B.

**Theorem C.1 (Appendix C).** For a minimizer with finite direct interaction,
`GC.IsMinimizer.exc_swaps` proves integrability and the vanishing integral for
any marked pair in sectors n and m. The interaction is measurable, even and
nonnegative, and ħ ≠ 0. The bounded Lipschitz test is odd under the exchange
and symmetric in the remaining particles of each sector. The proof uses
unnormalized sectors, so it also covers zero sector weights. It works for
positive d and q. The paper takes d = 3 and q = 1. For q > 1 the exchange
moves both position and spin.

For countable ensembles with measurable singletons, `GC.IsMinimizer.exc_swaps_series`
proves convergence of the double sum to zero. Taking eigenvalues as singleton
masses and eigenvectors as wave functions gives the weights μₙⱼ μₘₖ in the paper.
`Swap.integrand_slice` identifies the derivatives in each summand with the
spatial derivatives of the product wave function and its exchange.

Lean uses the linear perturbation u + t K u. Antisymmetry cancels the linear
terms in the trace and density. The two partial traces of K u give the
quadratic correction. A supporting functional constructed from finite direct
energy controls this correction, so testing both signs of t gives stationarity.
The separate abstract exponential argument in `LinearSwap` is independent of
this proof.

**Theorem 3.21 for both statistics.** `GC.IsMinimizer.linear_excess` gives the
bound for continuous density. The stronger `GC.IsMinimizer.linear_excess_uniform`
chooses the constant before quantifying over the minimizer and its statistics.
It assumes that Lebesgue measure on B is absolutely continuous with respect to
the restricted density ν. By `GC.gap_local`, the gap depends only on ν.
The proof uses the gap itself when finite and 1 when the gap is infinite.

If the ordered pair mass P is positive, `Triple.select_triple` finds two
particles x,z in one sector and a particle y in a second copy whose joint mass
in B is at least P ρ(B)/(N+1)⁵. Symmetrizing an odd test in Theorem C.1
allows the choice α = (ψ(x)χ(y) − χ(x)ψ(y)) ψ(z). The current is controlled
by the local excess and the mass of this triple.

After dividing each marked wave function by the corresponding factors of √ρ,
the interaction involves the overlap of the two normalized slices at a common
position. The gap controls the squared changes of this overlap when x or z is
resampled. Replacing the overlap by its mean leaves the kernel integral
2 c_χ 𝒟, where 𝒟 = 2 D_w(ψρ). All terms involving the other particles cancel
because ψ has zero mean. The bounds on the variance and the current then give
the positive coefficient `Triple.coef`. The proof handles P = 0 separately.

**The specific coefficient in Remark 4.** This is a separate, conditional
result. Given `Linear.SwapEstimates` for admissible tests,
`GC.IsMinimizer.linear_excess_three` gives the coefficient of the paper.
Lean keeps p = ‖ψ‖∞ explicit and uses Lipschitz bounds for the two gradients.
The full signed integral `Linear.Tests.D` equals 2 D_w(ψρ). Thus
`Linear.Tests.coeff_eq` gives
c_B = (4 c_χ |D_w(ψρ)| / (ρ(B)² C_{ψ,χ}))², with C_{ψ,χ} defined in `Linear.Tests.C`.

In Step 4, A is the squared norm of the fluctuation in one coordinate. The two
commuting projections split the ordered pair mass P into P₀ and P₁, with
P₁ ≤ 2(N−1)A. After factoring out p² ω_ρ √ρ(B), `Linear.projected_mass_bound`
bounds the projected error by both 4P and 8(N−1)A. Their geometric mean gives
the 4√2 term. Together with the 8√2 cost of projecting the form, this yields
8(N−2) + 8(N−1) + 12√2 ≤ 25(N−1) for every N ≥ 2. The resulting coefficient
has no cap. `Linear.absorb` treats P = 0 before dividing by P.

Deriving these particular estimates for a minimizer still requires summing
the exchanges over all sectors, identifying the resulting observables and
proving the individual bounds required by `Linear.SwapEstimates.of_terms`.
The proof with three marked particles is independent of these hypotheses.

### Quantum Kantorovich potentials

The labels in this section refer to the separate note
[Kantorovich potentials for quantum grand-canonical optimal transport](../_spinoffs/quantum_kantorovich.tex).

[PaperDual.lean](GCOT/PaperDual.lean) collects results for **both statistics**. The library uses
`q` for spin multiplicity. The correction in the note is written `𝔲`. For `hf : SqrtDens f ρ`,
where `f = √ρ`, the submodule `hf.multipliers` consists of bounded measurable representatives
`g` with `g f` in H¹. The linear form `hf.weizLinear ħ` is 𝒲ρ. The predicate `GC.Supports`
tests the original `GC.universalF` at densities (1 − t g)ρ.

**Results under the finite-ray condition.** For Coulomb in three dimensions this condition
follows from `SqrtH1 ρ` and finite mass. The statements below use no hypothesis that a
representing potential or a density for the correction exists.

| Paper | Lean | File |
|---|---|---|
| `eq:dual_ray` for finite direct energy and Coulomb | `GC.finiteRay_of_dirD`, `GC.finiteRay_coul` | `DualRay` |
| Weighted domain and localization through zeros | `SqrtDens.cut_reg`, `GC.localization_drop`, `GC.FiniteRay.interior` | `DualInterior` |
| `thm:dual_relative`, support at 1 | `GC.DualInterior.exists_support`, `GC.coulomb_supporting_functional` | `DualSupport`, `DualInterior` |
| Derivative of the scalar kinetic term and positivity of ℓ − 𝒲ρ | `SqrtDens.weiz_expansion`, `GC.Supports.positive` | `DualWeiz`, `DualPositive` |
| `eq:dual_support` and equality for each occupied block | `GC.Supports.state_le`, `GC.Supports.sector_eq` | `DualMass` |
| `cor:dual_bound` with ℓ(g²) − 𝒲ρ(g²) in the middle | `GC.FiniteRay.dual_bound`, `GC.Supports.weighted_upper` | `PaperDual`, `DualExcess`, `DualGradient` |
| `cor:dual_split` for G = 1, including every partition and the total cost | `GC.FiniteRay.dual_split`, `GC.RaySupport.crossInteraction_le` | `DualSplit` |
| `cor:dual_removal`, minimum over supports and directional limits | `GC.DualInterior.minimum`, `GC.DualInterior.limit`, `GC.DualInterior.left_derivative`, `GC.DualInterior.mass_derivative` | `DualSupport`, `DualRemoval` |
| Mass at most one, e = 0 and 𝔲 = 0 | `GC.dual_one`, `GC.dual_one_removal` | `DualOne` |

Hahn–Banach gives equality in one prescribed direction, even for signed multipliers. The common
bound for all optimizers in `GC.FiniteRay.dual_bound` uses bounded Lipschitz tests. The upper
inequality alone holds on the whole weighted domain. At mass strictly below one the ray condition
is automatic, the support is unique, and `GC.dual_one_derivative` gives two-sided derivatives in
all directions. At mass one, the zero correction realizes the minimum for every nonnegative test.

**Integral representation and its consequences.** The principal remaining input to
`GC.FiniteRay.relative` is `GC.SectorComparison`. For each sector n and each support ℓ, the
functional Bₙ(g) = (ℓ − 𝒲ρ)(g Rₙ) − (ħ²/2) ∫ Dg · DRₙ must be nonnegative on positive tests and
bounded there by integration against a finite measure absolutely continuous with respect to ρ.
The proof in the manuscript uses a sector variation and comparison with the other particles.
Lean derives the sector fractions from the state, proves membership in the multiplier space,
sums their masses and cancels the cross terms. The dominating measures can have divergent
total mass when summed over n.

| Paper | Lean | File |
|---|---|---|
| `eq:dual_kernel`, sector fractions and their derivatives | `GC.sectorFraction_dens`, `GC.sectorFraction_weighted`, `GC.Supports.sectorFraction_mass` | `DualFraction`, `DualMass` |
| `eq:dual_ac` from the comparison | `GC.DualDensity.dominated_measure`, `GC.DualDensity.dual_ac_state`, `GC.correctionExists_of_comparison` | `DualDensity`, `PaperDual` |
| `eq:dual_relative`, `eq:dual_excess`, `eq:dual_upper` given a represented support | `GC.HasCorrection.relative`, `GC.HasCorrection.dual_excess`, `GC.HasCorrection.dual_upper` | `PaperDual`, `DualPointwise` |
| `prop:dual_uniqueness` given common sector minima | `GC.CommonSectorMinimum.uniqueness`, `GC.CommonSectorMinimum.unique_of_two` | `DualUniqueness` |
| `cor:dual_removal` and `cor:dual_local` | `GC.CorrectionExists.minimum`, `.normalization`, `.simultaneous`, `.derivative_zero_mass`, `.derivative_of_two`, `.local_simultaneous` | `DualRemoval` |
| `eq:dual_ordinary`, variational characterization | `GC.IsMinimizer.isPotMin_iff`, `GC.IsPotMin.same_density` | `DualRay` |
| `prop:dual_force`, Coulomb variation, and `cor:dual_virial` given equal weak forces | `GC.Virial.coulomb_variation`, `GC.exists_virial_tests`, `GC.IsMinimizer.dual_virial` | `DualVirial` |

With a represented support, both excess inequalities hold for every weighted multiplier.
Uniqueness and the simultaneous removal formula use a common differentiable variation attaining
a local minimum of both sector deficits. The local result assumes a local essential lower bound
on √ρ. The virial argument proves equality of kinetic and interaction energies from equality
of the weak force distributions, including the cutoff limits.

**Further gaps.** The regularity criterion in `thm:dual_ordinary`, the small-ball construction for
singular costs, the extension to the full wave-function domain in `eq:dual_sector`, the
weighted splitting estimate, the logarithmic Sobolev hypothesis and distributional formula
for local removal, and the derivation of the common weak force equation remain open in Lean.

### Appendix B

| Paper | Statistics | Lean | File |
|---|---|---|---|
| `prop:unb_positive`, including infinite m(a) | both | `unb_positive_extended`, `GC.hard_core_cells` | `PaperAppendix` |
| Riesz cutoff for a bounded support | both | `riesz_number_cutoff`, `riesz_truncated` | `Consequences`, `Complements` |
| `thm:unb_example` | both | `unb_example` | `UnbExample` |

### Additional results

The following proofs remain in the library. The labels refer to the earlier version of Section 3.6.

| Former result | Statistics | Lean | File |
|---|---|---|---|
| `eq:exc_sectors` (decomposition of the excess over the particle numbers) | both | `GC.theta_sectors`, `GC.theta_sectors_pairs` | `Sectors` |
| `thm:exc_pointwise` | both | `GC.IsPotMin.excess_pointwise` | `ExcPointwise` |
| `eq:exc_removal`, `eq:exc_removal_expansion` | both | `GC.exists_localize_removal`, `GC.removal_expansion`, `GC.IsMinimizer.exc_removal` | `PaperRemoval`, `RemovalExpansion` |
| Bound on the removal rate in an external potential | both | `GC.IsPotMin.removal_rate_le` | `RemovalPotential` |

`GC.removalFirst` uses `GC.tau_eq` and ∇ρ = 2√ρ ∇√ρ. The rate `GC.removalRate` is an extended
real supremum. `GC.IsMinimizer.exc_removal` proves the right limit and its lower bound, allowing
+∞. No finite particle cutoff enters this argument. The finite-ray condition `eq:dual_ray` in the note
gives a real limit on the full weighted multiplier space.

The library keeps proofs related to [the weak-interaction note](../_spinoffs/weak_interaction_limit.tex)
(`str_limit`, `str_connected`, `fer_limit_i`, `fer_limit_ii`, `fer_limit_iii`) and
[the canonical excess note](../_spinoffs/canonical_excess.tex) (`canonical_excess`).
Other extensions include `str_unique_weights_finite`, `canonical_classical`,
`canonical_classical_coulomb`, `riesz_number_moments`, `bounded_density_variance`,
`ueg_smoothed_ball` and `GC.vW_TF_cubes`. The additional
`GC.IsMinimizer.str_Poisson_coul` in `BosonFisher` assumes `LiebOxford C`.

## Modelling choices

The equivalence of the purification and difference-quotient models with the usual operator and Sobolev definitions is **not proved in Lean**.

* **States** (`Comp`, `GC` in `State`). The component `Γ_n` is given by a purification `ψ(ω, z)`, with
  `Γ_n(z, z') = ∫ ψ(ω, z) conj ψ(ω, z') dμ(ω)`, where `z` contains the positions and the spins. By the spectral theorem
  this gives all the non-negative trace-class operators.
* **Kinetic energy** (`Flow.energy`, `kin`). It is the supremum over `k` of `4^k ∫ |ψ(· + 2^{-k} e) - ψ|²`, summed over the
  particles and the directions. This is the usual characterization of `H¹` by difference quotients. The derivatives
  `Flow.deriv`, `pd` are the `L²` limits of the difference quotients.
* **Densities and pair densities** are measures on `ℝ^d` and `ℝ^d × ℝ^d`, and `√ρ ∈ H¹` is `SqrtH1 ρ`, or `SqrtDens f ρ`
  when the function `f = √ρ` is given.
* **Energies** have values in `[0, ∞]`. When a difference could have the form `∞ - ∞`, the inequality is written as a sum
  on each side.
* **Costs** are measurable with values in `[0, ∞]`. Lower semicontinuity is used in `str_limit`,
  `str_connected` and the classical support bound for weak limits. `Γ_n ≥ ε|Ψ⟩⟨Ψ|` is the predicate
  `Comp.HasPart`. It asks for a decomposition with the same law and kinetic energy
  (`Comp.Same`). This condition can include more references than operator domination.
  The project models trace-class convergence by `Comp.Lim`.
* **Probabilities** `P ∈ Π_GC(ρ)` (`prop:bosons`, `thm:str_Poisson`) are the ones of the bosonic states. Every
  probability with a density is of this form, with the wave functions `√P_n`.

## Differences with the paper

* The general cost families are nonnegative. The paper also allows stable costs bounded below
  by −A − Bn. The reduction by an affine shift is not formalized.
* `GapTest` tests global H¹ functions corresponding to √ρ f on B. Positivity on balls is
  proved for this definition. Its equivalence with the intrinsic weighted Neumann gap
  on a general open set remains open.
* In the transfer lemmas, the scalar weight is replaced by a permutation-equivariant family,
  one function per particle. The concentration parameter κ can be any valid upper bound below one.
* The exchange terms `excW` and `excX` use `Comp.ker`. The fermionic result includes the exact
  exchange correction and the bounds for general and positive-type costs. `PosType`
  encodes positivity on differences of two nonnegative measurable functions.
* For complex multipliers in `thm:fer_multipliers`, `GC.IsReal` asks that the chosen
  purifying wave functions be real. The construction of such a purification from
  a real kernel is outside the formalization.
* The sector decomposition of the excess uses unnormalized components. The multiplier
  assumption is Lipschitz continuity in each particle.
* The necessity result uses thin tubes with a power-law profile and a supersolution.
  The auxiliary one-dimensional lemma `lem:nec_1D` is not used or proved.
* The fermion existence proof uses Pauli exclusion in small cells for tightness in particle
  number. The unbounded-support example uses a cost depending on (|x₁| − |x₂|)₊.
* For the supplementary weak-interaction results, `GC.occ` gives the occupation numbers and
  `UniqueKin` expresses uniqueness. The Slater determinant conclusion concerns convergence of
  its weight and of the sector trace to one. The quasi-free trial cost bound uses D_w(ρ,ρ).
