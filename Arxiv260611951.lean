module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Real

namespace Arxiv260611951

/-! ## Section 1: Core Definitions on `L^2(0, 1)` -/

/-- Lebesgue measure restricted to the open unit interval `(0, 1)`. -/
noncomputable abbrev unitMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

/-- The real separable Hilbert space `L^2(0, 1)` with its canonical Borel measurable structure. -/
def L2Unit : Type :=
  Lp ℝ 2 unitMeasure

noncomputable instance instNormedAddCommGroupL2Unit : NormedAddCommGroup L2Unit :=
  inferInstanceAs (NormedAddCommGroup (Lp ℝ 2 unitMeasure))

noncomputable instance instInnerProductSpaceL2Unit : InnerProductSpace ℝ L2Unit :=
  inferInstanceAs (InnerProductSpace ℝ (Lp ℝ 2 unitMeasure))

instance instCompleteSpaceL2Unit : CompleteSpace L2Unit :=
  Lp.instCompleteSpace (α := ℝ) (E := ℝ) (p := 2) (μ := unitMeasure) (hp := ⟨one_le_two⟩)

noncomputable instance instMeasurableSpaceL2Unit : MeasurableSpace L2Unit :=
  borel L2Unit

instance instBorelSpaceL2Unit : BorelSpace L2Unit :=
  ⟨rfl⟩

/-- Order-preserving equivalence identifying `L2Unit` with `Lp ℝ 2 unitMeasure`. -/
def ofLp (z : Lp ℝ 2 unitMeasure) : L2Unit := z

/-- Underlying `Lp ℝ 2 unitMeasure` element of `z : L2Unit`. -/
def toLp (z : L2Unit) : Lp ℝ 2 unitMeasure := z

/-- Canonical projection of a function `f : ℝ → ℝ` to `L^2(0, 1)`, returning `0` outside `L^2`. -/
noncomputable def toL2Unit (f : ℝ → ℝ) : L2Unit :=
  @dite L2Unit (MemLp f 2 unitMeasure) (Classical.propDecidable _)
    (fun hf => ofLp (hf.toLp f)) (fun _ => 0)

/-- Covariance kernel `min(s, t) - s * t` of the standard Brownian bridge on `[0, 1]`. -/
def bridgeCov (s t : ℝ) : ℝ :=
  min s t - s * t

/-- A standard Brownian bridge on `[0, 1]`: a probability space carrying a measurable process with
continuous paths vanishing at `0` and `1` and centered Gaussian finite-dimensional distributions of
covariance `bridgeCov s t = min(s, t) - s * t`. -/
def IsBrownianBridgeProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (β : Ω → ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ ω, ContinuousOn (β ω) (Icc 0 1) ∧ β ω 0 = 0 ∧ β ω 1 = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Measurable (fun ω => β ω t)) ∧
    ∀ (m : ℕ) (c : Fin m → ℝ) (t : Fin m → ℝ), (∀ i, t i ∈ Icc (0 : ℝ) 1) →
      P.map (fun ω => ∑ i, c i * β ω (t i)) =
        gaussianReal 0 (∑ i, ∑ j, c i * c j * bridgeCov (t i) (t j)).toNNReal

/-- A Borel probability measure on `L^2(0, 1)` is the law of the standard Brownian bridge if it is
the pushforward of a standard Brownian bridge process. -/
def IsBrownianBridgeLaw (μ : Measure L2Unit) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (β : Ω → ℝ → ℝ),
    @IsBrownianBridgeProcess Ω mΩ P β ∧
    μ = @Measure.map Ω L2Unit mΩ instMeasurableSpaceL2Unit (fun ω => toL2Unit (β ω)) P

/-- A Borel probability measure on `L^2(0, 1)` is the law `μ^{|β|}` of the reflected Brownian bridge
on `[0, 1]` if it is the pushforward of `x ↦ |β_x|` for a standard Brownian bridge `β`. -/
def IsReflectedBrownianBridgeLaw (μ : Measure L2Unit) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (β : Ω → ℝ → ℝ),
    @IsBrownianBridgeProcess Ω mΩ P β ∧
    μ = @Measure.map Ω L2Unit mΩ instMeasurableSpaceL2Unit
      (fun ω => toL2Unit (fun x => |β ω x|)) P

/-- An independent `d`-tuple of standard Brownian bridges on `[0, 1]`, characterized by continuous
paths vanishing at `0` and `1` and joint centered Gaussian law with diagonal covariance
`δ_{r, r'} * bridgeCov s t`. -/
def IsIndepBrownianBridgeTuple (d : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Fin d → Ω → ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ r ω, ContinuousOn (B r ω) (Icc 0 1) ∧ B r ω 0 = 0 ∧ B r ω 1 = 0) ∧
    (∀ r, ∀ t ∈ Icc (0 : ℝ) 1, Measurable (fun ω => B r ω t)) ∧
    ∀ (m : ℕ) (c : Fin d → Fin m → ℝ) (t : Fin m → ℝ), (∀ i, t i ∈ Icc (0 : ℝ) 1) →
      P.map (fun ω => ∑ r, ∑ i, c r i * B r ω (t i)) =
        gaussianReal 0
          (∑ r, ∑ i, ∑ j, c r i * c r j * bridgeCov (t i) (t j)).toNNReal

/-- Euclidean radial profile `x ↦ sqrt(∑_{r < d} B_r(x)^2)` of a `d`-tuple of paths. -/
noncomputable def radialPath {d : ℕ} {Ω : Type*} (B : Fin d → Ω → ℝ → ℝ) (ω : Ω) (x : ℝ) : ℝ :=
  Real.sqrt (∑ r : Fin d, (B r ω x) ^ 2)

/-- The law `μ^{(d)}` on `L^2(0, 1)` of the `d`-dimensional Bessel bridge on `[0, 1]`, realized as
the Euclidean norm of `d` independent standard Brownian bridges (`d = 1` recovers `μ^{|β|}`). -/
def IsBesselBridgeLaw (d : ℕ) (μ : Measure L2Unit) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (B : Fin d → Ω → ℝ → ℝ),
    @IsIndepBrownianBridgeTuple d Ω mΩ P B ∧
    μ = @Measure.map Ω L2Unit mΩ instMeasurableSpaceL2Unit
      (fun ω => toL2Unit (radialPath B ω)) P

/-- `g ∈ C_b^1(ℝ^k)`: continuously differentiable with bounded values and bounded first
derivative. -/
def IsC1Bounded (k : ℕ) (g : (Fin k → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧ (∃ C : ℝ, ∀ x, ‖fderiv ℝ g x‖ ≤ C)

/-- `g ∈ C_b^∞(ℝ^k)`: smooth with bounded iterated derivatives of every order `m : ℕ`. -/
def IsSmoothBounded (k : ℕ) (g : (Fin k → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C

/-- Smooth cylinder test functionals `FC_b^1(L^2(0, 1))` of the form
`F(z) = g((η_1, z)_{L^2}, ..., (η_k, z)_{L^2})` with `g ∈ C_b^1(ℝ^k)` and `η_i ∈ L^2(0, 1)`. -/
def IsCylinderFCb1 (F : L2Unit → ℝ) : Prop :=
  ∃ (k : ℕ) (g : (Fin k → ℝ) → ℝ) (η : Fin k → L2Unit),
    IsC1Bounded k g ∧ ∀ z, F z = g (fun i => inner ℝ (η i) z)

/-- Smooth cylinder test functionals `FC_b^∞(L^2(0, 1))` of the form
`F(z) = g((η_1, z)_{L^2}, ..., (η_k, z)_{L^2})` with `g ∈ C_b^∞(ℝ^k)` and `η_i ∈ L^2(0, 1)`. -/
def IsCylinderFCbSmooth (F : L2Unit → ℝ) : Prop :=
  ∃ (k : ℕ) (g : (Fin k → ℝ) → ℝ) (η : Fin k → L2Unit),
    IsSmoothBounded k g ∧ ∀ z, F z = g (fun i => inner ℝ (η i) z)

/-- Test shifts `h ∈ C_c^2(0, 1)`: `C^2` on `ℝ` with compact support contained in `(0, 1)`. -/
def IsCompactlySupportedC2 (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 h ∧ HasCompactSupport h ∧ tsupport h ⊆ Ioo 0 1

/-- Test shifts `h ∈ C_c^∞(0, 1)`: `C^∞` on `ℝ` with compact support contained in `(0, 1)`. -/
def IsCompactlySupportedSmooth (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧ tsupport h ⊆ Ioo 0 1

/-- Classical Dirichlet Laplacian test functions `D_0^2[0, 1]`: functions admitting a `C^2`
extension to `ℝ` that vanish at the endpoints `0` and `1` (contains both `C_c^2(0, 1)` and all
Dirichlet eigenfunctions `x ↦ sqrt 2 * sin(k * π * x)`). -/
def IsDirichletDomainC2 (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 h ∧ h 0 = 0 ∧ h 1 = 0

/-- The integration-by-parts boundary functional
`Λ_h^μ(F) = E_μ[∂_h F] + E_μ[F * (h'', ·)_{L^2(0, 1)}]` associated to a Borel probability measure
`μ` on `L^2(0, 1)`, a shift direction `h`, and a functional `F : L^2(0, 1) → ℝ`. -/
noncomputable def ibpfBoundary (μ : Measure L2Unit) (h : ℝ → ℝ) (F : L2Unit → ℝ) : ℝ :=
  (∫ z, fderiv ℝ F z (toL2Unit h) ∂μ) +
    ∫ z, F z * inner ℝ (toL2Unit (iteratedDeriv 2 h)) z ∂μ

/-- A Borel probability measure `μ` on `L^2(0, 1)` admits a bounded-variation `H'`-valued Borel
vector-measure representation of its integration-by-parts boundary functional (in the sense of
Grothaus and Renner, `arXiv:2606.11951`, Section 1) if there exist a real Hilbert space `H`, an
injective continuous linear embedding `j : H →L[ℝ] L^2(0, 1)` with dense range containing
`C_c^∞(0, 1)`, and an `H'`-valued Borel vector measure `V` on `L^2(0, 1)` of finite total
variation such that `Λ_h^μ(F) = ⟨u, ∫_{L^2(0, 1)} F dV⟩` for all `h ∈ C_c^∞(0, 1)` with
`j u = toL2Unit h` and all `F ∈ FC_b^1(L^2(0, 1))`. -/
def HasBVVectorMeasureRep (μ : Measure L2Unit) : Prop :=
  ∃ (H : Type) (instN : NormedAddCommGroup H),
    letI : NormedAddCommGroup H := instN
    ∃ (instI : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      letI : InnerProductSpace ℝ H := instI
      ∃ (j : H →L[ℝ] L2Unit) (V : VectorMeasure L2Unit (StrongDual ℝ H)),
        Function.Injective j ∧ DenseRange j ∧
          (∀ h : ℝ → ℝ, IsCompactlySupportedSmooth h → toL2Unit h ∈ range j) ∧
          IsFiniteMeasure (VectorMeasure.variation (V := StrongDual ℝ H) V) ∧
          ∀ (h : ℝ → ℝ) (u : H), IsCompactlySupportedSmooth h → j u = toL2Unit h →
            ∀ F : L2Unit → ℝ, IsCylinderFCb1 F →
              ibpfBoundary μ h F = (∫ᵛ z, F z ∂•V) u

/-- Scalar finite signed Borel measure representability of `F ↦ Λ_h^μ(F)` on `FC_b^∞(L^2(0, 1))`,
written via a difference `ν⁺ - ν⁻` of finite Borel measures on `L^2(0, 1)`. -/
def HasSignedMeasureRep (μ : Measure L2Unit) (h : ℝ → ℝ) : Prop :=
  ∃ νPos νNeg : Measure L2Unit, IsFiniteMeasure νPos ∧ IsFiniteMeasure νNeg ∧
    ∀ F : L2Unit → ℝ, IsCylinderFCbSmooth F →
      ibpfBoundary μ h F = (∫ z, F z ∂νPos) - ∫ z, F z ∂νNeg

/-- An `H'`-valued Borel vector measure `V` on `L^2(0, 1)` has bounded Bartle-Dunford-Schwartz
semivariation if for every `u : H` the scalar set function `B ↦ V B u` is the difference of two
finite Borel measures (equivalently `sup_{B ∈ B(L^2)} ‖V B‖ < ∞`). -/
def HasFiniteSemivariation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : VectorMeasure L2Unit (StrongDual ℝ H)) : Prop :=
  ∀ u : H, ∃ νPos νNeg : Measure L2Unit, IsFiniteMeasure νPos ∧ IsFiniteMeasure νNeg ∧
    ∀ B : Set L2Unit, MeasurableSet B → V B u = νPos.real B - νNeg.real B

/-- Predicate asserting that `F : L^2(0, 1) → ℝ` has `α`-Holder norm at most `C` on `L^2(0, 1)`:
`|F z| ≤ C` and `|F z₁ - F z₂| ≤ C * ‖z₁ - z₂‖ ^ α` for all `z, z₁, z₂ ∈ L^2(0, 1)`. -/
def HasHolderBoundL2 (α C : ℝ) (F : L2Unit → ℝ) : Prop :=
  (∀ z, |F z| ≤ C) ∧ ∀ z₁ z₂, |F z₁ - F z₂| ≤ C * ‖z₁ - z₂‖ ^ α

/-- Predicate that `z : L^2(0, 1)` admits a continuous representative `f` on `[0, 1]` vanishing at
`0` and `1` (the subspace `[C_0[0, 1]] ⊂ L^2(0, 1)` of Grothaus and Renner). -/
def HasC0Representative (z : L2Unit) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧ z = toL2Unit f

/-- Supremum-norm open ball `{z ∈ [C_0[0, 1]] : ∀ x ∈ [0, 1], |z̄(x) - f(x)| < r}` inside
`L^2(0, 1)`, used to characterize the `(C_0[0, 1], ‖·‖_∞)`-supports of the Grothaus-Renner
total-variation measures `‖σ^{(a)}‖` and `‖ν‖` (`arXiv:2606.11951`, Lemma 5.23 and Remark 5.28). -/
def c0SupBall (f : ℝ → ℝ) (r : ℝ) : Set L2Unit :=
  {z : L2Unit | ∃ g : ℝ → ℝ, HasC0Representative z g ∧ ∀ x ∈ Icc (0 : ℝ) 1, |g x - f x| < r}

/-- The interior-zero-hit set `{z ∈ [C_0[0, 1]] : ∃ a ∈ (0, 1), z̄(a) = 0}` inside `L^2(0, 1)`, a
proper dense subset of `(C_0[0, 1], ‖·‖_∞)` on which `‖ν‖` concentrates while having full
`(C_0[0, 1], ‖·‖_∞)`-support. -/
def c0InteriorZeroSet : Set L2Unit :=
  {z : L2Unit | ∃ g : ℝ → ℝ, HasC0Representative z g ∧ ∃ a ∈ Ioo (0 : ℝ) 1, g a = 0}

/-- Smooth compactly supported symmetric bump `u ↦ φ_1(1 + u) * φ_1(1 - u)` on `(-1, 1)`, equal to
`1` at `0`, built from `Real.smoothTransition`. -/
noncomputable def stdBump (u : ℝ) : ℝ :=
  Real.smoothTransition (1 + u) * Real.smoothTransition (1 - u)

/-- Positive normalizing integral `∫ u : ℝ, stdBump u` of `stdBump`. -/
noncomputable def stdBumpMass : ℝ :=
  ∫ u : ℝ, stdBump u

/-- Unit-mass smooth mollifier `ρ_{a, δ}(x) = (δ * stdBumpMass)⁻¹ * stdBump ((x - a) / δ)` centered
at `a` with support in `[a - δ, a + δ]`. -/
noncomputable def mollifier (a δ x : ℝ) : ℝ :=
  if 0 < δ then (δ * stdBumpMass)⁻¹ * stdBump ((x - a) / δ) else 0

/-- Smooth multipoint boundary cylinder probe
`F_{S, η, δ}(z) = ∏_{a ∈ S} φ_1((ρ_{a, δ}, z)_{L^2(0, 1)} / η)` in `FC_b^∞(L^2(0, 1))`, taking
values in `[0, 1]` everywhere on `L^2(0, 1)`. -/
noncomputable def multipointProbe (S : Finset ℝ) (η δ : ℝ) (z : L2Unit) : ℝ :=
  ∏ a ∈ S, Real.smoothTransition (inner ℝ (toL2Unit (mollifier a δ)) z / η)

/-- Point-positivity density `ρ^a(z) = 1_{[0, ∞)}(z̄_a)` for `z ∈ [C_0[0, 1]]` (extended by `0`
outside `[C_0[0, 1]]`), from Grothaus and Renner, `arXiv:2606.11951`, Abstract and Section 1. -/
noncomputable def rhoPoint (a : ℝ) (z : L2Unit) : ℝ :=
  @dite ℝ (∃ f : ℝ → ℝ, HasC0Representative z f) (Classical.propDecidable _)
    (fun h => if 0 ≤ Classical.choose h a then 1 else 0) (fun _ => 0)

/-- Occupation-time density `ρ(z) = ∫_0^1 1_{[0, ∞)}(z̄_x) dx` for `z ∈ [C_0[0, 1]]` (extended by
`0` outside `[C_0[0, 1]]`), from Grothaus and Renner, `arXiv:2606.11951`, Abstract and Section 1. -/
noncomputable def rhoOccupation (z : L2Unit) : ℝ :=
  @dite ℝ (∃ f : ℝ → ℝ, HasC0Representative z f) (Classical.propDecidable _)
    (fun h => (volume (Ioo (0 : ℝ) 1 ∩ {x : ℝ | 0 ≤ Classical.choose h x})).toReal)
    (fun _ => 0)

/-- The `C_b^1(L^2(0, 1))` class: bounded Fréchet-differentiable functionals with continuous and
bounded derivative. -/
def IsCb1Functional (F : L2Unit → ℝ) : Prop :=
  Differentiable ℝ F ∧ Continuous (fderiv ℝ F) ∧
    (∃ C : ℝ, ∀ z, |F z| ≤ C) ∧ (∃ C : ℝ, ∀ z, ‖fderiv ℝ F z‖ ≤ C)

/-- A finite-rank smooth test vector field `G(z) = ∑_{i < m} g_i(z) * l_i` in `(C_b^1)_{D_0^2[0,1]}`
(Grothaus and Renner, `arXiv:2606.11951`, Section 2.2), paired with its formal Gaussian divergence
`D^* G(z) = ∑_{i < m} (-∂_{l_i} g_i(z) - g_i(z) * (l_i'', z)_{L^2(0, 1)})`. -/
structure TestVectorField where
  /-- Number of summands. -/
  rank : ℕ
  /-- Smooth bounded scalar coefficient functionals `g_i ∈ C_b^1(L^2(0, 1))`. -/
  coeff : Fin rank → L2Unit → ℝ
  /-- Dirichlet-Laplacian direction functions `l_i ∈ D_0^2[0, 1]`. -/
  dir : Fin rank → ℝ → ℝ
  /-- Each coefficient belongs to `FC_b^1(L^2(0, 1))` (hence to `C_b^1(L^2(0, 1))`). -/
  coeff_fcb1 : ∀ i, IsCylinderFCb1 (coeff i)
  /-- Each direction belongs to `D_0^2[0, 1]`. -/
  dir_domain : ∀ i, IsDirichletDomainC2 (dir i)

/-- Evaluation `G(z) ∈ L^2(0, 1)` of a `TestVectorField`. -/
noncomputable def TestVectorField.eval (G : TestVectorField) (z : L2Unit) : L2Unit :=
  ∑ i : Fin G.rank, G.coeff i z • toL2Unit (G.dir i)

/-- Pointwise evaluation `G(z)(x) ∈ ℝ` of a `TestVectorField`. -/
noncomputable def TestVectorField.evalAt (G : TestVectorField) (z : L2Unit) (x : ℝ) : ℝ :=
  ∑ i : Fin G.rank, G.coeff i z * G.dir i x

/-- Formal Brownian-bridge divergence `D^* G(z)` from Equation (6) of `arXiv:2606.11951`
(since `A l = -(1 / 2) l''`, we have `2 ⟨A l, z⟩ = -⟨l'', z⟩`). -/
noncomputable def TestVectorField.divAdj (G : TestVectorField) (z : L2Unit) : ℝ :=
  ∑ i : Fin G.rank,
    (-fderiv ℝ (G.coeff i) z (toL2Unit (G.dir i)) -
      G.coeff i z * inner ℝ (toL2Unit (iteratedDeriv 2 (G.dir i))) z)

/-- Normalized Dirichlet Laplacian eigenfunctions `e_k(x) = sqrt 2 * sin((k + 1) * π * x)` for
`k : ℕ` (corresponding to `j = k + 1 ≥ 1`). -/
noncomputable def dirichletEigenfun (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)

/-- Spectral Dirichlet-Sobolev squared norm `‖u‖_{H_s}^2 = ∑_{k ≥ 0} ((k + 1) * π)^{2 s} ⟨e_k, u⟩^2`
on `L^2(0, 1)` (so `s = 0` recovers `‖u‖_{L^2}^2` and `s = 1` recovers the homogeneous `H_0^1`
Dirichlet norm `‖u'‖_{L^2}^2`). -/
noncomputable def spectralSobolevNormSq (s : ℝ) (u : L2Unit) : ℝ :=
  ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * s) *
    (inner ℝ (toL2Unit (dirichletEigenfun k)) u) ^ 2

/-- Membership of a bounded Borel density `f : L^2(0, 1) → ℝ` in `BV(L^2(0, 1), L^2(0, 1))`
(Grothaus and Renner, `arXiv:2606.11951`, Section 2.2 and Remark 5.28): uniform boundedness of
`∫ (D^* G)(z) f(z) dμ^β(z)` over all test vector fields `G` with `sup_z ‖G(z)‖_{L^2(0, 1)} ≤ 1`. -/
def InBVL2L2 (μ : Measure L2Unit) (f : L2Unit → ℝ) : Prop :=
  ∃ M : ℝ, ∀ G : TestVectorField, (∀ z, ‖G.eval z‖ ≤ 1) →
    ∫ z, G.divAdj z * f z ∂μ ≤ M

/-- Membership of a bounded Borel density `f : L^2(0, 1) → ℝ` in the fractional Dirichlet-Sobolev
BV class `BV(L^2(0, 1), H_s)` (`s ≥ 0`): uniform boundedness of `∫ (D^* G)(z) f(z) dμ^β(z)` over
all test vector fields `G` with `sup_z ‖G(z)‖_{H_s}^2 ≤ 1`. -/
def InBVSobolev (μ : Measure L2Unit) (s : ℝ) (f : L2Unit → ℝ) : Prop :=
  ∃ M : ℝ, ∀ G : TestVectorField,
    (∀ z, Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * s) *
        (inner ℝ (toL2Unit (dirichletEigenfun k)) (G.eval z)) ^ 2) ∧
      spectralSobolevNormSq s (G.eval z) ≤ 1) →
    ∫ z, G.divAdj z * f z ∂μ ≤ M

/-- Closed mean-zero submodule `{g ∈ L^2(0, 1) | ⟨1, g⟩_{L^2(0, 1)} = 0}` representing weak
derivatives of elements in the homogeneous Dirichlet Sobolev space `H_0^1(0, 1)`. -/
noncomputable abbrev H01Submodule : Submodule ℝ L2Unit :=
  LinearMap.ker (innerSL ℝ (toL2Unit (fun _ => (1 : ℝ)))).toLinearMap

/-- Homogeneous Dirichlet Sobolev Hilbert space `H_0^1(0, 1)`, endowed with its canonical complete
inner-product structure `‖g‖ = ‖h'‖_{L^2(0, 1)}` inherited from `L^2(0, 1)`. -/
noncomputable abbrev H01Dirichlet : Type :=
  ↥H01Submodule

/-- Continuous representative `x ↦ ∫_{t ∈ (0, x)} g(t) dt` of an element `g ∈ H_0^1(0, 1)`. -/
noncomputable def evalH01 (g : H01Dirichlet) (x : ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) x, (toLp g.1 : ℝ → ℝ) t ∂unitMeasure

/-! ## Section 2: `L^2(0, 1)` Preliminaries, Separability, and Levy-Ciesielski Bridge Laws -/

open Real (log sin cos arccos smoothTransition toNNReal)
open ENNReal (ofReal)
open Complex (I)
open Metric (ball)
open Set (uIcc)
open Function (Injective)
open ContinuousLinearMap (inl inr apply proj)
private abbrev eC:=ℝ
private noncomputable instance {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
 ENormedAddCommMonoid (StrongDual ℝ H) :=
 @NormedAddCommGroup.toENormedAddCommMonoid _ ContinuousLinearMap.toNormedAddCommGroup
noncomputable instance instENormedStrongDualH01 :
    ENormedAddCommMonoid (StrongDual ℝ H01Dirichlet) :=
  @NormedAddCommGroup.toENormedAddCommMonoid _ ContinuousLinearMap.toNormedAddCommGroup
instance instIsBoundedSMulStrongDualH01 : IsBoundedSMul ℝ (StrongDual ℝ H01Dirichlet) :=
  @NormedSpace.toIsBoundedSMul ℝ _ _ ContinuousLinearMap.toSeminormedAddCommGroup
    ContinuousLinearMap.toNormedSpace
private abbrev eE : Set eC:=Icc 0 1
private abbrev eF : Set eC:=Ioo 0 1
private alias eM := Filter.Eventually.of_forall
private alias ⟨_, eN⟩ := sub_pos
private noncomputable abbrev eO:=nhdsWithin (0 : ℝ) (Ioi 0)
private alias eP := Real.sqrt_nonneg
private alias ⟨_, eQ⟩ := inv_pos
private alias ⟨_, eR⟩ := inv_nonneg
private alias ⟨_, eS⟩ := Real.sqrt_pos
private alias ⟨_, eT⟩ := abs_lt
private alias ⟨_, eU⟩ := abs_le
private alias ⟨eV, eW⟩ := Finset.mem_range
private noncomputable abbrev e4:=Real.smoothTransition
private noncomputable abbrev eX:=deriv Real.smoothTransition
private noncomputable abbrev e5:=unitMeasure
private noncomputable abbrev e7:=Real.toNNReal
private abbrev e8:=Finset.range
private noncomputable abbrev e0 (f : ℝ -> ℝ) := iteratedDeriv 2 f
private noncomputable abbrev eY {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) := inner ℝ x y
private noncomputable abbrev eZ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E -> F) (x : E) := fderiv ℝ f x
private abbrev fa {α β : Type*} [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [MeasurableSpace α] (f : α -> β)
    (μ : Measure α) := AEStronglyMeasurable f μ
private abbrev fb {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [ContinuousENorm β] (f : α -> β) (μ : Measure α := by volume_tac) :=
  Integrable f μ
private abbrev fd {α : Type*} [MeasurableSpace α] (s : Set α) := MeasurableSet s
private abbrev fe {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α -> β) := Measurable f
private abbrev ff {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] (f : α -> β)
    (s : Set α) := ContinuousOn f s
private abbrev fg {α : Type*} (p : α -> Prop) (l : Filter α) := Filter.Eventually p l
private abbrev fi {α : Type*} [Preorder α] := Filter.atTop (α:=α)
private abbrev fj (f : ℝ -> ℝ) := MemLp f 2 unitMeasure
private abbrev fk {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] (f : α -> β) :=
  Continuous f
private abbrev fl {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : WithTop ℕ∞) (f : E -> F) := ContDiff ℝ n f
private noncomputable abbrev fq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) := Measure.restrict μ s
private abbrev fr {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [ContinuousENorm β] (f : α -> β) (s : Set α) (μ : Measure α := by volume_tac) :=
  IntegrableOn f s μ
private abbrev fs {α β : Type*} [TopologicalSpace α] [Zero β] (f : α -> β) :=
  HasCompactSupport f
private abbrev ft {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E -> F) (x : E) := DifferentiableAt ℝ f x
private abbrev fu {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E -> F) := Differentiable ℝ f
private abbrev fv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : WithTop ℕ∞) (f : E -> F) (x : E) :=
  ContDiffAt ℝ n f x
private abbrev fw {α β : Type*} [UniformSpace α] [UniformSpace β] (f : α -> β)
    (s : Set α) := UniformContinuousOn f s
private abbrev fI (α : Type*) [MeasurableSpace α] := Measure α
private abbrev fF {α : Type*} [MeasurableSpace α] (μ : Measure α) :=
  IsProbabilityMeasure μ
private abbrev fG {α : Type*} [MeasurableSpace α] (μ : Measure α) := IsFiniteMeasure μ
private noncomputable abbrev fJ (v : ℝ≥0) := gaussianPDFReal 0 v
private noncomputable abbrev fy:=gaussianReal 0
private alias fz:=Continuous.intervalIntegrable
private noncomputable abbrev fK {α β : Type*} [Zero β] (s : Set α) (f : α -> β) :=
  Set.indicator s f
private alias fL:=Real.smoothTransition.continuous
private alias fM:=measurable_const
private alias fN:=continuous_const
private alias fO:=continuous_id
private alias fP:=measurable_id
private abbrev fB (f : ℝ -> ℝ) (f' x : ℝ) := HasDerivAt f f' x
private abbrev fC {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E -> F) (f' : E →L[ℝ] F) (x : E) :=
  HasFDerivAt f f' x
private abbrev fD {E : Type*} [NormedAddCommGroup E] (f : ℝ -> E) (μ : Measure ℝ)
    (a b : ℝ) := IntervalIntegrable f μ a b
private noncomputable abbrev fE {α : Type*} [TopologicalSpace α] (x : α) := nhds x
private noncomputable abbrev fQ:=Real.exp
private abbrev fR {α : Type*} [PseudoMetricSpace α] (x : α) (r : ℝ) := Metric.ball x r
private abbrev fS (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :=
  StrongDual ℝ E
private abbrev fT (α : Type*) [MeasurableSpace α] (M : Type*) [AddCommMonoid M]
    [TopologicalSpace M] := VectorMeasure α M
private abbrev fU {α β : Type*} [TopologicalSpace α] [Zero β] (f : α -> β) := tsupport f
private abbrev fV {α β : Type*} (f : α -> β) := Function.Injective f
private noncomputable abbrev fW:=toL2Unit
private alias fY:=Ioo_subset_Icc_self
private alias fZ:=Real.norm_eq_abs
private alias f1:=Real.smoothTransition.nonneg
private alias f2:=mul_le_mul_of_nonneg_left
private noncomputable abbrev f3:=dirichletEigenfun
private alias f4:=mul_le_mul_of_nonneg_right
private alias f5:=measurableSet_Ioo
private alias f6:=abs_of_nonneg
private alias f7:=integrable_const
private noncomputable abbrev f8:=mollifier
private alias f9:=mul_le_of_le_one_right
private alias ga:=Finset.sum_congr
private alias gb:=integral_congr_ae
private alias gd:=continuousOn_const
private abbrev gf:=L2Unit
private noncomputable abbrev gg:=bridgeCov
private alias gh:=integral_const_mul
private alias gi:=Real.smoothTransition.le_one
private alias gj:=lt_of_lt_of_le
private alias gk:=mul_nonneg
private alias gl:=Real.smoothTransition.contDiff
private alias go:=abs_nonneg
private alias gq:=ae_restrict_mem
private alias gr:=intervalIntegral.integral_of_le
private abbrev gs:=IsDirichletDomainC2
private alias gu:=mul_le_of_le_one_left
private alias gv:=le_max_left
private alias gw:=tendsto_integral_of_dominated_convergence
private lemma gx {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance
private lemma mAbs {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun x => |f x|) :=
  continuous_abs.measurable.comp hf
private alias gz:=integral_map
private alias gA:=tendsto_const_nhds
private alias gB:=le_max_right
private alias gC:=smul_eq_mul
private noncomputable abbrev gD:=multipointProbe
private noncomputable abbrev gE:=Complex.exp
private alias gF:=abs_of_pos
private alias gG:=norm_nonneg
private alias gH:=integral_mono_of_nonneg
private alias gI:=lt_of_le_of_lt
private alias gJ:=Real.dist_eq
private alias gK:=abs_mul
private alias gL:=gaussianPDFReal_nonneg
private alias gM:=intervalIntegral.integral_congr
private alias gN:=Finset.mul_sum
private alias gO:=le_trans
private alias gP:=tendsto_integral_filter_of_dominated_convergence
private alias gQ:=abs_integral_le_integral_abs
private alias gR:=Finset.sum_le_sum
private alias gS:=intervalIntegral.integral_eq_sub_of_hasDerivAt
private alias ⟨_,gT⟩:=measurable_pi_iff
private alias gV:=measureReal_nonneg
private alias gW:=ne_of_gt
private abbrev gX {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : Ω -> ℝ -> ℝ) := IsBrownianBridgeProcess P β
private alias gY:=ofReal_integral_eq_lintegral_ofReal
private alias gZ:=integral_Ioc_eq_integral_Ioo
private noncomputable abbrev g0:=stdBumpMass
private alias g3:=le_of_lt
private alias g4:=measurable_pi_apply
private alias g5:=mul_pos
private alias g6:=Finset.sum_range_succ
private alias g7:=Finset.prod_nonneg
private alias g8:=mul_le_mul
private alias g9:=Real.coe_toNNReal
private alias ho:=indicator_of_notMem
private alias hD:=integrable_map_measure
private alias hH:=Real.sq_sqrt
private alias hJ:=Finset.measurable_sum
private alias hO:=intervalIntegral.integral_const_mul
private alias hQ:=Real.smoothTransition.one_of_one_le
private alias hT:=Finset.sum_sub_distrib
private alias hX:=Complex.norm_exp_ofReal_mul_I
private alias h9:=Nat.succ_le_of_lt
private alias ia:=min_le_right
private alias ib:=intervalIntegral.integral_mul_deriv_eq_deriv_mul
private alias ie:=tendsto_nhds_unique
private alias ig:=continuous_fst
private alias ii:=Finset.prod_le_one₀
private alias ij:=min_eq_left
private noncomputable abbrev ik:=ibpfBoundary
private abbrev il (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : Fin d -> Ω -> ℝ -> ℝ) := IsIndepBrownianBridgeTuple d P B
private alias io:=Real.pi_pos
private alias ip:=mul_assoc
private alias iq:=integral_nonneg
private alias ir:=Real.sqrt_le_sqrt
private alias iu:=indicator_of_mem
private alias iv:=Finset.mem_range
private alias ⟨_,iw⟩:=sub_nonneg
private alias ix:=ENNReal.toReal_ofReal
private alias iy:=mul_comm
private alias iz:=ENNReal.ofReal_le_ofReal
private alias iA:=max_eq_right
private alias iB:=Real.smoothTransition.zero_of_nonpos
private alias iD:=abs_real_inner_le_norm
private alias iE:=Finset.measurable_prod
private alias iF:=integral_mul_const
private alias iG:=integral_indicator
private alias iH:=one_mul
private alias iJ:=isCompact_Icc
private abbrev iK:=IsCylinderFCbSmooth
private abbrev iL:=IsBrownianBridgeLaw
private alias iM:=measurableSet_le
private alias iO:=Finset.abs_sum_le_sum_abs
private alias iP:=min_le_left
private alias iQ:=sq_nonneg
private alias iR:=min_eq_right
private alias iS:=measurableSet_Ico
private alias iT:=intervalIntegrable_const
private alias iU:=integral_gaussianReal_eq_integral_smul
private alias iV:=image_eq_zero_of_notMem_tsupport
private alias iW:=continuous_snd
private alias iX:=contDiff_const
private alias iY:=Finset.mem_of_mem_erase
private alias iZ:=integral_finsetSum
private alias i0:=half_pos
private alias i1:=intervalIntegral.integral_const
private alias i2:=probReal_univ
private alias i3:=Real.sqrt_mul
private alias i4:=Real.exp_pos
private alias i5:=self_mem_nhdsWithin
private alias i6:=gaussianPDFReal_def
private alias i7:=div_le_div_iff_of_pos_right
private alias i8:=measurable_snd
private alias i9:=integral_add
private alias ja:=measurableSet_Icc
private alias jb:=iteratedDeriv_one
private alias jc:=Real.two_pi_pos
private alias jd:=div_le_one
private alias je:=measurable_fst
private alias jf:=intervalIntegral.integral_mono_on
private alias jg:=dist_eq_norm
private alias jh:=mul_zero
private alias ji:=inter_eq_self_of_subset_left
private alias jj:=memLp_const
private alias ⟨_,jk⟩:=ENNReal.ofReal_pos
private alias jl:=Nat.cast_nonneg
private alias jm:=measurableSet_Ioc
private alias jn:=Finset.mem_filter
private alias jo:=measure_ne_top
private alias jp:=Finset.sum_mul
private alias jq:=div_lt_div_iff_of_pos_right
private alias jr:=sub_zero
private alias ⟨_,js⟩:=Real.toNNReal_pos
private alias jt:=ENNReal.toReal_le_of_le_ofReal
private alias ju:=real_inner_self_eq_norm_sq
private alias jv:=Measure.map_map
private abbrev jw:=H01Dirichlet
private alias jx:=Measure.restrict_restrict
private alias jy:=charFun_gaussianReal
private alias jz:=Metric.ball_mem_nhds
private alias ⟨_,jA⟩:=WithTop.coe_le_coe
private alias jB:=measureReal_le_one
private alias ⟨jC,_⟩:=Metric.uniformContinuousOn_iff
private abbrev jD:=IsReflectedBrownianBridgeLaw
private alias jE:=mul_one
private alias jF:=continuous_norm
private alias jG:=eq_or_lt_of_le
private abbrev jH:=IsCb1Functional
private alias jI:=Finset.sum_const
private alias jJ:=gaussianReal_of_var_ne_zero
private alias jK:=charFunDual_apply
private alias jL:=Measure.map_apply
private alias jM:=max_eq_left
private alias jN:=if_pos
private alias jO:=measurableSet_singleton
private alias jP:=Real.sqrt_sq
private alias jQ:=abs_add_le
private alias jR:=Finset.sum_eq_single
private alias ⟨jS,_⟩:=Finset.mem_filter
private alias jT:=Finset.sum_eq_zero
private alias jU:=Finset.ne_of_mem_erase
private alias jV:=integral_prod
private alias jW:=zero_lt_one
private alias jX:=le_abs_self
private alias jY:=continuous_apply
private alias jZ:=intervalIntegral.integral_sub
private alias j0:=integral_sub
private alias j1:=half_lt_self
private noncomputable abbrev j2:=stdBump
private alias j3:=measureReal_def
private alias j4:=continuousOn_id
private alias j5:=Complex.exp_add
private alias j6:=charFun_apply_real
private alias j7:=measure_mono
private alias j8:=Nat.lt_floor_add_one
private alias j9:=integral_mono_ae
private alias ka:=zero_mul
private alias kb:=one_le_two
private alias ⟨_,kc⟩:=Real.exp_le_exp
private alias kd:=Real.abs_sin_le_one
private alias ke:=lt_or_gt_of_ne
private alias kf:=div_eq_mul_inv
private alias kg:=Finset.sum_comm
private alias kh:=add_le_add
private noncomputable abbrev ki:=rhoOccupation
private alias kj:=le_rfl
private alias ⟨_,kk⟩:=Real.sqrt_le_one
private alias kl:=exists_nat_gt
private alias km:=nsmul_eq_mul
private alias kn:=Finset.sum_le_sum_of_subset_of_nonneg
private alias ko:=sub_self
private alias kp:=integral_const
private alias kq:=continuous_pow
private abbrev kr:=IsCylinderFCb1
private alias ks:=zero_le_two
private alias kt:=tendsto_finsetSum
private alias ku:=Finset.sum_nonneg
private alias ⟨kv,_⟩:=Finset.mem_image
private alias kw:=Finset.induction_on
private abbrev kx:=IsSmoothBounded
private alias ky:=le_total
private alias kz:=mul_lt_of_lt_one_right
private alias kA:=Measure.restrict_apply
private alias kB:=Complex.continuous_exp
private alias kC:=abs_of_neg
private alias ⟨kD,_⟩:=not_lt
private alias kE:=norm_smul
private alias kF:=congr_arg
private alias ⟨_,kG⟩:=Metric.continuousWithinAt_iff'
private alias kH:=hasDerivAt_const
private alias kI:=charFun_apply
private alias kJ:=abs_of_nonpos
private alias kK:=integrable_gaussianPDFReal
private alias kL:=div_le_div_of_nonneg_right
private abbrev kM:=IsCompactlySupportedSmooth
private alias kN:=Real.mul_self_sqrt
private alias kO:=ENNReal.ofReal_lt_top
private alias kP:=le_of_eq
private alias kQ:=continuous_abs
private alias ⟨kR,_⟩:=abs_le
private alias kS:=measurable_coe_real_ereal
private alias kT:=div_le_div_of_nonneg_left
private alias kU:=Complex.continuous_ofReal
private alias kW:=measurable_of_tendsto_metrizable
private noncomputable abbrev kX:=rhoPoint
private alias kY:=continuous_finsetSum
private alias kZ:=Set.indicator_of_mem
private alias k0:=Real.continuous_sqrt
private alias k1:=Nat.pow_le_pow_right
private alias k2:=Metric.tendsto_atTop
private alias k4:=inner_smul_left
private alias k5:=measurableSet_Ioi
private alias k6:=Finset.card_range
private alias k7:=integral_indicator_const
private alias k8:=intervalIntegral.abs_integral_le_integral_abs
private alias k9:=gt_mem_nhds
private alias la:=mul_pow
private alias lb:=dif_pos
private alias lc:=Real.rpow_add
private alias ld:=smul_apply
private alias lf:=one_le_div
private abbrev lg:=HasC0Representative
private alias lh:=continuousOn_fst
private alias li:=intervalIntegral.integral_neg
private alias lj:=ContinuousLinearMap.le_opNorm
private alias ll:=Measure.ext_of_charFun
private alias lm:=Finset.sum_neg_distrib
private alias ln:=integrableOn_const
private alias lo:=Real.sin_pos_of_pos_of_lt_pi
private alias lp:=pow_succ
private alias lq:=lt_trans
private alias lr:=one_ne_zero
private alias ls:=Real.exp_add
private alias lu:=lt_min
private alias lv:=div_pos
private alias lw:=abs_neg
private alias lx:=real_inner_comm
private alias ly:=integral_mono
private alias lz:=Real.sqrt_div
private alias lA:=Real.rpow_mul
private alias lB:=withDensity_apply
private alias lC:=measure_mono_null
private alias lD:=Real.rpow_natCast
private alias lE:=Finset.sum_insert
private alias lF:=add_zero
private alias lG:=Measure.ext_of_charFunDual
private alias ⟨lH,_⟩:=Function.notMem_support
private alias lI:=Real.rpow_pos_of_pos
private alias lK:=le_of_sq_le_sq
private alias lL:=Measure.restrict_apply_le
private alias lM:=ContinuousLinearMap.lsmul
private alias lN:=measurableSet_lt
private alias lO:=uIcc_of_le
private alias ⟨_,lP⟩:=not_le
private alias lQ:=integral_neg
private alias lR:=Nat.floor_le
private alias lS:=Real.abs_cos_le_one
private alias lT:=Ioc_subset_Icc_self
private alias lU:=zero_add
private alias lV:=ContinuousLinearMap.opNorm_lsmul_le
private alias lW:=Measure.restrict_le_self
private alias lX:=Real.sin_nonneg_of_nonneg_of_le_pi
private alias lY:=sq_pos_of_pos
private alias lZ:=Real.rpow_neg
private alias l0:=nhdsWithin_le_nhds
private alias l1:=measure_Icc_lt_top
private alias l2:=iteratedDeriv_succ
private alias l3:=add_left_injective
private alias l4:=if_neg
private alias l5:=Set.indicator_of_notMem
private alias l6:=measurePreserving_eval_infinitePi
private alias l8:=abs_zero
private alias ⟨_,l9⟩:=abs_pos
private alias ⟨ma,_⟩:=Metric.continuousWithinAt_iff
private alias mb:=tendsto_rpow_neg_atTop
private alias mc:=Filter.mem_of_superset
private alias md:=setLIntegral_mono
private alias me:=setIntegral_const
private alias mf:=Real.sqrt_eq_rpow
private alias mg:=Fin.sum_univ_succ
private alias ⟨_,mh⟩:=mem_iUnion
private alias ml:=div_eq_inv_mul
private alias mm:=le_of_not_ge
private alias mn:=setIntegral_congr_fun
private alias ⟨mo,_⟩:=nonpos_iff_eq_zero
private alias ⟨_,mq⟩:=mem_inf_principal
private alias mr:=setIntegral_one_eq_measureReal
private alias ms:=norm_integral_le_integral_norm
private alias mt:=div_nonpos_of_nonpos_of_nonneg
private alias mu:=Real.one_sub_inv_le_log_of_pos
private alias mv:=Measure.integral_comp_mul_left
private alias mw:=Finset.card_image_of_injective
private alias mx:=zero_sub
private alias my:=one_smul
private alias mz:=inner_smul_right
private alias mA:=continuousOn_snd
private alias mC:=integrable_finsetSum
private alias mD:=Real.rpow_one
private alias mE:=mem_iUnion
private alias ⟨mG,_⟩:=abs_lt
private alias mH:=tendsto_measure_iInter_atTop
private alias mI:=Finset.measurableSet_biInter
private alias mJ:=two_ne_zero
private alias mK:=contDiff_id
private alias mL:=Nat.le_succ
private alias ⟨_,mM⟩:=sub_ne_zero
private alias ⟨_,mN⟩:=neg_lt_zero
private alias mP:=innerSL_apply_apply
private alias mQ:=eventually_ge_atTop
private alias mR:=ENNReal.toReal_mono
private alias mS:=Complex.ofReal_zero
private alias mT:=one_div
private alias mU:=abs_lt
private alias mV:=Nat.cast_sub
private alias mW:=nonpos_of_mul_nonpos_right
private alias mX:=nonneg_of_mul_nonneg_right
private alias mY:=Real.log_le_sub_one_of_pos
private alias ⟨mZ,_⟩:=Metric.continuousOn_iff
private alias ⟨m0,_⟩:=Metric.continuousAt_iff
private alias m4:=Finset.prod_eq_one
private alias m5:=ENNReal.ofReal_mul
private alias ⟨_,m6⟩:=sub_nonpos
private alias ⟨_,m7⟩:=neg_nonpos
private alias m8:=inner_sub_left
private alias m9:=Real.two_le_pi
private alias na:=lt_irrefl
private alias nc:=mem_iInter
private alias nd:=div_pow
private alias nf:=map_smul
private alias ng:=integrable_indicator_iff
private alias nh:=lt_mem_nhds
private alias ni:=le_antisymm
private alias nj:=mem_inter_iff
private alias nk:=Real.sqrt_inv
private alias nl:=setIntegral_le_integral
private alias nm:=mul_lt_mul_of_pos_right
private alias ⟨_,np⟩:=Real.exp_le_one_iff
private alias ns:=add_le_add_right
private alias nt:=Finset.sum_image
private alias nu:=Finset.sum_apply
private alias nv:=neg_mul
private alias nw:=mul_inv
private alias nx:=tendsto_inv_atTop_zero
private alias ny:=norm_tsum_le_tsum_norm
private alias nz:=mul_lt_mul_of_pos_left
private alias nA:=measurable_gaussianPDF
private alias nB:=abs_sub_abs_le_abs_sub
private alias nC:=norm_sub_rev
private alias nD:=abs_sub_comm
private alias nE:=Prod.dist_eq
private alias nF:=Lp.coeFn_sub
private alias nG:=subset_tsupport
private alias nH:=Real.volume_Icc
private alias nI:=Real.log_le_log
private alias nJ:=Nat.le_add_left
private alias ⟨_,nK⟩:=Nat.cast_lt
private alias nL:=not_and_or
private alias nM:=neg_le_abs
private alias nO:=neg_div
private alias nP:=mem_Icc
private alias nQ:=iIndepFun_infinitePi
private alias ⟨_,nR⟩:=Real.one_le_sqrt
private alias nS:=Metric.mem_ball_self
private alias nU:=not_le
private alias nV:=ofReal_norm
private alias nW:=neg_one_mul
private alias nX:=Lp.norm_def
private alias nY:=iteratedDeriv_const
private alias ⟨_,nZ⟩:=continuousOn_pi
private alias n0:=Real.sin_nat_mul_pi
private alias n1:=Real.hasDerivAt_sin
private alias n2:=ENNReal.toReal_zero
private alias n3:=zero_pow
private alias n4:=min_self
private alias n5:=mem_univ
private alias n6:=div_self
private alias n7:=zero_smul
private alias n8:=mul_add
private alias n9:=Nat.log
private alias oa:=setLIntegral_const
private alias ob:=integral_prod_symm
private alias oc:=innerSL_apply_norm
private alias od:=Nat.one_le_two_pow
private alias oe:=Nat.eq_zero_or_pos
private alias og:=Metric.isOpen_ball
private alias oh:=ENNReal.toReal_pos
private alias oi:=Complex.ofReal_one
private alias oj:=le_top
private alias ok:=pow_nonneg
private alias ol:=squeeze_zero_norm
private alias om:=lintegral_mono_ae
private alias oo:=integral_prod_mul
private alias op:=Nat.le_succ_of_le
private alias oq:=Finset.prod_congr
private alias ⟨_,os⟩:=sq_le_sq
private alias ot:=mem_preimage
private alias ou:=Real.log_exp
private alias ov:=Nat.floor_lt
private alias ow:=Nat.cast_one
private abbrev ox:=c0InteriorZeroSet
private alias oy:=neg_zero
private alias oz:=measure_union_le
private alias oA:=eLpNorm_sub_comm
private alias oB:=eLpNorm_congr_ae
private alias oC:=Nat.succ_ne_zero
private alias oD:=Fintype.card_coe
private alias oE:=Finset.mem_sigma
private alias oF:=Fin.sum_univ_two
private alias oG:=Fin.sum_univ_one
private lemma ef : e5 univ=1:=by simp[e5,Real.volume_Ioo]
private instance instIsProbabilityMeasureUnit : IsProbabilityMeasure unitMeasure := ⟨ef⟩
private lemma eu (y z : gf) : @inner ℝ (Lp eC 2 e5) _ (toLp y) (toLp z)=eY y z:=rfl
private lemma aa {f : eC -> eC} (hf : ff f (eE)) : fj f:=by
 obtain⟨C,b⟩:=iJ.exists_bound_of_continuousOn hf;refine MemLp.of_bound ?_ C ?_
 · exact (hf.mono fY).aestronglyMeasurable f5
 · filter_upwards[gq f5] with x hx
   exact b x (fY hx)
private lemma az {f : eC -> eC} (hf : fj f) : fW f=ofLp (hf.toLp f) := lb hf
private lemma bF {f : eC -> eC} (hf : fj f) : (toLp (fW f):eC->eC) =ᵐ[e5] f:=by
 rw[az hf];exact hf.coeFn_toLp
private lemma bj : fW (fun _=>(0:eC))=0:=by
 have hf:MemLp (fun _:eC=>(0:eC)) 2 e5:=jj 0;rw[az hf];change hf.toLp _ = (0:Lp eC 2 e5);simp
private lemma bv {f g : eC -> eC} (hf : fj f) (hg : fj g) : fW (fun x=>f x+g x)=fW f+fW g:=by
 have b:fj (fun x=>f x+g x):=hf.add hg;rw[az b,az hf,az hg];change b.toLp _ = hf.toLp f+hg.toLp g
 exact MemLp.toLp_add hf hg
private lemma aM {f g : eC -> eC} (hf : fj f) (hg : fj g) : fW (fun x=>f x-g x)=fW f-fW g:=by
 have b:fj (fun x=>f x-g x):=hf.sub hg;rw[az b,az hf,az hg];change b.toLp _ = hf.toLp f-hg.toLp g
 exact MemLp.toLp_sub hf hg
private lemma ay (c : eC) {f : eC -> eC} (hf : fj f) : fW (fun x=>c*f x)=c•fW f:=by
 have b:fj (fun x=>c*f x):=hf.const_mul c;rw[az b,az hf];change b.toLp _ = c•hf.toLp f
 exact MemLp.toLp_const_smul c hf
private lemma aC {f g : eC -> eC} (e : EqOn f g (eF)) : fW f=fW g:=by
 have b:f =ᵐ[e5] g:=by filter_upwards[gq f5] with x hx using e hx
 by_cases hf:fj f
 · have hg:fj g:=hf.ae_eq b;rw[az hf,az hg];change hf.toLp f=hg.toLp g
   exact MemLp.toLp_congr hf hg b
 · have hg:¬fj g:=fun hg=>hf (hg.ae_eq b.symm)
   simp[toL2Unit,hf,hg]
private lemma aq {f g : eC -> eC} (hf : fj f) (hg : fj g) : eY (fW f) (fW g)=∫ x,f x*g x∂e5:=by
 rw[<-eu,L2.inner_def];refine gb ?_
 filter_upwards[bF hf,bF hg] with x hfx hgx
 simp[hfx,hgx,mul_comm]
private lemma cq (z : gf) {g : eC -> eC} (hg : fj g) : eY z (fW g)=∫ x,(toLp z:eC->eC) x*g x∂e5:=by
 rw[<-eu,L2.inner_def];refine gb ?_
 filter_upwards[bF hg] with x hgx
 simp[hgx,mul_comm]
private lemma aR {f : eC -> eC} (hf : fj f) : ‖fW f‖^2=∫ x,(f x)^2∂e5:=by
 rw[<-ju];rw[<-eY,aq hf hf];refine gb ?_
 filter_upwards with x using by ring
private lemma aA {f : eC -> eC} (hf : fj f) {C : eC} (n : 0 ≤ C) (o : ∀ x ∈ eF, |f x| ≤ C) :
 ‖fW f‖<=C:=by
 have e:‖fW f‖^2<=C^2:=by
  rw[aR hf];have b:fb (fun x=>(f x)^2) e5:=hf.integrable_sq
  calc ∫ x,(f x)^2∂e5
    _ <= ∫ _,C^2∂e5:=by
       refine j9 b (f7 _) ?_
       filter_upwards[gq f5] with x hx
       exact sq_le_sq.mpr (by simpa[abs_of_nonneg n] using o x hx)
    _ = C^2:=by simp
 exact lK e n
private noncomputable def bk (M : ℕ) (v : Fin M -> eC) (x : eC) : eC :=
 ∑ j:Fin M,fK (Ico ((j:eC)/M) (((j:ℕ)+1:eC)/M)) (fun _=>v j) x
private lemma d3 (M : ℕ) (v : Fin M -> eC) : fj (bk M v):=by
 unfold bk;refine memLp_finsetSum Finset.univ fun j _ => ?_
 exact (jj (v j)).indicator iS
private lemma a0 {f : eC -> eC} (hf : ff f (eE)) :
 Tendsto (fun M:ℕ=>fW (bk (M+1) (fun j=>f ((j:eC)/(M+1:ℕ))))) fi (fE (fW f)):=by
 rw[k2];intro U J;have K:UniformContinuousOn f (eE):=iJ.uniformContinuousOn_of_continuous hf
 rw[Metric.uniformContinuousOn_iff] at K;obtain⟨δ,Q,v⟩:=K (U/2) (i0 J);obtain⟨N,W⟩:=kl (1/δ)
 refine⟨N,fun M hM => ?_⟩
 rw[jg,<-aM (d3 _ _) (aa hf)];have b:(0:eC)<((M+1:ℕ):eC):=by positivity
 have T:(1:eC)/(M+1:ℕ)<δ:=by
  rw[div_lt_iff₀ b];have h1:1/δ<(M+1:ℕ):=by
   calc 1/δ<N:=W
     _<=M:=by exact_mod_cast hM
     _ < (M+1:ℕ):=by exact_mod_cast Nat.lt_succ_self M
  rwa[div_lt_iff₀ Q,iy] at h1
 refine gI (aA ((d3 _ _).sub (aa hf)) (by positivity) ?_) (j1 J)
 intro x O;let k:ℕ:=Nat.floor (x*(M+1:ℕ));have p:k<M+1:=by
  rw[ov (gk (g3 O.1) (g3 b))]
  calc x*(M+1:ℕ)<1*(M+1:ℕ):=nm O.2 b
    _ = (M+1:ℕ):=iH _
 let e:Fin (M+1):=⟨k,p⟩;have n:x∈Ico ((e:eC)/(M+1:ℕ)) (((e:ℕ)+1:eC)/(M+1:ℕ)):=by
  refine⟨?_,?_⟩
  · rw[div_le_iff₀ b];exact lR (gk (g3 O.1) (g3 b))
  · rw[lt_div_iff₀ b];exact j8 _
 have E:bk (M+1) (fun j=>f ((j:eC)/(M+1:ℕ))) x = f ((e:eC)/(M+1:ℕ)):=by
  unfold bk;rw[jR e]
  · exact iu n _
  · intro j _ R;refine ho (fun q=>R (Fin.ext ?_)) _
    have h1:(j:eC)<(e:ℕ)+1:=by have:=gI q.1 n.2;rwa[jq b] at this
    have h2:(e:eC)<(j:ℕ)+1:=by have:=gI n.1 q.2;rwa[jq b] at this
    have h1':(j:ℕ)<(e:ℕ)+1:=by exact_mod_cast h1
    have h2':(e:ℕ)<(j:ℕ)+1:=by exact_mod_cast h2
    omega
  · simp
 change |bk (M+1) (fun j=>f ((j:eC)/(M+1:ℕ))) x-f x|<=U/2;rw[E];have o:((e:eC)/(M+1:ℕ))∈eE :=
  ⟨by positivity,(jd b).mpr (by exact_mod_cast g3 p)⟩
 have w:dist ((e:eC)/(M+1:ℕ)) x<δ:=by
  rw[gJ,mU];have h1:=n.1;have h2:x<(e:eC)/(M+1:ℕ)+1/(M+1:ℕ):=by simpa[add_div] using n.2
  constructor<;>linarith
 exact le_of_lt (by simpa[Real.dist_eq] using v _ o x (fY O) w)
private instance instSeparableSpaceL2Unit : TopologicalSpace.SeparableSpace L2Unit:=by
 let e:(Σ n:ℕ,Fin n->ℚ)->eC->eC:=fun q x=>∑ i:Fin q.1,(q.2 i:eC)*x^(i:ℕ)
 refine⟨Set.range fun q=>fW (e q),Set.countable_range _,
  fun z=>Metric.mem_closure_iff.mpr fun o O => ?_⟩
 obtain⟨f,_,J,R⟩:=(Lp.memLp (toLp z)).exist_eLpNorm_sub_le
  (by norm_num:(2:ℝ≥0∞) ≠ ⊤) kb (by positivity:0<o/4)
 have v:=aa J.continuous.continuousOn;have Y:dist z (fW f)<o/3:=by
  rw[dist_comm,jg]; change ‖toLp (fW f)-toLp z‖<o/3;rw[az v,nX]
  refine (jt (b:=o/4) (by positivity) ?_).trans_lt (by linarith)
  have U:(↑(toLp (ofLp (v.toLp f))-toLp z):eC->eC) =ᵐ[e5] (f-(toLp z:eC->eC)) :=
   (nF _ _).trans (v.coeFn_toLp.sub (EventuallyEq.refl _ _))
  rw[oB U,oA]; exact R
 obtain⟨p,hp⟩:=exists_polynomial_near_of_continuousOn 0 1 f J.continuous.continuousOn
  (o/3) (by positivity)
 let N:=p.natDegree+1;have W:(0:eC)<N:=by positivity
 have w:∀i:Fin N,∃r:ℚ,|(r:eC)-p.coeff i| < o/(3*(N:eC)):=fun i=>by
  have hd:0<o/(6*(N:eC)):=by positivity
  have Z:o/(6*(N:eC))<o/(3*(N:eC)):=by
   rw[show (6:eC)*N=2*(3*N) by ring,div_mul_eq_div_div]
   exact div_lt_div_of_pos_right (j1 O) (by positivity)
  obtain⟨r,h1,h2⟩:=exists_rat_btwn (show p.coeff i-o/(6*(N:eC)) <
   p.coeff i+o/(6*(N:eC)) by linarith)
  exact⟨r,eT ⟨by linarith,by linarith⟩⟩
 choose r hr using w;let q:Σ n:ℕ,Fin n->ℚ:=⟨N,r⟩
 have E:=aa (show fk (e q) by dsimp only[e]; fun_prop).continuousOn
 refine⟨fW (e q),⟨q,rfl⟩,(dist_triangle z (fW f) _).trans_lt ?_⟩
 have X:dist (fW f) (fW (e q))<=2*o/3:=by
  rw[jg,<-aM v E];refine aA (v.sub E) (by positivity) fun x K => ?_
  have Q:|e q x-p.eval x|<=o/3:=by
   have T:e q x-p.eval x=∑ i:Fin N,((r i:eC)-p.coeff i)*x^(i:ℕ):=by
    dsimp only[e,q];rw[Polynomial.eval_eq_sum_range,<-Fin.sum_univ_eq_sum_range _ N, <-hT]
    exact ga rfl fun _ _=>(sub_mul _ _ _).symm
   rw[T];refine (iO _ _).trans ((gR (g:=fun _:Fin N=>o/(3*(N:eC))) fun i _ => ?_).trans_eq (by
     rw[jI,Finset.card_univ,Fintype.card_fin,km];field_simp[W.ne']))
   rw[gK,f6 (ok K.1.le _)];exact (f9 (go _) (pow_le_one₀ K.1.le K.2.le)).trans (hr i).le
  have h1:|f x-p.eval x|<=o/3:=by rw[nD]; exact (hp x (fY K)).le
  have h2:|p.eval x-e q x|<=o/3:=by rw[nD]; exact Q
  exact (show |f x-e q x|<=_ from by
   rw[show f x-e q x=(f x-p.eval x)+(p.eval x-e q x) by ring];exact (jQ _ _).trans (by linarith))
 linarith
private instance instSecondCountableTopologyL2Unit : SecondCountableTopology L2Unit :=
 UniformSpace.secondCountable_of_separable gf
private lemma a4 (M : ℕ) : fe (fun v:Fin M->eC=>fW (bk M v)):=by
 refine Continuous.measurable ?_
 have p:(fun v:Fin M->eC=>fW (bk M v)) = fun v=>∑ j:Fin M,v j•fW
   (fK (Ico ((j:eC)/M) (((j:ℕ)+1:eC)/M)) (fun _=>(1:eC))):=by
  ext1 v
  unfold bk;have b:∀s:Finset (Fin M), fW (fun x=>∑ j∈s,
    fK (Ico ((j:eC)/M) (((j:ℕ)+1:eC)/M)) (fun _=>v j) x) =
   ∑ j∈s,v j•fW (fK (Ico ((j:eC)/M) (((j:ℕ)+1:eC)/M)) (fun _=>(1:eC))):=by
   intro s;induction s using kw with
   | empty=>simpa using bj
   | @insert a s ha ih =>
    simp_rw[lE ha];have n:MemLp (fK (Ico ((a:eC)/M) (((a:ℕ)+1:eC)/M))
     (fun _=>v a)) 2 e5:=(jj _).indicator iS
    have e:MemLp (fun x=>∑ j∈s, fK (Ico ((j:eC)/M) (((j:ℕ)+1:eC)/M)) (fun _=>v j) x) 2 e5 :=
     memLp_finsetSum s fun j _=>(jj _).indicator iS
    rw[bv n e,ih];congr 1;have o:MemLp (fK (Ico ((a:eC)/M) (((a:ℕ)+1:eC)/M))
     (fun _=>(1:eC))) 2 e5:=(jj _).indicator iS
    rw[<-ay (v a) o];refine aC fun x _ => ?_
    by_cases hx:x∈Ico ((a:eC)/M) (((a:ℕ)+1:eC)/M)<;>simp[hx]
  exact b Finset.univ
 rw[p];exact kY Finset.univ fun j _=>(jY j).smul fN
private lemma ah {p : Type*} [MeasurableSpace p] {X : p -> eC -> eC} (n : ∀ b, ff (X b) (eE))
 (e : ∀ t ∈ eE, fe (fun b => X b t)) :
 fe (fun b=>fW (X b)):=by
 refine kW (f:=fun M b =>
  fW (bk (M+1) (fun j=>X b ((j:eC)/(M+1:ℕ))))) (fun M => ?_) ?_
 · refine (a4 (M+1)).comp (gT fun j => ?_)
   refine e _ ⟨by positivity,?_⟩
   have o:(0:eC)<((M+1:ℕ):eC):=by positivity
   exact (jd o).mpr (by exact_mod_cast g3 j.2)
 · rw[tendsto_pi_nhds];exact fun b=>a0 (n b)
private noncomputable def bt (u : eC) : eC := max 0 (1 - |2*u-1|)
private noncomputable def ar (n k : ℕ) (t : eC) : eC := ((2:eC)^n)⁻¹.sqrt*(2:eC)⁻¹*bt ((2:eC)^n*t-k)
private noncomputable def eB (n k : ℕ) (u : eC) : eC := ((2:eC)^n).sqrt *
  (fK (Ico ((k:eC)/(2:eC)^n) ((k+1/2:eC)/(2:eC)^n)) (fun _=>1) u -
   fK (Ico ((k+1/2:eC)/(2:eC)^n) ((k+1:eC)/(2:eC)^n)) (fun _=>1) u)
private lemma db (n k : ℕ) : fk (ar n k):=by
 unfold ar bt
 fun_prop
private lemma el (u : eC) : 0<=bt u:=gv _ _
private lemma en (u : eC) : bt u<=1:=by unfold bt;exact max_le zero_le_one (by linarith[go (2*u-1)])
private lemma bC {u : eC} (hu : u ≤ 0) : bt u=0:=by
 unfold bt;have:1<=|2*u-1|:=by rw[kC (by linarith)]; linarith
 exact jM (by linarith)
private lemma bU {u : eC} (hu : 1 ≤ u) : bt u=0:=by
 unfold bt;have:1<=|2*u-1|:=by rw[gF (by linarith)]; linarith
 exact jM (by linarith)
private lemma d4 (n k : ℕ) : ar n k 0=0:=by
 have b:(2:eC)^n*0-(k:eC)<=0:=by linarith[jl (α:=eC) k]
 rw[ar,bC b,jh]
private lemma d9 (n : ℕ) {k : ℕ} (e : k < 2 ^ n) : ar n k 1=0:=by
 have b:(k:eC)+1<=(2:eC)^n:=by exact_mod_cast h9 e
 simp[ar,bU (by linarith:(1:ℝ)<=(2:ℝ)^n-k)]
private lemma b1 (n k : ℕ) (t : eC) : 0<=ar n k t:=by
 unfold ar;exact gk (gk (eP _) (by norm_num)) (el _)
private lemma dT (n : ℕ) (t : eC) : ∑ k∈e8 (2^n),bt ((2:eC)^n*t-k)<=1:=by
 by_cases ht:0<=(2:eC)^n*t
 · let b:ℕ:=Nat.floor ((2:eC)^n*t);have e:∀k∈e8 (2^n),k≠b -> bt ((2:eC)^n*t-k)=0:=by
    intro k _ o;rcases ke o with hlt | hgt
    · have h1:(k:eC)+1<=(b:eC):=by exact_mod_cast h9 hlt
      have h2:(b:eC)<=(2:eC)^n*t:=lR ht;exact bU (by linarith)
    · have h1:(2:eC)^n*t<(b:eC)+1:=j8 _;have h2:(b:eC)+1<=(k:eC):=by exact_mod_cast h9 hgt
      exact bC (by linarith)
   by_cases hk₀:b∈e8 (2^n)
   · rw[jR b (fun k p o=>e k p o) (fun h=>absurd hk₀ h)];exact en _
   · rw[jT (fun k p=>e k p (fun q=>hk₀ (q ▸ p)))];exact zero_le_one
 · rw[jT]
   · exact zero_le_one
   · intro k _;exact bC (by linarith[jl (α:=eC) k])
private lemma c5 (n : ℕ) (t : eC) : ∑ k∈e8 (2^n),ar n k t<=((2:eC)^n)⁻¹.sqrt*(2:eC)⁻¹:=by
 unfold ar;rw[<-gN];exact f9 (by positivity) (dT n t)
private lemma dn (n : ℕ) {k : ℕ} (_hk : k < 2 ^ n) {t : eC} (_ht : t ∈ eE) :
 ∫ u in Ico (0:eC) t,eB n k u=ar n k t:=by
 have e:(0:eC)<(2:eC)^n:=by positivity
 let a:eC:=(k:eC)/(2:eC)^n;let m:eC:=((k:eC)+1/2)/(2:eC)^n;let b:eC:=((k:eC)+1)/(2:eC)^n
 have R:0<=a:=by positivity
 have J:a<m:=(jq e).mpr (by linarith);have E:m<b:=(jq e).mpr (by linarith)
 have inter_len:∀p q:eC,0<=p->p<=q -> ∫ u in Ico (0:eC) t,fK (Ico p q) (fun _=>(1:eC)) u =
   max 0 (min t q-p):=by
  intro p q hp Z;rw[iG iS,jx iS];have K:Ico p q∩Ico 0 t=Ico p (min q t):=by
   ext u;simp only[nj,mem_Ico,lt_min_iff];exact⟨fun⟨⟨h1,h2⟩,⟨_,h4⟩⟩=>⟨h1,h2,h4⟩,
    fun⟨h1,h2,h4⟩=>⟨⟨h1,h2⟩,⟨gO hp h1,h4⟩⟩⟩
  simp only[me,gC,jE,Measure.real,K,Real.volume_Ico, min_comm q t];by_cases h:p<=min t q
  · rw[iA (iw h),ix (iw h)]
  · rw[jM (by linarith),ENNReal.ofReal_eq_zero.mpr (by linarith),n2]
 unfold eB;rw[gh,j0 ((f7 _).indicator iS) ((f7 _).indicator iS),
  inter_len a m R (g3 J),inter_len m b (gO R (g3 J)) (g3 E)]
 unfold ar bt;have o:max 0 (min t m-a)-max 0 (min t b-m) =
  ((2:eC)^n)⁻¹*(2:eC)⁻¹*max 0 (1 - |2*((2:eC)^n*t-k)-1|):=by
  have w:t-a=((2:eC)^n)⁻¹*((2:eC)^n*t-k):=by simp only[a]; field_simp[gW e]
  have v:t-m=((2:eC)^n)⁻¹*((2:eC)^n*t-k-1/2):=by simp only[m]; field_simp[gW e]; ring
  have O:t-b=((2:eC)^n)⁻¹*((2:eC)^n*t-k-1):=by simp only[b]; field_simp[gW e]; ring
  have Q:m-a=((2:eC)^n)⁻¹*(1/2):=by simp only[a,m]; field_simp[gW e]; ring
  have X:b-m=((2:eC)^n)⁻¹*(1/2):=by simp only[b,m]; field_simp[gW e]; ring
  set u:eC:=(2:eC)^n*t-k;rcases ky t a with h1 | h1
  · have hu:u<=0:=by
     have:t-a<=0:=by linarith
     rw[w] at this;exact mW this (eQ e)
    rw[ij (gO h1 (g3 J)),ij (gO h1 (by linarith)), jM (by linarith),jM (by linarith),ko,
     kJ (by linarith),jM (by linarith),jh]
  · rcases ky t m with h2 | h2
    · have Y:0<=u:=by
       have:0<=t-a:=by linarith
       rw[w] at this;exact mX this (eQ e)
      have U:u<=1/2:=by
       have:t-m<=0:=by linarith
       rw[v] at this;linarith[mW this (eQ e)]
      rw[ij h2,ij (gO h2 (g3 E)), iA (by linarith),jM (by linarith),jr,w,
       kJ (by linarith),iA (by linarith)]
      ring
    · rcases ky t b with h3 | h3
      · have U:1/2<=u:=by
         have:0<=t-m:=by linarith
         rw[v] at this;linarith[mX this (eQ e)]
        have T:u<=1:=by
         have:t-b<=0:=by linarith
         rw[O] at this;linarith[mW this (eQ e)]
        rw[iR h2,ij h3,iA (by linarith), iA (by linarith),Q,v,f6 (by linarith), iA (by linarith)]
        ring
      · have T:1<=u:=by
         have:0<=t-b:=by linarith
         rw[O] at this;linarith[mX this (eQ e)]
        rw[iR (gO (g3 E) h3),iR h3, iA (by linarith),iA (by linarith),Q,X,ko,
         f6 (by linarith),jM (by linarith),jh]
 rw[o];simp only[<-ip];have N:((2:eC)^n).sqrt*((2:eC)^n)⁻¹=((2:eC)^n)⁻¹.sqrt:=by
  rw[nk];have W:0<((2:eC)^n).sqrt:=eS e;field_simp[gW W,gW e];exact hH (g3 e)
 rw[N]
private noncomputable def bg (n : ℕ) (s t : eC) : eC := (2:eC)^n*∑ k∈e8 (2^n),
  max 0 (min s (((k:eC)+1)/(2:eC)^n)-(k:eC)/(2:eC)^n) *
  max 0 (min t (((k:eC)+1)/(2:eC)^n)-(k:eC)/(2:eC)^n)
private lemma eg {s t : eC} (hs : s ∈ eE) (ht : t ∈ eE) : bg 0 s t=s*t:=by
 simp[bg,min_eq_left hs.2,min_eq_left ht.2,max_eq_right hs.1,max_eq_right ht.1]
private lemma eh (n : ℕ) {s t : eC} (hs : s ∈ eE) (ht : t ∈ eE) : bg (n+1) s t-bg n s t =
  ∑ k∈e8 (2^n),ar n k s*ar n k t:=by
 have e:(0:eC)<(2:eC)^n:=by positivity
 have O:∀m:ℕ,∑ j∈e8 (2*m), max 0 (min s (((j:eC)+1)/(2:eC)^(n+1))-(j:eC)/(2:eC)^(n+1)) *
  max 0 (min t (((j:eC)+1)/(2:eC)^(n+1))-(j:eC)/(2:eC)^(n+1)) =
  ∑ k∈e8 m, (max 0 (min s (((2*k:ℕ)+1:eC)/(2:eC)^(n+1)) - ((2*k:ℕ):eC)/(2:eC)^(n+1)) *
    max 0 (min t (((2*k:ℕ)+1:eC)/(2:eC)^(n+1)) - ((2*k:ℕ):eC)/(2:eC)^(n+1)) +
    max 0 (min s (((2*k+1:ℕ)+1:eC)/(2:eC)^(n+1)) - ((2*k+1:ℕ):eC)/(2:eC)^(n+1)) *
     max 0 (min t (((2*k+1:ℕ)+1:eC)/(2:eC)^(n+1)) - ((2*k+1:ℕ):eC)/(2:eC)^(n+1))):=by
  intro m;induction m with
  | zero=>simp
  | succ m ih =>
   rw[Nat.mul_succ,g6,g6,ih,g6];ring
 unfold bg;have R:2^(n+1)=2*2^n:=by ring
 rw[R,O (2^n),gN,gN,<-hT];refine ga rfl fun k hk => ?_
 have T:k<2^n:=eV hk;let a:eC:=(k:eC)/(2:eC)^n;let mid:eC:=((k:eC)+1/2)/(2:eC)^n
 let b:eC:=((k:eC)+1)/(2:eC)^n
 have Y:((2*k:ℕ):eC)/(2:eC)^(n+1)=a:=by push_cast; simp only[a,lp]; field_simp[gW e]
 have X:(((2*k:ℕ):eC)+1)/(2:eC)^(n+1)=mid:=by push_cast; simp only[mid,lp]; field_simp[gW e]
 have W:((2*k+1:ℕ):eC)/(2:eC)^(n+1)=mid:=by push_cast; simp only[mid,lp]; field_simp[gW e]
 have U:(((2*k+1:ℕ):eC)+1)/(2:eC)^(n+1)=b:=by push_cast; simp only[b,lp]; field_simp[gW e]; ring
 rw[Y,X,W,U];set sL:=max 0 (min s mid-a);set sR:=max 0 (min s b-mid);set tL:=max 0 (min t mid-a)
 set tR:=max 0 (min t b-mid);have o:∀x:eC,max 0 (min x b-a) =
  max 0 (min x mid-a)+max 0 (min x b-mid):=by
  intro x;have K:a<mid:=(jq e).mpr (by linarith);have J:mid<b:=(jq e).mpr (by linarith)
  have u2:a<b:=lq K J;rcases ky x a with h1 | h1
  · have E:min x b=x:=ij (gO h1 (g3 u2));have w:min x mid=x:=ij (gO h1 (g3 K))
    rw[E,w,jM (by linarith),jM (by linarith),lF]
  · rcases ky x mid with h2 | h2
    · have E:min x b=x:=ij (gO h2 (g3 J));have w:min x mid=x:=ij h2
      rw[E,w,iA (by linarith),jM (by linarith),lF]
    · rcases ky x b with h3 | h3
      · have E:min x b=x:=ij h3;have w:min x mid=mid:=iR h2
        rw[E,w,iA (by linarith),iA (by linarith), iA (by linarith)];ring
      · have E:min x b=b:=iR h3;have w:min x mid=mid:=iR (gO (g3 J) h3)
        rw[E,w,iA (by linarith),iA (by linarith), iA (by linarith)];ring
 have v:∀x∈eE, ar n k x=((2:eC)^n).sqrt*(max 0 (min x mid-a)-max 0 (min x b-mid)):=by
  intro x hx;rw[<-dn n T hx];unfold eB;rw[gh,j0 ((f7 _).indicator iS) ((f7 _).indicator iS)];congr 1
  have N:∀p q:eC,0<=p->p<=q -> ∫ u in Ico (0:eC) x,fK (Ico p q) (fun _=>(1:eC)) u =
    max 0 (min x q-p):=by
   intro p q hp u3;rw[iG iS,jx iS];have Q:Ico p q∩Ico 0 x=Ico p (min q x):=by
    ext u; simp only[nj,mem_Ico,lt_min_iff];exact⟨fun⟨⟨h1,h2⟩,⟨_,h4⟩⟩=>⟨h1,h2,h4⟩,
     fun⟨h1,h2,h4⟩=>⟨⟨h1,h2⟩,⟨gO hp h1,h4⟩⟩⟩
   simp only[me,gC,jE,Measure.real,Q,Real.volume_Ico, min_comm q x];by_cases h:p<=min x q
   · rw[iA (iw h),ix (iw h)]
   · rw[jM (by linarith),ENNReal.ofReal_eq_zero.mpr (by linarith), n2]
  have h0:0<=a:=by positivity
  have K:a<=mid:=(i7 e).mpr (by linarith);have J:mid<=b:=(i7 e).mpr (by linarith)
  rw[N a mid h0 K,N mid b (gO h0 K) J]
 rw[o s,o t,v s hs,v t ht];have u1:((2:eC)^n).sqrt*((2:eC)^n).sqrt=(2:eC)^n := kN (g3 e)
 have Z:(2:eC)^(n+1)=2*(2:eC)^n:=by ring
 rw[Z]
 calc 2*(2:eC)^n*(sL*tL+sR*tR)-(2:eC)^n*((sL+sR)*(tL+tR))
   _ = (2:eC)^n*((sL-sR)*(tL-tR)):=by ring
   _ = (((2:eC)^n).sqrt*((2:eC)^n).sqrt)*((sL-sR)*(tL-tR)):=by rw[u1]
   _ = (((2:eC)^n).sqrt*(sL-sR))*(((2:eC)^n).sqrt*(tL-tR)):=by ring
private lemma dU (N : ℕ) {s t : eC} (hs : s ∈ eE) (ht : t ∈ eE) :
 ∑ n∈e8 N,∑ k∈e8 (2^n),ar n k s*ar n k t = bg N s t-s*t:=by
 induction N with
 | zero=>simp[eg hs ht]
 | succ N ih =>
  rw[g6,ih,<-eh N hs ht];ring
private lemma dW {s t : eC} (hs : s ∈ eE) (ht : t ∈ eE) :
 Tendsto (fun N:ℕ=>bg N s t) fi (fE (min s t)):=by
 suffices hbound:∀N:ℕ,|bg N s t-min s t|<=((2:eC)⁻¹)^N by
  have Z:Tendsto (fun N:ℕ=>bg N s t-min s t) fi (fE 0) :=
   ol (fun N=>by simpa only[fZ] using hbound N)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  simpa only[sub_add_cancel,lU] using Z.add_const (min s t)
 intro N;rw[inv_pow]
 wlog hst:s<=t generalizing s t
 · have Q:bg N s t=bg N t s:=by
    unfold bg; congr 1; refine Finset.sum_congr rfl fun k _=>mul_comm _ _
   rw[Q,min_comm s t];exact this ht hs (mm hst)
 rw[ij hst];have e:(0:eC)<(2:eC)^N:=by positivity
 let b:ℕ:=Nat.floor ((2:eC)^N*s);have o:s=∑ k∈e8 (2^N),
  max 0 (min s (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N):=by
  have O:∀m:ℕ,∑ k∈e8 m, max 0 (min s (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N) =
   min s ((m:eC)/(2:eC)^N):=by
   intro m;induction m with
   | zero=>simp[min_eq_right hs.1]
   | succ m ih =>
    rw[g6,ih];have h6:(0:eC)<=(m:eC)/(2:eC)^N:=by positivity
    have R:(m:eC)/(2:eC)^N<=((m:eC)+1)/(2:eC)^N := (i7 e).mpr (by linarith);simp only[Nat.cast_succ]
    rcases ky s ((m:eC)/(2:eC)^N) with h1 | h1
    · rw[ij h1,ij (gO h1 R),jM (by linarith),lF]
    · rw[iR h1,iA (iw (le_min h1 R))];ring
  have v:((2^N:ℕ):eC)/(2:eC)^N=1:=by push_cast; exact n6 (gW e)
  rw[O (2^N),v,ij hs.2]
 have J:bg N s t-s=∑ k∈e8 (2^N), max 0 (min s (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N) *
  ((2:eC)^N*max 0 (min t (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N)-1):=by
  calc bg N s t-s
    _ = (∑ k∈e8 (2^N),(2:eC)^N *
       (max 0 (min s (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N) *
        max 0 (min t (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N))) -
       ∑ k∈e8 (2^N),
        max 0 (min s (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N):=by
       rw[bg,gN,<-o]
    _ = _:=by
       rw[<-hT]
       exact ga rfl fun k _=>by ring
 rw[J];have p:∀k∈e8 (2^N),k≠b -> max 0 (min s (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N) *
  ((2:eC)^N*max 0 (min t (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N)-1) = 0:=by
  intro k _ K;rcases ke K with hlt | hgt
  · have X:((k:eC)+1)/(2:eC)^N<=s:=by
     rw[div_le_iff₀ e];have h1:(k:eC)+1<=(b:eC):=by exact_mod_cast h9 hlt
     linarith[lR (gk (g3 e) hs.1)]
    have U:((k:eC)+1)/(2:eC)^N<=t:=gO X hst;have q:(0:eC)<=((k:eC)+1)/(2:eC)^N-(k:eC)/(2:eC)^N :=
     iw ((i7 e).mpr (by linarith))
    rw[iR U,iA q];have:(2:eC)^N*(((k:eC)+1)/(2:eC)^N-(k:eC)/(2:eC)^N)-1=0:=by field_simp[gW e]; ring
    rw[this,jh]
  · have W:s<=(k:eC)/(2:eC)^N:=by
     rw[le_div_iff₀ e];have h1:(b:eC)+1<=(k:eC):=by exact_mod_cast h9 hgt
     linarith[j8 ((2:eC)^N*s)]
    have Y:min s (((k:eC)+1)/(2:eC)^N)<=(k:eC)/(2:eC)^N := gO (iP _ _) W;rw[jM (by linarith),ka]
 by_cases hk₀:b∈e8 (2^N)
 · rw[jR b (fun k T K=>p k T K) (fun h=>absurd hk₀ h),gK];have n:∀x:eC,
    max 0 (min x (((b:eC)+1)/(2:eC)^N)-(b:eC)/(2:eC)^N) <= ((2:eC)^N)⁻¹:=by
    intro x;refine max_le (by positivity) ?_
    have:min x (((b:eC)+1)/(2:eC)^N)<=((b:eC)+1)/(2:eC)^N := ia _ _
    have h7:((b:eC)+1)/(2:eC)^N-(b:eC)/(2:eC)^N=((2:eC)^N)⁻¹:=by field_simp[gW e]; ring
    linarith
   have E:|max 0 (min s (((b:eC)+1)/(2:eC)^N)-(b:eC)/(2:eC)^N)| <= ((2:eC)^N)⁻¹:=by
    rw[f6 (gv _ _)]; exact n s
   have w:|(2:eC)^N * max 0 (min t (((b:eC)+1)/(2:eC)^N)-(b:eC)/(2:eC)^N)-1|<=1:=by
    rw[abs_le];have Z:0<=(2:eC)^N *
     max 0 (min t (((b:eC)+1)/(2:eC)^N)-(b:eC)/(2:eC)^N):=by positivity
    have h1:(2:eC)^N * max 0 (min t (((b:eC)+1)/(2:eC)^N)-(b:eC)/(2:eC)^N)<=1:=by
     calc (2:eC)^N*max 0 (min t (((b:eC)+1)/(2:eC)^N)-(b:eC)/(2:eC)^N)
       _ <= (2:eC)^N*((2:eC)^N)⁻¹ :=
          f2 (n t) (g3 e)
       _ = 1:=mul_inv_cancel₀ (gW e)
    constructor<;>linarith
   calc |max 0 (min s (((b:eC)+1)/(2:eC)^N)-(b:eC)/(2:eC)^N)| *
         |(2:eC)^N *
          max 0 (min t (((b:eC)+1)/(2:eC)^N)-(b:eC)/(2:eC)^N)-1|
     _ <= ((2:eC)^N)⁻¹*1 :=
        g8 E w (go _) (by positivity)
     _ = ((2:eC)^N)⁻¹:=jE _
 · rw[jT (fun k T=>p k T (fun he=>hk₀ (he ▸ T))),l8];positivity
private lemma cX {s t : eC} (hs : s ∈ eE) (ht : t ∈ eE) : Tendsto (fun N:ℕ =>
  ∑ n∈e8 N,∑ k∈e8 (2^n),ar n k s*ar n k t)
  fi (fE (gg s t)):=by
 simp_rw[dU _ hs ht,gg];exact (dW hs ht).sub_const (s*t)
private lemma br {m : ℕ} (c : Fin m -> eC) {t : Fin m -> eC} (ht : ∀ i, t i ∈ eE) :
 0<=∑ i,∑ j,c i*c j*gg (t i) (t j):=by
 have b:Tendsto (fun N:ℕ=>∑ i,∑ j,c i*c j * (∑ n∈e8 N,∑ k∈e8 (2^n),ar n k (t i)*ar n k (t j)))
  fi (fE (∑ i,∑ j,c i*c j*gg (t i) (t j))) :=
  kt _ fun i _=>kt _ fun j _ =>
   (cX (ht i) (ht j)).const_mul _
 refine ge_of_tendsto b (eM fun N => ?_)
 have e:∑ i,∑ j,c i*c j * (∑ n∈e8 N,∑ k∈e8 (2^n), ar n k (t i)*ar n k (t j)) =
  ∑ n∈e8 N,∑ k∈e8 (2^n), (∑ i,c i*ar n k (t i))^2:=by
  trans ∑ n∈e8 N,∑ i,∑ k∈e8 (2^n),∑ j, c i*c j*(ar n k (t i)*ar n k (t j))
  · have h1:∀i,∑ j,c i*c j * (∑ n∈e8 N,∑ k∈e8 (2^n), ar n k (t i)*ar n k (t j)) =
     ∑ n∈e8 N,∑ k∈e8 (2^n),∑ j, c i*c j*(ar n k (t i)*ar n k (t j)):=fun i=>by
     simp_rw[gN];rw[kg];exact ga rfl fun _ _=>kg
    simp_rw[h1];exact kg
  · refine ga rfl fun n _ => ?_
    rw[kg];refine ga rfl fun k _ => ?_
    simp_rw[sq,jp,gN];exact ga rfl fun i _=>ga rfl fun j _=>by ring
 rw[e];exact ku fun n _=>ku fun k _=>iQ _
private def al (n k : ℕ) : ℕ := 2^n-1+k
private lemma cN {n k N : ℕ} (b : n < N) (hk : k < 2 ^ n) : al n k<2^N-1:=by
 unfold al;have h1:2^(n+1)<=2^N:=k1 (by norm_num) (h9 b);have h2:1<=2^n:=od
 have h3:2^(n+1)=2*2^n:=by ring
 omega
private lemma c6 {n₁ k₁ n₂ k₂ : ℕ} (e : k₁ < 2 ^ n₁) (b : k₂ < 2 ^ n₂)
 (n : al n₁ k₁ = al n₂ k₂) : n₁=n₂/\k₁=k₂:=by
 unfold al at n;have o:n₁=n₂:=by
  by_contra hne
  rcases ke hne with hlt | hgt
  · have h1:2^(n₁+1)<=2^n₂:=k1 (by norm_num) hlt;have h2:1<=2^n₁:=od
    have h3:2^(n₁+1)=2*2^n₁:=by ring
    omega
  · have h1:2^(n₂+1)<=2^n₁:=k1 (by norm_num) hgt;have h2:1<=2^n₂:=od
    have h3:2^(n₂+1)=2*2^n₂:=by ring
    omega
 subst o;exact⟨rfl,by omega⟩
private abbrev af : Type:=ℕ->eC
private noncomputable def ad : fI af := Measure.infinitePi (fun _:ℕ=>fy 1)
private instance instIsProbGaussProd : IsProbabilityMeasure ad:=by unfold ad; infer_instance
private lemma ey (u : eC) (hu : 0 ≤ u) : (fy 1) {x:eC | u < |x|}<=ofReal (2*fQ (-(u^2/2))):=by
 have R:(1:ℝ≥0)≠0:=lr;have b:Integrable (fun x:eC=>fQ (u*x)*fJ 1 x) volume:=by
  have o:(fun x:eC=>fQ (u*x)*fJ 1 x) = fun x=>fQ (u^2/2)*gaussianPDFReal u 1 x:=by
   ext x;simp only[i6,NNReal.coe_one,jE,jr];rw[iy (rexp (u*x)),ip,<-ls, iy (rexp (u^2/2)),ip,<-ls]
   congr 2; ring
  rw[o];exact (kK u 1).const_mul _
 have E:∫ x:eC,fQ (u*x)∂fy 1=fQ (u^2/2):=by
  rw[iU R];have o:(fun x:eC=>fJ 1 x•fQ (u*x)) = fun x=>fQ (u^2/2)*gaussianPDFReal u 1 x:=by
   ext x;simp only[gC,i6,NNReal.coe_one,jE,jr];rw[ip,<-ls,iy (rexp (u^2/2)),ip,<-ls];congr 2; ring
  rw[o,gh,integral_gaussianPDFReal_eq_one u R,jE]
 have e:Integrable (fun x:eC=>fQ (u*x)) (fy 1):=by
  unfold fy;rw[jJ 0 R,integrable_withDensity_iff (nA 0 1) (eM fun _=>gaussianPDF_lt_top)]
  refine b.congr (eM fun x => ?_)
  dsimp only;rw[toReal_gaussianPDF x]
 have N:(fy 1) {x:eC | u<x}<=ofReal (fQ (-(u^2/2))):=by
  have p:ofReal (fQ (u^2))*(fy 1) {x:eC | u<x} <= ofReal (fQ (u^2/2)):=by
   rw[<-E,gY e (eM fun _=>g3 (i4 _))]
   calc ofReal (fQ (u^2))*(fy 1) {x:eC | u<x}
     _ = ∫⁻ _ in {x:eC | u<x},ofReal (fQ (u^2))∂fy 1:=by
        rw[lintegral_const,kA MeasurableSet.univ,univ_inter]
     _<=∫⁻ x in {x:eC | u<x},ofReal (fQ (u*x))∂fy 1:=by
        refine md (by fun_prop) fun x Q => ?_
        have O:u<x:=Q
        exact iz (kc
         (by rw[sq]; exact f2 (g3 O) hu))
     _<=∫⁻ x,ofReal (fQ (u*x))∂fy 1 :=
        lintegral_mono' lW kj
  have n:ofReal (fQ (u^2))≠0 := (jk (i4 _)).ne'
  have K:fQ (-(u^2/2))=fQ (u^2/2)/fQ (u^2):=by rw[<-Real.exp_sub]; congr 1; ring
  rw[K,ENNReal.ofReal_div_of_pos (i4 _)]
  exact (ENNReal.le_div_iff_mul_le (Or.inl n) (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa[iy])
 have q:{x:eC | u < |x|} ⊆ {x:eC | u<x} ∪ {x:eC | u < -x} :=
  fun x (Q:u < |x|)=>by rcases lt_abs.mp Q with h | h; exacts [Or.inl h,Or.inr h]
 have w:(fy 1) {x:eC | u < -x} = (fy 1) {x:eC | u<x}:=by
  have J:(fy 1).map (fun x:eC=>-x)=fy 1:=by
   simpa using (gaussianReal_map_neg (μ:=(0:eC)) (v:=(1:ℝ≥0)))
  conv_lhs=>rw[<-J]
  rw[jL measurable_neg (lN fM measurable_neg)];congr 1; ext x; change u < - -x<->u<x; rw[neg_neg]
 calc (fy 1) {x:eC | u < |x|}
   _ <= (fy 1) {x:eC | u<x} + (fy 1) {x:eC | u < -x} :=
      (j7 q).trans (oz _ _)
   _ = 2*(fy 1) {x:eC | u<x}:=by rw[w,two_mul]
   _<=2*ofReal (fQ (-(u^2/2))):=by gcongr
   _ = ofReal (2*fQ (-(u^2/2))):=by rw[m5 (by norm_num),ENNReal.ofReal_ofNat]
private noncomputable def aG (n : ℕ) (b : af) (t : eC) : eC := ∑ k∈e8 (2^n),b (al n k)*ar n k t
private def aE : Set af := {b:af | ∃N:ℕ,∀ n ≥  N,∀k<2^n,
  |b (al n k)|<=2*√(((n:eC)+1)*log 2)}
private lemma cW (n : ℕ) (b : af) (t : eC) {B : eC} (p : 0 ≤ B)
 (e : ∀ k < 2 ^ n, |b (al n k)| ≤ B) :
 |aG n b t|<=B*(((2:eC)^n)⁻¹.sqrt*(2:eC)⁻¹):=by
 unfold aG
 calc |∑ k∈e8 (2^n),b (al n k)*ar n k t|
   _ <= ∑ k∈e8 (2^n),|b (al n k)| * ar n k t:=by
      refine (iO _ _).trans (gR fun k _ => ?_)
      rw[gK,f6 (b1 n k t)]
   _<=∑ k∈e8 (2^n),B*ar n k t :=
      gR fun k o =>
       f4 (e k (eV o)) (b1 n k t)
   _ = B*∑ k∈e8 (2^n),ar n k t:=(gN _ _ _).symm
   _<=B*(((2:eC)^n)⁻¹.sqrt*(2:eC)⁻¹) :=
      f2 (c5 n t) p
private noncomputable def bc (n : ℕ) : eC := 2*√(((n:eC)+1)*log 2)*(((2:eC)^n)⁻¹.sqrt*(2:eC)⁻¹)
private lemma a5 : Summable bc:=by
 let r:eC:=(4/3:eC)*(2:eC)⁻¹.sqrt;have J:0<=r:=gk (by norm_num) (eP _);have E:r<1:=by
  have w:r^2<1:=by dsimp only[r];rw[la,hH (by norm_num:(0:eC)<=2⁻¹)];norm_num
  nlinarith
 have N:∀n:ℕ,(n:eC)+1<=3*(4/3:eC)^n:=fun n=>by
  induction n with
  | zero=>norm_num
  | succ m ih =>
   have h1:(1:eC)<=(4/3:eC)^m:=one_le_pow₀ (by norm_num);push_cast; rw[lp]; linarith
 have b:∀n:ℕ,((2:eC)^n)⁻¹.sqrt=((2:eC)⁻¹.sqrt)^n:=fun n=>by
  induction n with
  | zero=>simp
  | succ m ih =>
   rw[lp,nw,i3 (eR (ok (by norm_num) m)), ih,lp]
 have K:Summable (fun n:ℕ=>3*(log 2).sqrt*r^n) := (summable_geometric_of_lt_one J E).mul_left _
 refine Summable.of_nonneg_of_le (fun n=>by
  dsimp only[bc];exact gk (gk ks (eP _)) (gk (eP _) (by norm_num)))
  (fun n => ?_) K
 dsimp only[bc];have v:(0:eC)<=(n:eC)+1:=by positivity
 have e:((n:eC)+1).sqrt<=3*(4/3:eC)^n := (Real.sqrt_le_iff.mpr ⟨v,by nlinarith⟩).trans (N n)
 rw[i3 v,b n];have p:((n:eC)+1).sqrt*((log 2).sqrt*((2:eC)⁻¹.sqrt)^n) <=
  (3*(4/3:eC)^n)*((log 2).sqrt*((2:eC)⁻¹.sqrt)^n) :=
  f4 e (gk (eP _) (ok (eP _) n))
 have q:2*(((n:eC)+1).sqrt*(log 2).sqrt)*(((2:eC)⁻¹.sqrt)^n*2⁻¹) =
  ((n:eC)+1).sqrt*((log 2).sqrt*((2:eC)⁻¹.sqrt)^n):=by ring
 have o:(3*(4/3:eC)^n)*((log 2).sqrt*((2:eC)⁻¹.sqrt)^n) = 3*(log 2).sqrt*r^n:=by
  dsimp only[r]; rw[la]; ring
 rw[q,<-o];exact p
private lemma dp : fd aE:=by
 have b:aE = ⋃ N:ℕ,⋂ n:ℕ,⋂ (_:N<=n),⋂ k:ℕ,⋂ (_:k<2^n),
  {e:af | |e (al n k)|<=2*√(((n:eC)+1)*log 2)}:=by
  ext e; simp[aE]
 rw[b];refine MeasurableSet.iUnion fun N=>MeasurableSet.iInter fun n =>
  MeasurableSet.iInter fun _=>MeasurableSet.iInter fun k=>MeasurableSet.iInter fun _ => ?_
 exact iM (mAbs (g4 _)) fM
private lemma cY (n : ℕ) : ad (⋃ k∈e8 (2^n), {b:af | 2*√(((n:eC)+1)*log 2) <
   |b (al n k)|})<=((2:ENNReal)⁻¹)^n:=by
 let u:eC:=2*√(((n:eC)+1)*log 2)
 calc ad (⋃ k∈e8 (2^n),{b | u < |b (al n k)|})
   _ <= ∑ k∈e8 (2^n),ad {b | u < |b (al n k)|} :=
      measure_biUnion_finset_le _ _
   _<=∑ _k∈e8 (2^n),ofReal (2*((2:eC)⁻¹)^(2*n+2)) :=
      gR fun k _=>by
       rw[show ad {b:af | u < |b (al n k)|} =
        (fy 1) {x:eC | u < |x|} from
        (l6 (μ:=fun _:ℕ=>fy 1)
         (al n k)).measure_preimage (s:={x:eC | u < |x|})
         (lN fM (mAbs fP)).nullMeasurableSet]
       refine (ey u (by positivity)).trans (iz ?_)
       rw[show -(u^2/2) = -(((2*n+2:ℕ):eC)*log 2) by
        dsimp only[u]; rw[la,hH (by positivity)]; push_cast; ring,
        fQ,Real.exp_neg,Real.exp_nat_mul,Real.exp_log two_pos,<-inv_pow]
   _ = ofReal ((2:eC)^n*(2*((2:eC)⁻¹)^(2*n+2))):=by
      simp[ENNReal.ofReal_mul (by positivity:(0:ℝ)<=(2:ℝ)^n)]
   _<=((2:ENNReal)⁻¹)^n:=by
      rw[show (2:eC)^n*(2*((2:eC)⁻¹)^(2*n+2)) =
       (2:eC)⁻¹*((2:eC)⁻¹)^n by rw[show 2*n+2=n+n+2 by omega,pow_add,pow_add,inv_pow]; field_simp]
      exact (iz (gu (by positivity) (by norm_num))).trans
       (by rw[ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_inv_of_pos two_pos,
            ENNReal.ofReal_ofNat])
private lemma cr : ad aEᶜ = 0:=by
 let p:ℕ->Set af:=fun n =>
  ⋃ k∈e8 (2^n), {q:af | 2*√(((n:eC)+1)*log 2) < |q (al n k)|}
 have b:aEᶜ ⊆ limsup p fi:=by
  intro q e;have hω':∀N:ℕ,∃ n ≥  N,∃k<2^n, 2*√(((n:eC)+1)*log 2) < |q (al n k)|:=by
   simpa[aE] using e
  rw[limsup_eq_iInf_iSup_of_nat];refine mem_iInter.mpr fun N=>mh ?_
  obtain⟨n,v,k,w,o⟩:=hω' N;exact⟨n,mh ⟨v,mem_iUnion₂.mpr ⟨k,eW w,o⟩⟩⟩
 refine lC b (measure_limsup_atTop_eq_zero ?_)
 refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum cY)
 rw[ENNReal.tsum_geometric];norm_num
private noncomputable def ab (b : af) (t : eC) : eC :=
 @ite eC (b∈aE) (Classical.propDecidable _) (∑' n:ℕ,aG n b t) 0
private lemma bu {e : af} (b : e ∈ aE) (t : eC) : Summable (fun n:ℕ=>aG n e t):=by
 obtain⟨N,o⟩:=b;rw[<-summable_nat_add_iff N]
 refine Summable.of_norm_bounded (a5.comp_injective (l3 N)) fun m => ?_
 simpa[Real.norm_eq_abs,bc] using cW (m+N) e t (by positivity) (o (m+N) (nJ N m))
private lemma aj (b : af) : fk (ab b):=by
 by_cases o:b∈aE
 · have p:ab b=fun t=>∑' n:ℕ,aG n b t:=by
    ext t; simp[ab,o]
   rw[p];rcases o with ⟨N,q⟩
   have hω':b∈aE:=⟨N,q⟩;have e:(fun t=>∑' n:ℕ,aG n b t) =
    fun t=>(∑ n∈e8 N,aG n b t)+∑' m:ℕ,aG (m+N) b t:=by
    ext t;exact ((bu hω' t).sum_add_tsum_nat_add N).symm
   rw[e];refine Continuous.add ?_ ?_
   · refine kY _ fun n _=>kY _ fun k _ =>
      fN.mul (db n k)
   · refine continuous_tsum (fun m=>kY _ fun k _ =>
      fN.mul (db (m+N) k))
      (a5.comp_injective (l3 N)) fun m t => ?_
     simpa[Real.norm_eq_abs,bc] using cW (m+N) b t (by positivity) (q (m+N) (nJ N m))
 · have p:ab b=fun _=>0:=by ext t; simp[ab,o]
   rw[p]; exact fN
private lemma bS (b : af) : ab b 0=0:=by
 by_cases hω:b∈aE
 · simp[ab,hω,aG,d4]
 · simp[ab,hω]
private lemma b3 (b : af) : ab b 1=0:=by
 by_cases hω:b∈aE
 · have o:∀n:ℕ,aG n b 1=0:=fun n =>
    jT fun k e=>by simp[d9 n (Finset.mem_range.mp e)]
   simp[ab,hω,o]
 · simp[ab,hω]
private lemma ag (t : eC) : fe (fun b=>ab b t):=by
 have o:(fun b=>ab b t) = aE.indicator (fun b=>∑' n:ℕ,aG n b t):=by
  ext b; by_cases h:b∈aE<;>simp[ab,h]
 rw[o];refine kW (f:=fun N b=>aE.indicator (fun e=>∑ n∈e8 N,aG n e t) b)
  (fun N=>Measurable.indicator (hJ _ fun n _ =>
   hJ _ fun k _ =>
    (g4 _).mul fM) dp) ?_
 rw[tendsto_pi_nhds];intro b;by_cases hω:b∈aE
 · simpa[indicator_of_mem hω] using (bu hω t).hasSum.tendsto_sum_nat
 · simp only[ho hω];exact gA (x:=(0:eC))
private lemma dv (N : ℕ) (a : ℕ -> eC) : ad.map (fun b:af=>∑ idx∈e8 N,a idx*b idx) =
  fy (∑ idx∈e8 N,(a idx)^2).toNNReal:=by
 have o:iIndepFun (fun idx (b:af)=>b idx) ad:=by
  simpa[ad] using nQ (P:=fun _:ℕ=>fy 1) (X:=fun _ (x:eC)=>x) (fun _=>fP)
 have p:∀idx:ℕ,fe (fun b:af=>a idx*b idx) := fun idx=>fM.mul (g4 idx)
 have hindep':iIndepFun (fun idx (b:af)=>a idx*b idx) ad :=
  o.comp (fun idx x=>a idx*x) (fun _=>measurable_const_mul _)
 have v:∀idx:ℕ,ad.map (fun b:af=>a idx*b idx) = fy ((a idx)^2).toNNReal:=by
  intro idx;have K:=(l6 (μ:=fun _:ℕ=>fy 1) idx).map_eq;have q:ad.map (fun b:af=>a idx*b idx) =
   (fy 1).map (fun x:eC=>a idx*x):=by
   rw[<-K,jv (measurable_const_mul (a idx)) (g4 idx)];rfl
  rw[q,gaussianReal_map_const_mul];congr 1
  · ring
  · ext; simp[Real.coe_toNNReal _ (sq_nonneg _)]
 induction N with
 | zero=>simp[Measure.map_const]
 | succ m ih =>
  simp_rw[g6];have n:=hindep'.indepFun_finsetSum_of_notMem p (i:=m) Finset.notMem_range_self
  have e:(∑ idx∈e8 m,fun b:af=>a idx*b idx) = fun b:af=>∑ idx∈e8 m,a idx*b idx:=by
   ext b; simp[Finset.sum_apply]
  rw[e] at n;have w:IndepFun (fun b:af=>∑ idx∈e8 m,a idx*b idx) (fun b:af=>a m*b m) ad:=n
  have J:=gaussianReal_add_gaussianReal_of_indepFun w
   ⟨(Finset.measurable_sum _ fun i _=>p i).aemeasurable,ih⟩ ⟨(p m).aemeasurable,v m⟩
  have E:((fun b:af=>∑ idx∈e8 m,a idx*b idx) + (fun b:af=>a m*b m)) =
   fun b=>(∑ idx∈e8 m,a idx*b idx)+a m*b m:=rfl
  rw[<-E,J,lF];congr 1;rw[Real.toNNReal_add (ku fun _ _=>iQ _) (iQ _)]
private lemma dd {R : Type*} [AddCommMonoid R] (N : ℕ) (F : ℕ -> ℕ -> R) :
 ∑ n∈e8 N,∑ k∈e8 (2^n),F n k = ∑ v∈e8 (2^N-1), (@dite R (∃p:ℕ × ℕ,p.1<N/\p.2<2^p.1/\al p.1 p.2=v)
    (Classical.propDecidable _)
    (fun h=>F (Classical.choose h).1 (Classical.choose h).2) (fun _=>0)):=by
 classical
 rw[Finset.sum_sigma'];refine Finset.sum_bij_ne_zero (fun p _ _=>al p.1 p.2) ?_ ?_ ?_ ?_
 · intro p o _;simp only[oE,iv] at o;exact eW (cN o.1 o.2)
 · intro K e _ J b _ Q;simp only[oE,iv] at e b;obtain⟨T,U⟩:=c6 e.2 b.2 Q;cases K; cases J; simp_all
 · intro v _ w;by_cases h:∃p:ℕ × ℕ,p.1<N/\p.2<2^p.1/\al p.1 p.2=v
   · have E:=Classical.choose_spec h
     refine⟨⟨(Classical.choose h).1,(Classical.choose h).2⟩,?_,?_,E.2.2⟩
     · exact Finset.mem_sigma.mpr ⟨eW E.1,eW E.2.1⟩
     · rw[lb h] at w; exact w
   · exact absurd (dif_neg h) w
 · intro p o _;simp only[oE,iv] at o;have O:∃q:ℕ × ℕ,q.1<N/\q.2<2^q.1/\al q.1 q.2=al p.1 p.2 :=
    ⟨(p.1,p.2),o.1,o.2,rfl⟩
   rw[lb O];have E:=Classical.choose_spec O;obtain⟨T,U⟩:=c6 E.2.1 o.2 E.2.2;rw[T,U]
private lemma ak : gX ad ab:=by
 refine⟨inferInstance,fun b=>⟨(aj b).continuousOn, bS b,b3 b⟩,fun t _=>ag t,?_⟩
 intro m c t ht
 classical
 let X:af->eC:=fun b=>∑ i,c i*ab b (t i)
 let R:ℕ->af->eC:=fun N b =>
  ∑ n∈e8 N,∑ k∈e8 (2^n), (∑ i,c i*ar n k (t i))*b (al n k)
 let v:eC:=∑ i,∑ j,c i*c j*gg (t i) (t j);let vN:ℕ->eC:=fun N =>
  ∑ n∈e8 N,∑ k∈e8 (2^n),(∑ i,c i*ar n k (t i))^2
 have O:fe X := hJ _ fun i _=>fM.mul (ag (t i))
 have o:∀N,fe (R N):=fun N =>
  hJ _ fun n _=>hJ _ fun k _ =>
   fM.mul (g4 _)
 have K:∀N:ℕ,ad.map (R N)=fy (vN N).toNNReal:=by
  intro N;let a:ℕ->eC:=fun idx =>
   if h:∃p:ℕ × ℕ,p.1<N/\p.2<2^p.1/\al p.1 p.2=idx then
    ∑ i,c i*ar (Classical.choose h).1 (Classical.choose h).2 (t i)
   else 0
  have h6:R N=fun b=>∑ idx∈e8 (2^N-1),a idx*b idx:=by
   ext b;dsimp only[R];rw[dd N (fun n k =>
    (∑ i,c i*ar n k (t i))*b (al n k))]
   refine ga rfl fun idx _ => ?_
   by_cases h:∃p:ℕ × ℕ,p.1<N/\p.2<2^p.1/\al p.1 p.2=idx
   · have hs:=Classical.choose_spec h;simp only[a,lb h,hs.2.2]
   · simp only[a,dif_neg h,ka]
  have W:vN N=∑ idx∈e8 (2^N-1),(a idx)^2:=by
   dsimp only[vN];rw[dd N (fun n k=>(∑ i,c i*ar n k (t i))^2)];refine ga rfl fun idx _ => ?_
   by_cases h:∃p:ℕ × ℕ,p.1<N/\p.2<2^p.1/\al p.1 p.2=idx
   · simp only[a,lb h]
   · simp only[a,dif_neg h,n3 mJ]
  rw[h6,W];exact dv (2^N-1) a
 have q:Tendsto vN fi (fE v):=by
  have h7:Tendsto (fun N:ℕ=>∑ i,∑ j,c i*c j * (∑ n∈e8 N,∑ k∈e8 (2^n),
    ar n k (t i)*ar n k (t j))) fi (fE v) :=
   kt _ fun i _=>kt _ fun j _ =>
    (cX (ht i) (ht j)).const_mul _
  refine h7.congr fun N => ?_
  dsimp only[vN]
  trans ∑ n∈e8 N,∑ i,∑ k∈e8 (2^n),∑ j, c i*c j*(ar n k (t i)*ar n k (t j))
  · have h1:∀i,∑ j,c i*c j * (∑ n∈e8 N,∑ k∈e8 (2^n), ar n k (t i)*ar n k (t j)) =
     ∑ n∈e8 N,∑ k∈e8 (2^n),∑ j, c i*c j*(ar n k (t i)*ar n k (t j)):=fun i=>by
     simp_rw[gN];rw[kg];exact ga rfl fun _ _=>kg
    simp_rw[h1];exact kg
  · refine ga rfl fun n _ => ?_
    rw[kg];refine ga rfl fun k _ => ?_
    simp_rw[sq,jp,gN];exact ga rfl fun i _=>ga rfl fun j _=>by ring
 have Q:∀ᵐ b∂ad,Tendsto (fun N=>R N b) fi (fE (X b)):=by
  have Z:∀ᵐ b∂ad,b∈aE:=by rw[ae_iff]; exact cr
  filter_upwards[Z] with b hω
  have h7:Tendsto (fun N=>∑ i,c i*(∑ n∈e8 N,aG n b (t i))) fi (fE (X b)):=by
   refine kt _ fun i _ => ?_
   have hs:ab b (t i)=∑' n:ℕ,aG n b (t i):=jN hω;rw[hs]
   exact ((bu hω (t i)).hasSum.tendsto_sum_nat).const_mul (c i)
  refine h7.congr fun N => ?_
  dsimp only[R,aG];simp_rw[gN,jp];rw[kg];refine ga rfl fun n _ => ?_
  rw[kg];exact ga rfl fun k _=>ga rfl fun i _=>by ring
 refine ll (funext fun w => ?_)
 have J:Tendsto (fun N=>charFun (ad.map (R N)) w) fi (fE (charFun (ad.map X) w)):=by
  have e:∀(Y:af->eC),fe Y -> charFun (ad.map Y) w=∫ b,gE ((w*Y b:eC)*I)∂ad:=by
   intro Y hY;rw[j6,gz hY.aemeasurable (by fun_prop)];refine gb (eM fun b => ?_)
   push_cast; ring
  simp_rw[e _ (o _),e X O];refine gw (fun _=>(1:eC)) (fun N=>by have:=o N; fun_prop) (f7 1)
   (fun _=>eM fun _=>kP (hX _)) ?_
  filter_upwards[Q] with b hω
  have hc:Continuous (fun r:eC=>gE ((w*r:eC)*I)):=by fun_prop
  exact hc.continuousAt.tendsto.comp hω
 have E:Tendsto (fun N=>charFun (ad.map (R N)) w) fi (fE (charFun (fy v.toNNReal) w)):=by
  have u0:0<=v:=br c ht;have U:∀N,0<=vN N:=fun _ =>
   ku fun _ _=>ku fun _ _=>iQ _
  have u1:∀N,charFun (ad.map (R N)) w = gE (-((vN N:ℂ)*(w:ℂ)^2/2)):=fun N=>by
   rw[K N,jy,g9 _ (U N)];simp
  have T:charFun (fy v.toNNReal) w = gE (-((v:ℂ)*(w:ℂ)^2/2)):=by rw[jy,g9 _ u0];simp
  simp_rw[u1,T];have h0:fk (fun r:eC=>gE (-((r:ℂ)*(w:ℂ)^2/2))):=by fun_prop
  exact h0.continuousAt.tendsto.comp q
 exact ie J E
private abbrev cd (d : ℕ) : Type:=Fin d->af
private noncomputable def ba (d : ℕ) : fI (cd d) := Measure.pi (fun _:Fin d=>ad)
private instance instIsProbTupleProd (d : ℕ) : IsProbabilityMeasure (ba d):=by
 unfold ba; infer_instance
private noncomputable def aS (d : ℕ) (r : Fin d) (b : cd d) (t : eC) : eC := ab (b r) t
private lemma aK (d : ℕ) : il d (ba d) (aS d):=by
 refine⟨inferInstance, fun r ω=>⟨(aj _).continuousOn,bS _,b3 _⟩, fun r t _=>(ag t).comp (g4 r),?_⟩
 intro m c t ht;let f:Fin d->af->eC:=fun r g=>∑ i,c r i*ab g (t i)
 have b:∀r,fe (f r):=fun r =>
  hJ _ fun i _=>fM.mul (ag (t i))
 let Y:Fin d->cd d->eC:=fun r ω=>f r (ω r)
 have p:∀r,fe (Y r):=fun r=>(b r).comp (g4 r)
 have e:iIndepFun Y (ba d):=by
  simpa[Y,ba] using iIndepFun_pi (μ:=fun _:Fin d=>ad) (X:=f) (fun r=>(b r).aemeasurable)
 have q:∀r,(ba d).map (Y r) = fy (∑ i,∑ j,c r i*c r j*gg (t i) (t j)).toNNReal:=by
  intro r;have K:=(measurePreserving_eval (fun _:Fin d=>ad) r).map_eq
  have N:(ba d).map (Y r)=ad.map (f r):=by rw[<-K,jv (b r) (g4 r)];rfl
  rw[N];exact ak.2.2.2 m (c r) t ht
 have J:∀r,0<=∑ i,∑ j,c r i*c r j*gg (t i) (t j) := fun r=>br (c r) ht
 have w:∀s:Finset (Fin d), (ba d).map (fun ω=>∑ r∈s,Y r ω) = fy
    (∑ r∈s,∑ i,∑ j,c r i*c r j*gg (t i) (t j)).toNNReal:=by
  intro s;induction s using kw with
  | empty=>simp[Measure.map_const]
  | @insert r₀ s hr₀ ih =>
   simp_rw[lE hr₀];have o:=e.indepFun_finsetSum_of_notMem p hr₀
   have n:(∑ r∈s,Y r)=fun ω=>∑ r∈s,Y r ω:=by ext ω; simp[Finset.sum_apply]
   rw[n] at o;have E:=gaussianReal_add_gaussianReal_of_indepFun o.symm
    ⟨(p r₀).aemeasurable,q r₀⟩ ⟨(Finset.measurable_sum _ fun r _=>p r).aemeasurable,ih⟩
   have v:(Y r₀+fun ω=>∑ r∈s,Y r ω) = fun ω=>Y r₀ ω+∑ r∈s,Y r ω:=rfl
   rw[<-v,E,lF];congr 1;rw[<-Real.toNNReal_add (J r₀) (ku fun r _=>J r)]
 exact w Finset.univ
private lemma cf {d M : ℕ} {w : Type*} [MeasurableSpace w] {P : fI w} {B : Fin d -> w -> eC -> eC}
 (n : il d P B) {t : Fin M -> eC} (ht : ∀ j, t j ∈ eE)
 (L : fS (Fin d × Fin M -> eC)) :
 charFunDual (P.map (fun e (p:Fin d × Fin M)=>B p.1 e (t p.2))) L = charFun (fy (∑ r,∑ i,∑ j,
   L (Pi.single (r,i) 1)*L (Pi.single (r,j) 1)*gg (t i) (t j)).toNNReal) 1:=by
 have:fF P:=n.1;let c:Fin d->Fin M->eC:=fun r j=>L (Pi.single (r,j) 1)
 have E:∀v:Fin d × Fin M->eC,L v=∑ r,∑ j,c r j*v (r,j):=fun v=>by
  conv_lhs=>rw[show v=∑ p:Fin d × Fin M,v p•Pi.single p (1:eC) from by
   ext q; simp[Finset.sum_apply,Pi.single_apply]]
  rw[map_sum,Fintype.sum_prod_type];exact ga rfl fun r _=>ga rfl fun j _=>by simp[c,mul_comm]
 have o:fe (fun e (p:Fin d × Fin M)=>B p.1 e (t p.2)) := gT fun p=>n.2.2.1 p.1 (t p.2) (ht p.2)
 have b:fe (fun e=>∑ r,∑ j,c r j*B r e (t j)) := hJ _ fun r _=>hJ _ fun j _ =>
   fM.mul (n.2.2.1 r (t j) (ht j))
 rw[jK,gz o.aemeasurable (by fun_prop), fy,gg,<-n.2.2.2 M c t ht,j6,gz b.aemeasurable (by fun_prop)]
 exact gb (eM fun e=>by simp[E])
private lemma cH {d M : ℕ} {e : Type*} [MeasurableSpace e] {P₁ : fI e} {o : Fin d -> e -> eC -> eC}
 {b : Type*} [MeasurableSpace b] {P₂ : fI b} {n : Fin d -> b -> eC -> eC}
 (h₁ : il d P₁ o) (h₂ : il d P₂ n)
 {t : Fin M -> eC} (ht : ∀ j, t j ∈ eE) :
 P₁.map (fun ω (p:Fin d × Fin M)=>o p.1 ω (t p.2)) =
  P₂.map (fun ω (p:Fin d × Fin M)=>n p.1 ω (t p.2)):=by
 have:fF P₁:=h₁.1;have:fF P₂:=h₂.1;have v:fe (fun ω (p:Fin d × Fin M)=>o p.1 ω (t p.2)) :=
  gT fun p=>h₁.2.2.1 p.1 (t p.2) (ht p.2)
 have q:fe (fun ω (p:Fin d × Fin M)=>n p.1 ω (t p.2)) := gT fun p=>h₂.2.2.1 p.1 (t p.2) (ht p.2)
 have:fF (P₁.map (fun ω (p:Fin d × Fin M)=>o p.1 ω (t p.2))) := gx v.aemeasurable
 have:fF (P₂.map (fun ω (p:Fin d × Fin M)=>n p.1 ω (t p.2))) := gx q.aemeasurable
 refine lG (funext fun L => ?_)
 rw[cf h₁ ht L,cf h₂ ht L]
private lemma b6 {o : Type*} [MeasurableSpace o]
 {P : fI o} [IsProbabilityMeasure P] {Z : o -> gf} {ZM : ℕ -> o -> gf}
 (q : fe Z) (e : ∀ M, fe (ZM M))
 (ht : ∀ n, Tendsto (fun M => ZM M n) fi (fE (Z n))) (p : gf) :
 Tendsto (fun M=>∫ z,gE ((eY z p:eC)*I)∂(P.map (ZM M))) fi
  (fE (∫ z,gE ((eY z p:eC)*I)∂(P.map Z))):=by
 let φ:gf->ℂ:=fun z=>gE ((eY z p:eC)*I)
 have b:fk φ := kB.comp ((kU.comp (fO.inner fN)).mul fN)
 rw[gz q.aemeasurable b.aestronglyMeasurable];refine (gw (fun _=>(1:eC))
  (fun M=>(b.measurable.comp (e M)).aestronglyMeasurable) (f7 1)
  (fun _=>eM fun _=>kP (hX _))
  (eM fun n=>(b.tendsto (Z n)).comp (ht n))).congr fun M =>
  (gz (e M).aemeasurable b.aestronglyMeasurable).symm
private lemma ea {d : ℕ} {e : Type*} [MeasurableSpace e] {q : fI e} {E : Fin d -> e -> eC -> eC}
 {b : Type*} [MeasurableSpace b] {o : fI b} {w : Fin d -> b -> eC -> eC}
 (h₁ : il d q E) (h₂ : il d o w)
 (J : (Fin d -> eC) -> eC) (K : fk J) (M : ℕ) :
 q.map (fun N=>fW (bk (M+1) (fun j=>J (fun r=>E r N ((j:eC)/(M+1:ℕ)))))) =
 o.map (fun N=>fW (bk (M+1) (fun j=>J (fun r=>w r N ((j:eC)/(M+1:ℕ)))))):=by
 let t:Fin (M+1)->eC:=fun j=>(j:eC)/(M+1:ℕ)
 have ht:∀j,t j∈eE:=fun j =>
  ⟨by positivity,(jd (by positivity:(0:eC)<((M+1:ℕ):eC))).mpr
       (by exact_mod_cast g3 j.2)⟩
 let Φ:(Fin d × Fin (M+1)->eC)->L2Unit := fun v=>fW (bk (M+1) (fun j=>J (fun r=>v (r,j))))
 have n:fe Φ := (a4 (M+1)).comp (gT fun j =>
   K.measurable.comp (gT fun r=>g4 (r,j)))
 have h1:=kF (Measure.map Φ) (cH h₁ h₂ ht);rwa[jv n (gT fun p=>h₁.2.2.1 p.1 _ (ht p.2)),
  jv n (gT fun p=>h₂.2.2.1 p.1 _ (ht p.2))] at h1
private lemma cQ {d : ℕ} {e : Type*} [MeasurableSpace e] {P : fI e}
 {B : Fin d -> e -> eC -> eC} (p : il d P B)
 (n : (Fin d -> eC) -> eC) (b : fk n) (M : ℕ) :
 fe (fun o=>fW (bk (M+1) (fun j=>n (fun r=>B r o ((j:eC)/(M+1:ℕ)))))):=by
 have ht:∀j:Fin (M+1),((j:eC)/(M+1:ℕ))∈eE:=fun j =>
  ⟨by positivity,(jd (by positivity:(0:eC)<((M+1:ℕ):eC))).mpr
       (by exact_mod_cast g3 j.2)⟩
 exact (a4 (M+1)).comp (gT fun j =>
  b.measurable.comp (gT fun r=>p.2.2.1 r _ (ht j)))
private lemma cR {d : ℕ} {n : Type*} [MeasurableSpace n] {P : fI n}
 {B : Fin d -> n -> eC -> eC} (p : il d P B)
 (o : (Fin d -> eC) -> eC) (b : fk o) :
 fe (fun e=>fW (fun x=>o (fun r=>B r e x))) :=
 ah (fun e=>b.comp_continuousOn (nZ fun r=>(p.2.1 r e).1))
  fun t ht=>b.measurable.comp (gT fun r=>p.2.2.1 r t ht)
private noncomputable def cI {d : ℕ} {b : Type*} (B : Fin d -> b -> eC -> eC)
 (n : (Fin d -> eC) -> eC) (M : ℕ) (e : b) : L2Unit :=
 fW (bk (M+1) (fun j=>n (fun r=>B r e ((j:eC)/(M+1:ℕ)))))
private noncomputable def b8 {d : ℕ} {b : Type*} (B : Fin d -> b -> eC -> eC)
 (n : (Fin d -> eC) -> eC) (e : b) : L2Unit :=
 fW (fun x=>n (fun r=>B r e x))
private lemma b7 {d : ℕ} {p : Type*} [MeasurableSpace p] {P₁ : fI p} {e : Fin d -> p -> eC -> eC}
 {o : Type*} [MeasurableSpace o] {P₂ : fI o} {b : Fin d -> o -> eC -> eC}
 (h₁ : il d P₁ e) (h₂ : il d P₂ b)
 (n : (Fin d -> eC) -> eC) (q : fk n) :
 P₁.map (fun v=>fW (fun x=>n (fun r=>e r v x))) = P₂.map (fun v=>fW (fun x=>n (fun r=>b r v x))):=by
 change P₁.map (b8 e n)=P₂.map (b8 b n);have:fF P₁:=h₁.1;have:fF P₂:=h₂.1
 have E:fe (b8 e n):=cR h₁ n q;have w:fe (b8 b n):=cR h₂ n q;have K:∀M,fe (cI e n M):=cQ h₁ n q
 have J:∀M,fe (cI b n M):=cQ h₂ n q;have O:∀v,Tendsto (fun M=>cI e n M v) fi (fE (b8 e n v)) :=
  fun v=>a0 (f:=fun x=>n (fun r=>e r v x)) (q.comp_continuousOn (nZ fun r=>(h₁.2.1 r v).1))
 have N:∀v,Tendsto (fun M=>cI b n M v) fi (fE (b8 b n v)) :=
  fun v=>a0 (f:=fun x=>n (fun r=>b r v x)) (q.comp_continuousOn (nZ fun r=>(h₂.2.1 r v).1))
 have Q:∀M,P₁.map (cI e n M)=P₂.map (cI b n M) := ea h₁ h₂ n q;have:fF (P₁.map (b8 e n)) :=
  gx E.aemeasurable
 have:fF (P₂.map (b8 b n)) := gx w.aemeasurable;refine ll (funext fun R => ?_)
 rw[kI,kI];exact ie ((b6 E K O R).congr fun M=>kF (fun T=>∫ z,gE ((eY z R:eC)*I)∂T)
   (Q M)) (b6 w J N R)
private lemma aZ {e : Type*} [MeasurableSpace e] {P : fI e} {n : e -> eC -> eC} (b : gX P n) :
 il 1 P (fun _=>n):=by
 refine⟨b.1,fun _=>b.2.1,fun _=>b.2.2.1,fun m c t ht => ?_⟩
 simpa using b.2.2.2 m (c 0) t ht
private lemma dw {e : Type*} [MeasurableSpace e]
 {P : fI e} {B : Fin 1 -> e -> eC -> eC} (b : il 1 P B) :
 gX P (B 0):=by
 refine⟨b.1,b.2.1 0,b.2.2.1 0,fun m c t ht => ?_⟩
 simpa using b.2.2.2 m (fun _=>c) t ht

/-- Unconditional existence and uniqueness of the standard Brownian bridge law `μ^β` on
`(L^2(0, 1), B(L^2(0, 1)))`, constructed via the Levy-Ciesielski Schauder expansion. -/
theorem brownianBridgeLaw_exists_unique :
    ∃! μ : Measure L2Unit, IsBrownianBridgeLaw μ := by
 refine⟨ad.map (fun b=>fW (ab b)), ⟨af,inferInstance,ad,ab,ak,rfl⟩,?_⟩
 rintro μ ⟨Ω,mΩ,P,β,hβ,rfl⟩;let _:MeasurableSpace Ω:=mΩ;simpa using b7 (aZ hβ) (aZ ak) (fun v=>v 0)
  (jY 0)

/-- Unconditional existence and uniqueness of the reflected Brownian bridge law `μ^{|β|}` on
`(L^2(0, 1), B(L^2(0, 1)))`. -/
theorem reflectedBrownianBridgeLaw_exists_unique :
    ∃! μ : Measure L2Unit, IsReflectedBrownianBridgeLaw μ := by
 refine⟨ad.map (fun b=>fW (fun x=>|ab b x|)), ⟨af,inferInstance,ad,ab,ak,rfl⟩,?_⟩
 rintro μ ⟨Ω,mΩ,P,β,hβ,rfl⟩;let _:MeasurableSpace Ω:=mΩ;simpa using b7 (aZ hβ)
  (aZ ak) (fun v=>|v 0|)
  ((jY 0).abs)

/-- Unconditional existence and uniqueness of the `d`-dimensional Bessel bridge law `μ^{(d)}` on
`(L^2(0, 1), B(L^2(0, 1)))` for every dimension `d : ℕ`, together with exact identification
`IsBesselBridgeLaw 1 μ ↔ IsReflectedBrownianBridgeLaw μ`. -/
theorem besselBridgeLaw_exists_unique (d : ℕ) :
    (∃! μ : Measure L2Unit, IsBesselBridgeLaw d μ) ∧
      ∀ ν : Measure L2Unit, IsBesselBridgeLaw 1 ν ↔ IsReflectedBrownianBridgeLaw ν := by
 refine⟨⟨(ba d).map (fun b=>fW (radialPath (aS d) b)), ⟨cd d,inferInstance,ba d,aS d,
   aK d,rfl⟩,?_⟩,fun ν => ?_⟩
 · rintro μ ⟨Ω,mΩ,P,B,hB,rfl⟩;let _:MeasurableSpace Ω:=mΩ;exact b7 hB (aK d)
    (fun v=>√(∑ r:Fin d,(v r)^2)) (by fun_prop)
 · constructor
   · rintro⟨Ω,mΩ,P,B,hB,rfl⟩;let _:MeasurableSpace Ω:=mΩ;refine⟨Ω,mΩ,P,B 0,dw hB,?_⟩
     congr 1; ext b; congr 1; ext x;simp[radialPath,Real.sqrt_sq_eq_abs]
   · rintro⟨Ω,mΩ,P,β,hβ,rfl⟩;let _:MeasurableSpace Ω:=mΩ;refine⟨Ω,mΩ,P,fun _=>β,aZ hβ,?_⟩
     congr 1; ext b; congr 1; ext x;simp[radialPath,Real.sqrt_sq_eq_abs]
/-! ## Section 3: Exact Multipoint Boundary Limit and Vector-fI Refutation -/
private lemma aH {m : ℕ} (hm : 1 ≤ m) {x : eC} (e : x < 0 ∨ 1 < x) : iteratedDeriv m e4 x=0:=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:m≠0);rcases e with hlt | hgt
 · have b:e4 =ᶠ[fE x] (fun _:eC=>(0:eC)):=by
    filter_upwards[k9 hlt] with y hy
    exact iB (g3 hy)
   rw[b.iteratedDeriv_eq,nY];simp
 · have b:e4 =ᶠ[fE x] (fun _:eC=>(1:eC)):=by
    filter_upwards[nh hgt] with y hy
    exact hQ (g3 hy)
   rw[b.iteratedDeriv_eq,nY];simp
private lemma av (x : eC) : 0<=eX x := Real.smoothTransition.monotone.deriv_nonneg
private lemma bN {x : eC} (q : x ≤ 0) : eX x=0:=by
 have b:fk (eX) := (gl (n:=2)).continuous_deriv (by norm_num);rcases lt_or_eq_of_le q with hlt | rfl
 · simpa[iteratedDeriv_one] using aH kj (Or.inl hlt)
 · have o:Tendsto (fun n:ℕ=>eX (-(((n:eC)+1)⁻¹))) fi (fE (eX 0)):=by
    refine (b.continuousAt.tendsto).comp ?_
    have h1:Tendsto (fun n:ℕ=>((n:eC)+1)⁻¹) fi (fE 0) :=
     nx.comp (tendsto_natCast_atTop_atTop.atTop_add gA)
    simpa using h1.neg
   have p:∀n:ℕ,eX (-(((n:eC)+1)⁻¹))=0:=fun n=>by
    have e:-(((n:eC)+1)⁻¹)<0:=neg_neg_of_pos (by positivity);simpa[iteratedDeriv_one] using
     aH kj (Or.inl e)
   simp_rw[p] at o;exact ie o gA
private lemma bl {x : eC} (q : 1 ≤ x) : eX x=0:=by
 have b:fk (eX) := (gl (n:=2)).continuous_deriv (by norm_num);rcases lt_or_eq_of_le q with e | rfl
 · simpa[iteratedDeriv_one] using aH kj (Or.inr e)
 · have o:Tendsto (fun n:ℕ=>eX (1+((n:eC)+1)⁻¹)) fi (fE (eX 1)):=by
    refine (b.continuousAt.tendsto).comp ?_
    have h1:Tendsto (fun n:ℕ=>((n:eC)+1)⁻¹) fi (fE 0) :=
     nx.comp (tendsto_natCast_atTop_atTop.atTop_add gA)
    simpa using h1.const_add (1:eC)
   have p:∀n:ℕ,eX (1+((n:eC)+1)⁻¹)=0:=fun n=>by
    have e:(1:eC)<1+((n:eC)+1)⁻¹:=lt_add_of_pos_right 1 (by positivity)
    simpa[iteratedDeriv_one] using aH kj (Or.inr e)
   simp_rw[p] at o;exact ie o gA
private lemma bD (m : ℕ) : ∃C:eC,0<=C/\∀x:eC,|iteratedDeriv m e4 x|<=C:=by
 rcases oe m with rfl | hm
 · refine⟨1,zero_le_one,fun x => ?_⟩
   rw[iteratedDeriv_zero,f6 (f1 x)];exact gi x
 · have b:fk (iteratedDeriv m e4) := (gl (n:=(m:ℕ∞))).continuous_iteratedDeriv m kj
   obtain⟨C,o⟩:=iJ.exists_bound_of_continuousOn (s:=Icc (-1:eC) 2) b.continuousOn
   refine⟨max C 0,gB _ _,fun x => ?_⟩
   by_cases hx:x∈Icc (-1:eC) 2
   · exact le_trans (by simpa[Real.norm_eq_abs] using o x hx) (gv _ _)
   · have e:x<0\/1<x:=by
      rw[nP,nL,nU,nU] at hx;rcases hx with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
     rw[aH hm e,l8];exact gB _ _
private lemma ax : ∃C:eC,0<=C/\∀x:eC,|eX x|<=C:=by
 obtain⟨C,b,e⟩:=bD 1;exact⟨C,b,fun x=>by simpa[iteratedDeriv_one] using e x⟩
private lemma bI : ∫ u in (0:eC)..1,eX u=1:=by
 have b:fk (eX) := (gl (n:=2)).continuous_deriv (by norm_num)
 rw[intervalIntegral.integral_deriv_eq_sub (fun x _=>((gl (n:=1)).differentiable
   lr).differentiableAt)
  (b.intervalIntegrable 0 1)]
 simp[Real.smoothTransition.one_of_one_le le_rfl,Real.smoothTransition.zero_of_nonpos le_rfl]
private lemma bm : fl (⊤:ℕ∞) stdBump:=by
 unfold stdBump;exact ((gl.comp (iX.add mK)).mul (gl.comp (iX.sub mK)))
private lemma de (u : eC) : 0<=j2 u := gk (f1 _) (f1 _)
private lemma dN (u : eC) : j2 u<=1 := mul_le_one₀ (gi _) (f1 _) (gi _)
private lemma eb : j2 0=1:=by simp[stdBump]
private lemma aT {u : eC} (hu : 1 ≤ |u|) : j2 u=0:=by
 unfold j2 stdBump;rcases le_abs.mp hu with h1 | h2
 · rw[iB (by linarith:1-u<=0),jh]
 · rw[iB (by linarith:1+u<=0),ka]
private lemma dq : fs stdBump:=by
 refine HasCompactSupport.of_support_subset_isCompact (iJ (a:=(-1:eC)) (b:=1)) ?_
 intro u hu;rw[Function.mem_support] at hu;by_contra hnot
 apply hu
 refine aT ?_
 rw[nP,nL,nU,nU] at hnot;rcases hnot with h1 | h2
 · rw[kC (by linarith)]; linarith
 · rw[gF (by linarith)]; linarith
private lemma cF : fb j2 volume := bm.continuous.integrable_of_hasCompactSupport dq
private lemma bG : 0<stdBumpMass:=by
 unfold stdBumpMass;exact (integral_pos_iff_support_of_nonneg de cF).mpr<|by
  have b:fk stdBump:=bm.continuous;have e:(0:eC)∈Function.support stdBump:=by simp[eb]
  exact (b.isOpen_support).measure_pos volume ⟨0,e⟩
private lemma d5 : g0<=2:=by
 unfold g0 stdBumpMass
 calc ∫ u:eC,j2 u
   _ <= ∫ u:eC,(Icc (-1:eC) 1).indicator (fun _=>(1:eC)) u:=by
      refine ly cF
       ((ln (hs:=l1.ne)).integrable_indicator
       ja) fun u => ?_
      by_cases hu:u∈Icc (-1:eC) 1
      · simp[hu,dN u]
      · have b:1<=|u|:=by
         rw[nP,nL,nU,nU] at hu
         rcases hu with h1 | h2
         · rw[kC (by linarith)]; linarith
         · rw[gF (by linarith)]; linarith
        simp[hu,aT b]
   _ = 2:=by
      rw[k7 _ ja,gC,jE,
       Measure.real,nH]
      norm_num
private lemma a6 (a δ x : eC) : 0<=f8 a δ x:=by
 unfold f8 mollifier;split_ifs with hδ
 · exact gk (eR (gk (g3 hδ) (g3 bG))) (de _)
 · exact kj
private lemma aV {a δ x : eC} (b : 0 < δ) (e : δ ≤ |x - a|) : f8 a δ x=0:=by
 simp only[mollifier,jN b];have h1:1<=|(x-a)/δ|:=by rw[abs_div,gF b,lf b]; exact e
 rw[<-j2,aT h1,jh]
private lemma aD (a δ : eC) : fj (f8 a δ):=by
 by_cases hδ:0<δ
 · have b:fk (f8 a δ):=by
    have e:f8 a δ=fun x=>(δ*g0)⁻¹*j2 ((x-a)/δ):=by ext x; simp[mollifier,hδ]
    rw[e];exact fN.mul (bm.continuous.comp (by fun_prop))
   exact aa b.continuousOn
 · have e:f8 a δ=fun _=>0:=by ext x; simp[mollifier,hδ]
   rw[e]; exact jj 0
private lemma aW {a δ : eC} (b : 0 < δ) (w : 0 < a - δ) (v : a + δ < 1) : ∫ x,f8 a δ x∂e5=1:=by
 have e:g0≠0:=gW bG;have o:∫ x,f8 a δ x∂e5=∫ x:eC,f8 a δ x:=by
  unfold e5 unitMeasure;refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x p => ?_
  refine aV b ?_
  rw[mem_Ioo,nL,not_lt,not_lt] at p;by_contra hlt
  rw[nU,mU] at hlt;exact (show x∈eF from ⟨by linarith,by linarith⟩)|>fun q =>
   by rcases p with h1 | h2<;>linarith[q.1,q.2]
 rw[o];have n:(fun x:eC=>f8 a δ x) = fun x=>(δ*g0)⁻¹*j2 (δ⁻¹*x+(-a*δ⁻¹)):=by
  ext x; simp only[mollifier,jN b]; congr 2; ring
 rw[n,gh, mv (fun u=>j2 (u + -a*δ⁻¹)) (a:=δ⁻¹), integral_add_right_eq_self j2 (-a*δ⁻¹)]
 simp only[inv_inv,gF b,gC];exact inv_mul_cancel₀ (mul_ne_zero (gW b) e)
private lemma df {a δ : eC} (n : 0 < δ) : ‖fW (f8 a δ)‖<=√2/(g0*√δ):=by
 have p:0<stdBumpMass:=bG;have E:‖fW (f8 a δ)‖^2<=(√2/(g0*√δ))^2:=by
  rw[aR (aD a δ)];have v:∀x:eC,(f8 a δ x)^2<=(δ*g0)⁻¹*f8 a δ x:=by
   intro x;simp only[mollifier,jN n];have N:j2 ((x-a)/δ)<=1:=dN _;have O:0<=j2 ((x-a)/δ):=de _
   have K:0<=(δ*g0)⁻¹:=by positivity
   calc ((δ*g0)⁻¹*j2 ((x-a)/δ))^2
     _ = ((δ*g0)⁻¹)^2*(j2 ((x-a)/δ)*j2 ((x-a)/δ)):=by ring
     _<=((δ*g0)⁻¹)^2*(1*j2 ((x-a)/δ)):=by gcongr
     _ = (δ*g0)⁻¹*((δ*g0)⁻¹*j2 ((x-a)/δ)):=by ring
  have e:fb (f8 a δ) volume:=by
   have q:f8 a δ=fun x=>(δ*g0)⁻¹*j2 ((x-a)/δ):=by ext x; simp[mollifier,n]
   rw[q];have w:(fun x:eC=>j2 ((x-a)/δ)) = fun x=>j2 (δ⁻¹*x+(-a*δ⁻¹)):=by ext x; congr 1; ring
   exact ((cF.comp_add_right (-a*δ⁻¹)).comp_mul_left' (inv_ne_zero (gW n)) |>.congr (eM fun x =>
     (congr_fun w x).symm)).const_mul _
  have b:∫ x:eC,f8 a δ x=1:=by
   have q:(fun x:eC=>f8 a δ x) = fun x=>(δ*g0)⁻¹*j2 (δ⁻¹*x+(-a*δ⁻¹)):=by
    ext x; simp only[mollifier,jN n]; congr 2; ring
   rw[q,gh, mv (fun u=>j2 (u + -a*δ⁻¹)) (a:=δ⁻¹), integral_add_right_eq_self j2 (-a*δ⁻¹)]
   simp only[inv_inv,gF n,gC];exact inv_mul_cancel₀ (mul_ne_zero (gW n) (gW p))
  have o:fb (f8 a δ) e5:=e.restrict
  calc ∫ x,(f8 a δ x)^2∂e5
    _ <= ∫ x,(δ*g0)⁻¹*f8 a δ x∂e5 :=
       ly (aD a δ).integrable_sq (o.const_mul _) v
    _ = (δ*g0)⁻¹*∫ x,f8 a δ x∂e5:=gh _ _
    _<=(δ*g0)⁻¹*∫ x:eC,f8 a δ x:=by
       refine f2 ?_ (by positivity)
       exact nl e (eM (a6 a δ))
    _ = 1/(δ*g0):=by rw[b,jE,mT]
    _<=2/(g0^2*δ):=by
       rw[div_le_div_iff₀ (by positivity) (by positivity)]
       have J:=d5
       have:g0^2*δ<=2*(δ*g0):=by
        calc g0^2*δ=g0*(δ*g0):=by ring
          _<=2*(δ*g0):=f4 J (by positivity)
       linarith
    _ = (√2/(g0*√δ))^2:=by rw[nd,la,hH (by norm_num),hH (g3 n)]
 exact lK E (by positivity)
private lemma bV {a δ : eC} (p : 0 < δ)
 (v : 0 < a - δ) (q : a + δ < 1) {f : eC -> eC} (hf : ff f (eE)) :
 |eY (fW (f8 a δ)) (fW f)-f a| <= ∫ x,f8 a δ x * |f x-f a|∂e5:=by
 have o:fj f:=aa hf;have b:fj (f8 a δ):=aD a δ;rw[aq b o];have n:=aW p v q
 have e:(∫ x,f8 a δ x*f x∂e5)-f a = ∫ x,f8 a δ x*(f x-f a)∂e5:=by
  have h1:fb (fun x=>f8 a δ x*f x) e5:=b.integrable_mul o;have h2:fb (fun x=>f8 a δ x*f a) e5 :=
   (b.integrable kb).mul_const (f a)
  calc (∫ x,f8 a δ x*f x∂e5)-f a
    _ = (∫ x,f8 a δ x*f x∂e5) -
       (∫ x,f8 a δ x∂e5)*f a:=by rw[n,iH]
    _ = (∫ x,f8 a δ x*f x∂e5) -
       ∫ x,f8 a δ x*f a∂e5:=by rw[iF]
    _ = ∫ x,f8 a δ x*(f x-f a)∂e5:=by
       rw[<-j0 h1 h2]
       exact gb (eM fun x=>by ring)
 rw[e];refine (fZ _ ▸ ms _).trans (kP (gb ?_))
 filter_upwards with x
 rw[fZ,gK,f6 (a6 a δ x)]
private lemma aN {a : eC} (K : a ∈ eF) {f : eC -> eC} (hf : ff f (eE)) :
 Tendsto (fun δ:eC=>eY (fW (f8 a δ)) (fW f)) (eO) (fE (f a)):=by
 rw[Metric.tendsto_nhdsWithin_nhds];intro ε v;have U:=ma (hf a (fY K)) (ε/2) (i0 v);obtain⟨r,X,O⟩:=U
 let δ₀:eC:=min r (min (a/2) ((1-a)/2));have e:0<δ₀:=lu X (lu (by linarith[K.1]) (by linarith[K.2]))
 refine⟨δ₀,e,fun δ n b => ?_⟩
 have N:0<δ:=n;rw[gJ,jr,gF N] at b;have q:δ<r:=gj b (iP _ _);have J:0<a-δ:=by
  have:δ<a/2:=gj b (gO (ia _ _) (iP _ _));linarith[K.1]
 have E:a+δ<1:=by have:δ<(1-a)/2:=gj b (gO (ia _ _) (ia _ _));linarith[K.2]
 rw[gJ];have T:=bV N J E hf;have Q:∀x∈eF,f8 a δ x * |f x-f a|<=f8 a δ x*(ε/2):=by
  intro x W;by_cases hxa:|x-a| < δ
  · refine f2 (g3 ?_) (a6 a δ x)
    simpa[Real.dist_eq] using O (fY W) (lq hxa q)
  · rw[aV N (kD hxa),ka,ka]
 have w:=aD a δ;have R:fj (fun x=>|f x-f a|) := aa (hf.sub gd).abs
 have p:fb (fun x=>f8 a δ x * |f x-f a|) e5 := w.integrable_mul R
 have o:fb (fun x=>f8 a δ x*(ε/2)) e5 := (w.integrable kb).mul_const _
 calc |eY (fW (f8 a δ)) (fW f)-f a|
   _ <= ∫ x,f8 a δ x * |f x-f a|∂e5:=T
   _<=∫ x,f8 a δ x*(ε/2)∂e5:=by
      refine j9 p o ?_
      filter_upwards[gq f5] with x W using Q x W
   _ = ε/2:=by rw[iF,aW N J E,iH]
   _ < ε:=j1 v
private lemma dI (k : ℕ) (c : eC) : kx k (fun _:Fin k->eC=>c):=by
 refine⟨iX,fun m => ?_⟩
 rcases m with _ | m
 · exact⟨|c|,fun _=>by simp[Real.norm_eq_abs]⟩
 · exact⟨0,fun x=>by simp[iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]⟩
private lemma dX {k : ℕ} {g₁ g₂ : (Fin k -> eC) -> eC} (h₁ : kx k g₁) (h₂ : kx k g₂) :
 kx k (fun v=>g₁ v*g₂ v):=by
 refine⟨h₁.1.mul h₂.1,fun m => ?_⟩
 have e:∀ i ≤ m,∃C:eC,0<=C/\∀x,‖iteratedFDeriv ℝ i g₁ x‖<=C:=fun i _=>by
  obtain⟨C,q⟩:=h₁.2 i;exact⟨max C 0,gB _ _,fun x=>gO (q x) (gv _ _)⟩
 have b:∀ i ≤ m,∃C:eC,0<=C/\∀x,‖iteratedFDeriv ℝ i g₂ x‖<=C:=fun i _=>by
  obtain⟨C,q⟩:=h₂.2 i;exact⟨max C 0,gB _ _,fun x=>gO (q x) (gv _ _)⟩
 choose C₁ hC₁ using fun i:Fin (m+1)=>e i (Nat.lt_succ_iff.mp i.2)
 choose C₂ hC₂ using fun i:Fin (m+1)=>b i (Nat.lt_succ_iff.mp i.2)
 refine⟨∑ i:Fin (m+1),(m.choose i:eC)*C₁ i*C₂ ⟨m-i,by omega⟩,fun x => ?_⟩
 have o:=norm_iteratedFDeriv_mul_le (𝕜:=eC) (N:=(m:ℕ∞)) (h₁.1.of_le (jA oj))
  (h₂.1.of_le (jA oj)) x (n:=m) kj
 rw[Finset.sum_range] at o;refine o.trans (gR fun i _ => ?_)
 have h1:=(hC₁ i).2 x;have h2:=(hC₂ ⟨m-i,by omega⟩).2 x;have p:=(hC₁ i).1
 calc (m.choose i:eC)*‖iteratedFDeriv ℝ (i:ℕ) g₁ x‖*‖iteratedFDeriv ℝ (m-i) g₂ x‖
   _ <= (m.choose i:eC)*C₁ i*C₂ ⟨m-i,by omega⟩:=by
      refine g8 (f2 h1 (jl _)) h2
       (gG _) (gk (jl _) p)
private lemma cs {k : ℕ} (i : Fin k) (c : eC) : kx k (fun v:Fin k->eC=>e4 (c*v i)):=by
 let L:(Fin k->eC) →L[ℝ] eC:=c•proj i;have b:(fun v:Fin k->eC=>e4 (c*v i)) = e4 ∘ L:=rfl;rw[b]
 refine⟨gl.comp L.contDiff,fun m => ?_⟩
 obtain⟨C,e,o⟩:=bD m;refine⟨C*‖L‖^m,fun x => ?_⟩
 rw[L.iteratedFDeriv_comp_right (gl (n:=(m:ℕ∞))) (x:=x) (i:=m) kj]
 refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
 simp only[Finset.prod_const,Finset.card_univ,Fintype.card_fin];refine f4 ?_ (ok (gG L) m)
 rw[norm_iteratedFDeriv_eq_norm_iteratedDeriv,fZ];exact o (L x)
private lemma cU {k : ℕ} {g : (Fin k -> eC) -> eC} (hg : kx k g) : IsC1Bounded k g:=by
 refine⟨hg.1.of_le (jA oj),?_,?_⟩
 · obtain⟨C,b⟩:=hg.2 0;exact⟨C,fun x=>by simpa[Real.norm_eq_abs] using b x⟩
 · obtain⟨C,b⟩:=hg.2 1;exact⟨C,fun x=>by simpa[norm_iteratedFDeriv_one] using b x⟩
private lemma zZ {F : gf -> eC} (hF : iK F) : kr F:=by obtain⟨k,g,e,hg,b⟩:=hF;exact⟨k,g,e,cU hg,b⟩
private lemma ao {F : gf -> eC} (hF : kr F) : jH F:=by
 obtain⟨k,g,w,⟨p,⟨o,n⟩,⟨C₁,hC₁⟩⟩,hFeq⟩:=hF
 let proj:gf →L[ℝ] (Fin k->eC):=ContinuousLinearMap.pi fun i=>innerSL eC (w i)
 have b:F=g ∘ proj:=funext hFeq;have q:fl 1 F:=by rw[b]; exact p.comp proj.contDiff
 have e:fu g:=p.differentiable lr;refine⟨q.differentiable lr,q.continuous_fderiv lr,
  ⟨o,fun z=>by rw[hFeq z]; exact n _⟩,
  ⟨max C₁ 0*‖proj‖,fun z => ?_⟩⟩
 have v:eZ F z=(eZ g (proj z)).comp proj:=by
  rw[b];exact (e.differentiableAt.hasFDerivAt.comp z proj.hasFDerivAt).fderiv
 dsimp only[eZ] at v;rw[v];exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (f4 (gO (hC₁ _) (gv
  _ _)) (gG proj))
private lemma aF (S : Finset eC) (η δ : eC) : iK (gD S η δ):=by
 classical
 let k:ℕ:=S.card;let e:Fin k ≃ ↥S:=(Fintype.equivFinOfCardEq (oD S)).symm
 let g:(Fin k->eC)->eC:=fun v=>∏ i:Fin k,e4 (η⁻¹*v i)
 have hg:kx k g:=by
  have b:∀s:Finset (Fin k), kx k (fun v:Fin k->eC=>∏ i∈s,e4 (η⁻¹*v i)):=by
   intro s;induction s using kw with
   | empty=>simpa using dI k 1
   | @insert i s hi ih =>
    simp_rw[Finset.prod_insert hi];exact dX (cs i η⁻¹) ih
  exact b Finset.univ
 refine⟨k,g,fun i=>fW (f8 (e i).1 δ),hg,fun z => ?_⟩
 dsimp only[gD,multipointProbe,g];rw[<-Finset.prod_coe_sort S]
 refine (Equiv.prod_comp e (fun a:↥S =>
  e4 (eY (fW (f8 a.1 δ)) z/η))).symm.trans ?_
 exact oq rfl fun i _=>by rw[kf,iy]
private lemma aY (S : Finset eC) (η δ : eC) (z : gf) : 0<=gD S η δ z/\gD S η δ z<=1:=by
 unfold gD multipointProbe;exact⟨g7 fun _ _=>f1 _, ii (fun _ _=>f1 _) (fun _ _=>gi _)⟩
private lemma bQ (S : Finset eC) (η δ : eC) (z : gf) : fC (gD S η δ) (∑ a∈S,
   (η⁻¹*eX (eY (fW (f8 a δ)) z/η) * ∏ b∈S.erase a, e4 (eY (fW (f8 b δ)) z/η)) •
   innerSL eC (fW (f8 a δ))) z:=by
 classical
 have e:∀a:eC, fC (fun w:gf =>
   e4 (eY (fW (f8 a δ)) w/η))
   ((η⁻¹*eX (eY (fW (f8 a δ)) z/η)) • innerSL eC (fW (f8 a δ))) z:=by
  intro a;have h1:fB e4 (eX (eY (fW (f8 a δ)) z/η)) (eY (fW (f8 a δ)) z/η) :=
   ((gl (n:=1)).differentiable lr).differentiableAt.hasDerivAt
  have h2:fC (fun w:gf=>eY (fW (f8 a δ)) w/η) (η⁻¹•innerSL eC (fW (f8 a δ))) z:=by
   simpa[div_eq_inv_mul] using ((innerSL eC (fW (f8 a δ))).hasFDerivAt (x:=z)).const_mul η⁻¹
  have p:=h1.comp_hasFDerivAt z h2;refine p.congr_fderiv ?_
  ext w;simp[smul_eq_mul];ring
 have o:=HasFDerivAt.finsetProd (u:=S) (g:=fun a (w:gf)=>e4 (eY (fW (f8 a δ)) w/η))
  (x:=z) (fun a _=>e a)
 refine o.congr_fderiv ?_
 ext w;simp only[sum_apply,ld,gC, mP];exact ga rfl fun a _=>by ring
private lemma cg (S : Finset eC) (η δ : eC) (z w : gf) : eZ (gD S η δ) z w = ∑ a∈S,
   η⁻¹*eX (eY (fW (f8 a δ)) z/η) *
   eY (fW (f8 a δ)) w *
   ∏ b∈S.erase a, e4 (eY (fW (f8 b δ)) z/η):=by
 classical
 unfold eZ; rw[(bQ S η δ z).fderiv];simp only[sum_apply,ld,gC, mP];exact ga rfl fun a _=>by ring
private lemma cz (v : eC) (hv : 0 ≤ v) : ∫ y:eC,|y|∂fy v.toNNReal=√(2*v/π):=by
 rcases jG hv with rfl | hvpos
 · simp
 · have E:v.toNNReal≠0:=(js hvpos).ne';have K:(v.toNNReal:eC)=v:=g9 v hv;rw[iU E];simp only[gC]
   have q:∫ y:eC,fJ v.toNNReal y * |y| = 2*∫ y in Ioi (0:eC),fJ v.toNNReal y*y:=by
    have O:Integrable (fun y:eC=>fJ v.toNNReal y * |y|) volume:=by
     have Q:∀y:eC,|y|<=1+y^2:=fun y=>by nlinarith[sq_abs y,go y]
     have h1:Integrable (fun y:eC =>
      fJ v.toNNReal y*(1+y^2)) volume:=by
      have Y:(fun y:eC=>fJ v.toNNReal y*(1+y^2)) = fun y=>fJ v.toNNReal y +
        fJ v.toNNReal y*(y-0)^2:=by ext y; ring
      rw[Y];refine (kK 0 v.toNNReal).add ?_
      have hm:MemLp (fun y:eC=>y) 2 (fy v.toNNReal) :=
       memLp_id_gaussianReal' (μ:=(0:eC)) (v:=v.toNNReal) 2 (by norm_num)
      have X:MemLp (fun y:eC=>y-0) 2 (fy v.toNNReal):=by simpa only[jr] using hm
      have hi:=X.integrable_sq;unfold fy at hi;rw[jJ 0 E, integrable_withDensity_iff (nA 0
       v.toNNReal)
        (eM fun _=>gaussianPDF_lt_top)] at hi
      exact hi.congr (eM fun y=>by dsimp only; rw[toReal_gaussianPDF y,iy])
     refine h1.mono' (by fun_prop) (eM fun y => ?_)
     rw[fZ,gK,f6 (gL 0 v.toNNReal y), abs_abs];exact f2 (Q y) (gL 0 v.toNNReal y)
    have R:=(integral_add_compl (s:=Ioi (0:eC)) k5 O).symm;rw[R,compl_Ioi]
    have n:∫ y in Ioi (0:eC),fJ v.toNNReal y * |y| = ∫ y in Ioi (0:eC),fJ v.toNNReal y*y :=
     mn k5 fun y N=>by rw[gF N]
    have o:∫ y in Iic (0:eC),fJ v.toNNReal y * |y| = ∫ y in Ioi (0:eC),fJ v.toNNReal y*y:=by
     have b:=integral_comp_neg_Ioi (c:=(0:eC)) (fun y:eC=>fJ v.toNNReal y * |y|);simp only[oy] at b
     rw[<-b];refine mn k5 fun y (N:0<y) => ?_
     rw[lw,gF N]; simp[gaussianPDFReal_def]
    rw[n,o,two_mul]
   rw[q];let c:eC:=(√(2*π*v))⁻¹;have p:∀y∈Ici (0:eC), fB (fun t:eC=>-c*v*fQ (-(t^2/(2*v))))
     (fJ v.toNNReal y*y) y:=by
    intro y _;have h0:fB (fun t:eC=>-(t^2/(2*v))) (-(y/v)) y :=
     (((hasDerivAt_pow 2 y).div_const (2*v)).neg).congr_deriv (by push_cast; field_simp[gW hvpos])
    have Z:=(Real.hasDerivAt_exp _).comp y h0 |>.const_mul (-c*v);refine Z.congr_deriv ?_
    simp only[i6,K,jr,c];field_simp[gW hvpos]
   have J:Tendsto (fun t:eC=>-c*v*fQ (-(t^2/(2*v)))) fi (fE 0):=by
    have h1:Tendsto (fun t:eC=>t^2/(2*v)) fi fi :=
     Tendsto.atTop_div_const (by positivity) (tendsto_pow_atTop (by norm_num:2≠0))
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (-c*v)
   have w:ContinuousAt (fun t:eC=>-c*v*fQ (-(t^2/(2*v)))) 0:=by fun_prop
   have e:IntegrableOn (fun y:eC=>fJ v.toNNReal y*y) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg w.continuousWithinAt (fun y N=>p y (mem_Ici.mpr (g3 N)))
     (fun y N=>gk (gL _ _ _) (g3 N)) J
   rw[integral_Ioi_of_hasDerivAt_of_tendsto' p e J];simp only[n3 mJ,zero_div,oy,Real.exp_zero,jE,mx,
    nv,neg_neg,c]
   have W:0<π:=io;rw[lz (by positivity),i3 (by norm_num:(0:eC)<=2),
    i3 (by positivity:(0:eC)<=2*π),
    i3 (by norm_num:(0:eC)<=2)]
   have T:0<√v:=eS hvpos;have h6:0<√2:=eS (by norm_num);have U:0<√π:=eS W
   field_simp[gW T,gW h6,gW U];rw[hH (by norm_num:(0:eC)<=2),hH hv]
private lemma dy (v : eC) (e : 0 ≤ v) : ∫ y:eC,y^2∂fy v.toNNReal=v:=by
 have b:variance (fun y:eC=>y) (fy v.toNNReal)=(v.toNNReal:eC) := variance_id_gaussianReal
 rw[variance_eq_integral aemeasurable_id',integral_id_gaussianReal] at b
 simpa[Real.coe_toNNReal v e] using b
private lemma b2 {n : Type*} [MeasurableSpace n] {P : fI n}
 {o : n -> eC -> eC} (e : gX P o) {t : eC} (ht : t ∈ eE) :
 P.map (fun p=>o p t)=fy (t*(1-t)).toNNReal:=by
 have h:=e.2.2.2 1 (fun _=>1) (fun _=>t) (fun _=>ht);have b:gg t t=t*(1-t):=by simp[bridgeCov]; ring
 simpa[b] using h
private lemma dF {q : Type*} [MeasurableSpace q] {P : fI q}
 {p : q -> eC -> eC} (o : gX P p) {a : eC} (v : a ∈ eF) :
 ∀ᵐ b∂P,p b a≠0:=by
 have n:=b2 o (fY v);have w:(a*(1-a)).toNNReal≠0 := (js (g5 v.1 (eN v.2))).ne';rw[ae_iff]
 have e:{b:q | ¬p b a≠0} = (fun b=>p b a) ⁻¹' ({0}:Set eC):=by ext b; simp
 rw[e,<-jL (o.2.2.1 a (fY v)) (jO 0), n,fy,jJ 0 w,lB _ (jO 0)];simp
private lemma aX {T : Type*} [MeasurableSpace T] {X : T -> eC -> eC} (K : ∀ O, ff (X O) (eE))
 (E : ∀ t ∈ eE, fe (fun O => X O t)) :
 fe (fun p:T × eC=>if p.2∈eF then X p.1 p.2 else 0):=by
 let o:ℕ->T × eC->eC:=fun M p =>
  if p.2∈eF then
   bk (M+1) (fun j=>X p.1 ((j:eC)/(M+1:ℕ))) p.2
  else 0
 have v:∀M:ℕ,fe (o M):=fun M=>by
  refine Measurable.ite (measurableSet_Ioo.preimage i8) ?_ fM
  refine hJ _ fun j _ => ?_
  have Z:((j:eC)/(M+1:ℕ))∈eE := ⟨by positivity,(jd (by positivity:(0:eC)<((M+1:ℕ):eC))).mpr
        (by exact_mod_cast g3 j.2)⟩
  exact Measurable.ite (measurableSet_Ico.preimage i8) ((E _ Z).comp je) fM
 refine kW v ?_
 rw[tendsto_pi_nhds];intro⟨O,x⟩;by_cases hx:x∈eF
 · simp only[o,jN hx];rw[k2];intro ε U;have h0:=ma (K O x (fY hx)) ε U;obtain⟨δ,W,Q⟩:=h0
   obtain⟨N,hN⟩:=kl (1/δ);refine⟨N,fun M hM => ?_⟩
   have b:(0:eC)<((M+1:ℕ):eC):=by positivity
   let k:ℕ:=Nat.floor (x*(M+1:ℕ));have q:k<M+1:=by
    rw[ov (gk (g3 hx.1) (g3 b))];nlinarith[hx.2]
   let n:Fin (M+1):=⟨k,q⟩;have e:x∈Ico ((n:eC)/(M+1:ℕ)) (((n:ℕ)+1:eC)/(M+1:ℕ)) :=
    ⟨(div_le_iff₀ b).mpr (lR (gk (g3 hx.1) (g3 b))), (lt_div_iff₀ b).mpr (j8 _)⟩
   have R:bk (M+1) (fun j=>X O ((j:eC)/(M+1:ℕ))) x = X O ((n:eC)/(M+1:ℕ)):=by
    unfold bk;rw[jR n]
    · exact iu e _
    · intro j _ Y;refine ho (fun w=>Y (Fin.ext ?_)) _
      have h1:(j:ℕ)<(n:ℕ)+1:=by exact_mod_cast (jq b).mp (gI w.1 e.2)
      have h2:(n:ℕ)<(j:ℕ)+1:=by exact_mod_cast (jq b).mp (gI e.1 w.2)
      omega
    · simp
   rw[R];have h6:(1:eC)/(M+1:ℕ)<δ:=by
    rw[div_lt_iff₀ b];have h1:1/δ<((M+1:ℕ):eC) := gj hN (by exact_mod_cast op hM)
    rwa[div_lt_iff₀ W,iy] at h1
   have J:dist ((n:eC)/(M+1:ℕ)) x<δ:=by
    rw[gJ,mU];have h1:(n:eC)/(M+1:ℕ)<=x:=e.1
    have h2:x<(n:ℝ)/(M+1:ℕ)+1/(M+1:ℕ):=by simpa[add_div] using e.2
    exact⟨by linarith,by linarith⟩
   exact Q ⟨by positivity,(jd b).mpr (by exact_mod_cast g3 q)⟩ J
 · simp only[o,l4 hx];exact gA (x:=(0:eC))
private lemma a7 {Z : Type*} [MeasurableSpace Z] {P : fI Z} {J : Z -> eC -> eC} (o : gX P J) :
 fb (fun b=>‖fW (J b)‖^2) P /\ ∫ b,‖fW (J b)‖^2∂P=1/6:=by
 have:fF P:=o.1;let G:Z × eC->eC:=fun p=>if p.2∈eF then (J p.1 p.2)^2 else 0
 have W:fe G:=by
  have h6:=aX (fun b=>(o.2.1 b).1) o.2.2.1;have U:G=fun p=>(if p.2∈eF then J p.1 p.2 else 0)^2:=by
   ext p; dsimp only[G]; by_cases h:p.2∈Ioo (0:ℝ) 1<;>simp[h]
  rw[U]; exact h6.pow_const 2
 have Q:∫⁻ p:Z × eC,ofReal (G p)∂(P.prod e5) = ofReal (1/6):=by
  rw[lintegral_prod_symm _ (W.ennreal_ofReal.aemeasurable)];have N:∀x∈eF,
   ∫⁻ b,ofReal (G (b,x))∂P=ofReal (x*(1-x)):=by
   intro x q;simp only[G,jN q];have R:=b2 o (fY q);have Y:fe (fun b=>J b x):=o.2.2.1 x (fY q)
   have X:0<=x*(1-x):=gk (g3 q.1) (iw (g3 q.2))
   have e:fb (fun y:eC=>y^2) (fy (x*(1-x)).toNNReal):=by
    simpa using (memLp_id_gaussianReal (μ:=(0:eC)) (v:=(x*(1-x)).toNNReal) 2).integrable_sq
   have w:fb (fun b=>(J b x)^2) P:=by
    rw[<-R] at e;exact (hD e.aestronglyMeasurable Y.aemeasurable).mp e
   have K:∫ b,(J b x)^2∂P = ∫ y:eC,y^2∂(P.map (fun b=>J b x)) :=
    (gz Y.aemeasurable ((kq 2).aestronglyMeasurable)).symm
   rw[<-gY w (eM fun _=>iQ _), K,R,dy _ X]
  have O:∫⁻ x,(∫⁻ b,ofReal (G (b,x))∂P)∂e5 = ∫⁻ x,ofReal (x*(1-x))∂e5:=by
   refine lintegral_congr_ae ?_
   filter_upwards[gq f5] with x q using N x q
  rw[O,<-gY ((aa (by fun_prop:ContinuousOn (fun x:eC=>x*(1-x))
             (eE))).integrable kb)
   (by filter_upwards[gq f5] with x q
       exact gk (g3 q.1) (by linarith[q.2]))]
  congr 1;rw[unitMeasure,<-gZ,<-gr zero_le_one];have T:∫ x in (0:eC)..1,x*(1-x) =
   (∫ x in (0:eC)..1,x) - ∫ x in (0:eC)..1,x^2:=by
   rw[<-jZ (continuous_id'.intervalIntegrable 0 1) ((kq 2).intervalIntegrable 0 1)]
   exact gM fun x _=>by ring
  have h0:∫ x in (0:eC)..1,x=1/2:=by simp[integral_id]
  rw[T,h0,integral_pow]; norm_num
 have E:fb G (P.prod e5):=by
  refine⟨W.aestronglyMeasurable,?_⟩
  rw[hasFiniteIntegral_iff_norm];have U:(fun p=>ofReal ‖G p‖)=fun p=>ofReal (G p):=by
   ext p; rw[fZ,f6 (by dsimp only[G]; split_ifs<;>positivity)]
  rw[U,Q]; exact kO
 have n:∀b,‖fW (J b)‖^2=∫ x,G (b,x)∂e5:=fun b=>by
  rw[aR (aa (o.2.1 b).1)];refine gb ?_
  filter_upwards[gq f5] with x q
  dsimp only[G]; rw[jN q]
 refine⟨E.integral_prod_left.congr (eM fun b=>(n b).symm),?_⟩
 simp_rw[n];rw[<-jV G E,integral_eq_lintegral_of_nonneg_ae
  (eM fun p=>by dsimp only[G]; split_ifs<;>positivity)
  W.aestronglyMeasurable,Q,ix (by norm_num)]
private lemma bq {f : eC -> eC} (hf : ff f (eE)) : ‖fW (fun x=>|f x|)‖=‖fW f‖:=by
 have b:‖fW (fun x=>|f x|)‖^2=‖fW f‖^2:=by rw[aR (aa hf.abs), aR (aa hf)];simp_rw[sq_abs]
 exact ni (lK b.le (gG _)) (lK b.ge (gG _))
private lemma bE {o : Type*} [MeasurableSpace o] {P : fI o} {n : o -> eC -> eC} (b : gX P n) :
 fb (fun e=>‖fW (n e)‖) P:=by
 have:fF P:=b.1;have p:fe (fun e=>‖fW (n e)‖) := jF.measurable.comp
   (ah (fun e=>(b.2.1 e).1) b.2.2.1)
 refine ((f7 (1:eC)).add (a7 b).1).mono' p.aestronglyMeasurable (eM fun e => ?_)
 rw[fZ,f6 (gG _)];change ‖fW (n e)‖<=1+‖fW (n e)‖^2;nlinarith[iQ (‖fW (n e)‖-1)]
private lemma aU {μ : fI gf} (v : jD μ) : fF μ/\fb (fun z:gf=>‖z‖^2) μ /\
  fb (fun z:gf=>‖z‖) μ/\∫ z:gf,‖z‖^2 ∂μ=1/6:=by
 obtain⟨Ω,q,P,n,b,rfl⟩:=v;let _:MeasurableSpace Ω:=q;have:fF P:=b.1
 have p:fe (fun e=>fW (fun x=>|n e x|)) :=
  ah (fun e=>(b.2.1 e).1.abs) fun t ht=>mAbs (b.2.2.1 t ht)
 have o:fF (P.map (fun e=>fW (fun x=>|n e x|))) := gx p.aemeasurable;have w:fb (fun z:gf=>‖z‖^2)
  (P.map (fun e=>fW (fun x=>|n e x|))):=by
  unfold fb; rw[hD (by fun_prop) p.aemeasurable];refine (a7 b).1.congr (eM fun e => ?_)
  change ‖fW (n e)‖^2=‖fW (fun x=>|n e x|)‖^2;rw[bq (b.2.1 e).1]
 have E:fb (fun z:gf=>‖z‖) (P.map (fun e=>fW (fun x=>|n e x|))):=by
  unfold fb; rw[hD (by fun_prop) p.aemeasurable];refine (bE b).congr (eM fun e => ?_)
  change ‖fW (n e)‖=‖fW (fun x=>|n e x|)‖;rw[bq (b.2.1 e).1]
 refine⟨o,w,E,?_⟩
 rw[gz p.aemeasurable (by fun_prop)];simp_rw[bq (b.2.1 _).1];exact (a7 b).2
private noncomputable def ae (a t : eC) : eC := gg t a/(a*(1-a))
private noncomputable def ac {n : Type*} (e : n -> eC -> eC) (a : eC) (b : n) (t : eC) : eC :=
 e b t-ae a t*e b a
private noncomputable def bd (a s t : eC) : eC := gg s t-gg s a*gg t a/(a*(1-a))
private lemma ch {a t : eC} (b : a ∈ eF) (ht : t ∈ eE) : 0<=ae a t/\ae a t<=1:=by
 have e:0<a*(1-a):=g5 b.1 (eN b.2);unfold ae gg bridgeCov;rcases ky t a with hta | hat
 · rw[ij hta];have h1:(t-t*a)/(a*(1-a))=t/a:=by
    have:1-a≠0:=gW (eN b.2);field_simp[gW b.1,this]
   rw[h1];exact⟨div_nonneg ht.1 (g3 b.1),(jd b.1).mpr hta⟩
 · rw[iR hat];have h1:(a-t*a)/(a*(1-a))=(1-t)/(1-a):=by
    have:1-a≠0:=gW (eN b.2);field_simp[gW b.1,this]
   rw[h1];exact⟨div_nonneg (iw ht.2) (by linarith[b.2]),
                                   (jd (by linarith[b.2])).mpr (by linarith)⟩
private lemma bW (s t : eC) : gg s t=gg t s:=by simp[bridgeCov,min_comm,mul_comm]
private lemma eo {a b : eC} (o : a ∈ eF) (v : b ∈ eF) (p : b ≠ a) : 0<bd a b b:=by
 have n:0<1-a:=eN o.2;have q:0<1-b:=eN v.2;unfold bd gg bridgeCov;rcases ke p with hlt | hgt
 · rw[n4,ij (g3 hlt)]
   have e:b-b*b-(b-b*a)*(b-b*a)/(a*(1-a))=b*(a-b)/a:=by field_simp[gW o.1,gW n]; ring
   rw[e]; exact lv (g5 v.1 (eN hlt)) o.1
 · rw[n4,iR (g3 hgt)];have e:b-b*b-(a-b*a)*(a-b*a)/(a*(1-a)) = (1-b)*(b-a)/(1-a):=by
    field_simp[gW o.1,gW n]; ring
   rw[e]; exact lv (g5 q (eN hgt)) n
private lemma ct {Ω : Type*} [MeasurableSpace Ω] {P : fI Ω}
 {o : Ω -> eC -> eC} (K : gX P o) {a : eC} (U : a ∈ eF)
 {m : ℕ} {t : Fin m -> eC} (ht : ∀ j, t j ∈ eE) :
 P.map (fun e=>(o e a,fun j=>ac o a e (t j))) = (fy (a*(1-a)).toNNReal).prod
   (P.map (fun e j=>ac o a e (t j))):=by
 have:fF P:=K.1;have N:fe (fun e=>o e a):=K.2.2.1 a (fY U);have Z:fe (fun e j=>ac o a e (t j)) :=
  gT fun j=>(K.2.2.1 (t j) (ht j)).sub (fM.mul N)
 have:fF (P.map (fun e j=>ac o a e (t j))) := gx Z.aemeasurable;refine lG (funext fun L => ?_)
 let c₀:eC:=L (1,0);let c:Fin m->eC:=fun j=>L (0,Pi.single j 1)
 have hL:∀(y:eC) (v:Fin m->eC),L (y,v)=c₀*y+∑ j,c j*v j:=by
  intro y v;have Q:(y,v)=y•((1:eC),(0:Fin m->eC)) + ∑ j:Fin m,v j•((0:eC),Pi.single j (1:eC)):=by
   refine Prod.ext ?_ (funext fun i => ?_)
   · change y=y*1+(∑ j:Fin m,v j•((0:eC),Pi.single j (1:eC))).1;rw[Prod.fst_sum]; simp
   · change v i=(y•((1:eC),(0:Fin m->eC))).2 i + (∑ j:Fin m,v j•((0:eC),Pi.single j (1:eC))).2 i
     rw[Prod.snd_sum,nu]; simp[Pi.single_apply]
  conv_lhs=>rw[Q]
  rw[map_add,nf,map_sum];have O:∑ j:Fin m,L (v j•((0:eC),Pi.single j (1:eC))) =
   ∑ j:Fin m,c j*v j:=ga rfl fun j _=>by
   rw[nf,gC,iy]
  rw[O,gC,iy y c₀]
 have q:∀n:eC, P.map (fun e=>n*o e a+∑ j,c j*ac o a e (t j)) = fy (n^2*(a*(1-a)) +
    ∑ i,∑ j,c i*c j*bd a (t i) (t j)).toNNReal:=by
  intro n;let s:Fin (m+1)->eC:=Fin.cases a t;have hs:∀i,s i∈eE :=
   Fin.cases (fY U) ht
  let coeff:Fin (m+1)->eC :=
   Fin.cases (n - ∑ j,c j*ae a (t j)) c
  have u3:(fun e=>n*o e a+∑ j,c j*ac o a e (t j)) = fun e=>∑ i,coeff i*o e (s i):=by
   ext e;rw[mg];simp only[coeff,s,Fin.cases_zero,Fin.cases_succ,ac];rw[sub_mul,jp]
   simp_rw[mul_sub,hT,ip];ring
  have h8:∑ i,∑ j,coeff i*coeff j*gg (s i) (s j) =
   n^2*(a*(1-a))+∑ i,∑ j,c i*c j*bd a (t i) (t j):=by
   have h6:gg a a=a*(1-a):=by simp[bridgeCov]; ring
   have J:a*(1-a)≠0:=gW (g5 U.1 (eN U.2));rw[mg];simp_rw[mg,coeff,s,Fin.cases_zero,Fin.cases_succ]
   have E:∑ j,c j*gg (t j) a = (∑ j,c j*ae a (t j))*(a*(1-a)):=by
    rw[jp];refine ga rfl fun j _ => ?_
    rw[ae,ip,div_mul_cancel₀ _ J]
   have h1:∑ j,(n - ∑ k,c k*ae a (t k))*c j*gg a (t j) =
    (n - ∑ k,c k*ae a (t k))*(∑ j,c j*gg (t j) a):=by
    rw[gN];exact ga rfl fun j _=>by rw[bW a (t j)]; ring
   have h2:∑ i,(c i*(n - ∑ k,c k*ae a (t k))*gg (t i) a + ∑ j,c i*c j*gg (t i) (t j)) =
    (n - ∑ k,c k*ae a (t k))*(∑ i,c i*gg (t i) a) +
    ∑ i,∑ j,c i*c j*gg (t i) (t j):=by
    rw[Finset.sum_add_distrib,gN];congr 1;exact ga rfl fun i _=>by ring
   have h3:∑ i,∑ j,c i*c j*bd a (t i) (t j) = (∑ i,∑ j,c i*c j*gg (t i) (t j)) -
    (∑ j,c j*ae a (t j))^2*(a*(1-a)):=by
    have Y:∀i j:Fin m,c i*c j*bd a (t i) (t j) = c i*c j*gg (t i) (t j) -
     c i*c j*(gg (t i) a*gg (t j) a/(a*(1-a))):=fun i j=>by
     dsimp only[bd]; ring
    simp_rw[Y,hT];congr 1
    calc (∑ i,∑ j,c i*c j*(gg (t i) a*gg (t j) a/(a*(1-a))))
      _ = ∑ i,∑ j,(c i*ae a (t i))*(c j*ae a (t j))*(a*(1-a)) :=
         ga rfl fun i _=>ga rfl fun j _=>by simp only[ae]; field_simp[J]
      _ = (∑ j,c j*ae a (t j))^2*(a*(1-a)):=by
         rw[sq,jp,jp]
         exact ga rfl fun i _=>by rw[gN,jp]
   rw[h1,h2,h3,h6,E];ring
  rw[u3,K.2.2.2 (m+1) coeff s hs,h8]
 have u5:0<=a*(1-a):=gk (g3 U.1) (iw (g3 U.2));have u4:0<=∑ i,∑ j,c i*c j*bd a (t i) (t j):=by
  let s:Fin (m+1)->eC:=Fin.cases a t;have hs:∀i,s i∈eE:=Fin.cases (fY U) ht
  let coeff:Fin (m+1)->eC:=Fin.cases (-(∑ j,c j*ae a (t j))) c;have u9:=br coeff hs
  have J:a*(1-a)≠0:=gW (g5 U.1 (eN U.2));have h6:gg a a=a*(1-a):=by simp[bridgeCov]; ring
  have h0:∑ i,∑ j,coeff i*coeff j*gg (s i) (s j) = ∑ i,∑ j,c i*c j*bd a (t i) (t j):=by
   rw[mg];simp_rw[mg,coeff,s,Fin.cases_zero,Fin.cases_succ,h6,bd, mul_sub,hT]
   have E:∀j,gg a (t j)=ae a (t j)*(a*(1-a)):=fun j=>by rw[bW,ae,div_mul_cancel₀ _ J]
   have horth':∀i,gg (t i) a=ae a (t i)*(a*(1-a)):=fun i=>by rw[ae,div_mul_cancel₀ _ J]
   simp_rw[E,horth',Finset.sum_add_distrib];let b:eC:=∑ k,c k*ae a (t k)
   have u8:∑ j,-b*c j*(ae a (t j)*(a*(1-a))) = -(b^2*(a*(1-a))):=by
    calc (∑ j,-b*c j*(ae a (t j)*(a*(1-a))))
      _ = ∑ j,-(b*(c j*ae a (t j))*(a*(1-a))) :=
         ga rfl fun j _=>by ring
      _ = -(∑ j,b*(c j*ae a (t j))*(a*(1-a))) :=
         by rw[lm]
      _ = -(b*(∑ j,c j*ae a (t j))*(a*(1-a))):=by rw[gN,jp]
      _ = -(b^2*(a*(1-a))):=by dsimp only[b]; ring
   have u7:∑ i,c i * -b*(ae a (t i)*(a*(1-a))) = -(b^2*(a*(1-a))):=by
    calc (∑ i,c i * -b*(ae a (t i)*(a*(1-a))))
      _ = ∑ i,-((c i*ae a (t i))*b*(a*(1-a))) :=
         ga rfl fun i _=>by ring
      _ = -(∑ i,(c i*ae a (t i))*b*(a*(1-a))) :=
         by rw[lm]
      _ = -((∑ i,c i*ae a (t i))*b*(a*(1-a))):=by rw[jp,jp]
      _ = -(b^2*(a*(1-a))):=by dsimp only[b]; ring
   have u6:∑ i,∑ j,c i*c j * (ae a (t i)*(a*(1-a))*(ae a (t j)*(a*(1-a))) /
     (a*(1-a)))=b^2*(a*(1-a)):=by
    have u0:b^2*(a*(1-a)) = ∑ i,∑ j,(c i*ae a (t i))*(c j*ae a (t j))*(a*(1-a)):=by
     dsimp only[b]; rw[sq,jp,jp];exact ga rfl fun i _=>by rw[gN,jp]
    rw[u0];exact ga rfl fun i _=>ga rfl fun j _=>by field_simp[J]
   have h7:(∑ i,∑ j,(c i*c j*gg (t i) (t j) - c i*c j*(ae a (t i)*(a*(1-a))*(ae a (t j)*(a*(1-a))) /
     (a*(1-a))))) =
    (∑ i,∑ j,c i*c j*gg (t i) (t j)) -
    (∑ i,∑ j,c i*c j*(ae a (t i)*(a*(1-a)) * (ae a (t j)*(a*(1-a)))/(a*(1-a)))):=by
    simp_rw[hT]
   have W:(∑ k,-(c k*ae a (t k))) = -b:=by rw[lm]
   rw[W] at *;rw[u8,u7];have h3':∑ i,∑ j,c i*c j*bd a (t i) (t j) =
    (∑ i,∑ j,c i*c j*gg (t i) (t j))-b^2*(a*(1-a)):=by
    have Y:∀i j,c i*c j*bd a (t i) (t j) = c i*c j*gg (t i) (t j) - c i*c j*(ae a (t i)*(a*(1-a)) *
      (ae a (t j)*(a*(1-a)))/(a*(1-a))):=fun i j=>by
     simp only[bd,ae]; field_simp[J]
    simp_rw[Y,hT,u6]
   have h0':(-∑ j,c j*ae a (t j))*(-∑ j,c j*ae a (t j))*(a*1) -
    (-∑ j,c j*ae a (t j))*(-∑ j,c j*ae a (t j))*(a*a) =
    b^2*(a*(1-a)):=by dsimp only[b]; ring
   have v1:a*1-a*a=a*(1-a):=by ring
   simp_rw[v1] at *; linarith[h3',h0',u6]
  rwa[h0] at u9
 have T:fe (fun e=>c₀*o e a+∑ j,c j*ac o a e (t j)) := (fM.mul N).add (hJ _ fun j _ =>
   fM.mul ((K.2.2.1 (t j) (ht j)).sub (fM.mul N)))
 have u2:charFunDual (P.map (fun e=>(o e a,fun j=>ac o a e (t j)))) L =
  gE (-(((c₀^2*(a*(1-a)):eC):ℂ)/2)) *
  gE (-(((∑ i,∑ j,c i*c j*bd a (t i) (t j):eC):ℂ)/2)):=by
  rw[jK,gz (N.prodMk Z).aemeasurable (by fun_prop)]
  have h0:(∫ e,gE ((L (o e a,fun j=>ac o a e (t j)):eC) * I)∂P)=charFun (P.map (fun e=>c₀*o e a +
    ∑ j,c j*ac o a e (t j))) 1:=by
   rw[j6,gz T.aemeasurable (by fun_prop)];refine gb (eM fun e => ?_)
   simp[hL]
  rw[h0,q c₀,jy, g9 _ (add_nonneg (gk (iQ c₀) u5) u4),<-j5];congr 1; push_cast; ring
 have u1:charFunDual ((fy (a*(1-a)).toNNReal).prod (P.map (fun e j=>ac o a e (t j)))) L =
  gE (-(((c₀^2*(a*(1-a)):eC):ℂ)/2)) *
  gE (-(((∑ i,∑ j,c i*c j*bd a (t i) (t j):eC):ℂ)/2)):=by
  rw[jK];have w:fb (fun p:eC × (Fin m->eC) =>
   gE ((L p:eC)*I))
   ((fy (a*(1-a)).toNNReal).prod (P.map (fun e j=>ac o a e (t j)))) :=
   (f7 (1:eC)).mono' (by fun_prop) (eM fun _=>kP (hX _))
  rw[jV _ w];have R:∀y:eC,∀v:Fin m->eC, gE ((L (y,v):eC)*I) = gE ((c₀*y:eC)*I) *
    gE ((∑ j,c j*v j:eC)*I):=fun y v=>by
   rw[<-j5,hL y v]; congr 1; push_cast; ring
  simp_rw[R,gh,iF];congr 1
  · have v3:∫ y:eC,gE ((c₀*y:eC)*I) ∂fy (a*(1-a)).toNNReal = charFun (fy (a*(1-a)).toNNReal) c₀:=by
     rw[j6];exact gb (eM fun y=>by push_cast; ring)
    rw[v3,jy,g9 _ u5];congr 1; push_cast; ring
  · have v0:fe (fun e=>(0:eC)*o e a+∑ j,c j*ac o a e (t j)) := (fM.mul N).add (hJ _ fun j _ =>
      fM.mul ((K.2.2.1 (t j) (ht j)).sub (fM.mul N)))
    have X:fk (fun v:Fin m->eC =>
     gE ((∑ j,c j*v j:eC)*I)):=by
     have:fk (fun v:Fin m->eC=>∑ j,c j*v j) := kY _ fun j _=>fN.mul (jY j)
     fun_prop
    rw[gz Z.aemeasurable X.aestronglyMeasurable]
    have v2:(∫ e,gE ((∑ j,c j*ac o a e (t j):eC)*I)∂P) = charFun (P.map (fun e=>(0:eC)*o e a +
      ∑ j,c j*ac o a e (t j))) 1:=by
     rw[j6,gz v0.aemeasurable (by fun_prop)];simp
    rw[v2,q 0,jy];simp[Real.coe_toNNReal _ u4]
 rw[u2,u1]
private lemma cm {E : Type*} [MeasurableSpace E] {P : fI E} {p : E -> eC -> eC} (q : gX P p)
 {a : eC} (J : a ∈ eF) {b : eC} (N : b ∈ eE) :
 P.map (fun e=>ac p a e b)=fy (bd a b b).toNNReal:=by
 let s:Fin 2->eC:=![a,b];have K:∀i,s i∈eE:=Fin.cases (fY J)
  (Fin.cases N fun i=>Fin.elim0 i)
 let c:Fin 2->eC:=![-ae a b,1]
 have o:(fun e=>ac p a e b)=fun e=>∑ i,c i*p e (s i):=by ext e; simp[Fin.sum_univ_two,c,s,ac]; ring
 have n:∑ i,∑ j,c i*c j*gg (s i) (s j)=bd a b b:=by
  have v:a*(1-a)≠0:=gW (g5 J.1 (eN J.2));have w:gg a a=a*(1-a):=by simp[bridgeCov]; ring
  simp only[oF,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,c,s, w,bd,ae,bW a b]
  field_simp[v]; ring
 rw[o,q.2.2.2 2 c s K,n]
private lemma dA {v : Type*} [MeasurableSpace v] {P : fI v} {q : v -> eC -> eC} (n : gX P q)
 {a b : eC} (J : a ∈ eF) (E : b ∈ eF) (w : b ≠ a) :
 ∀ᵐ e∂P,ac q a e b≠0:=by
 have p:=cm n J (fY E);have K:(bd a b b).toNNReal≠0 := (js (eo J E w)).ne'
 have N:fe (fun e=>ac q a e b) := (n.2.2.1 b (fY E)).sub (fM.mul (n.2.2.1 a (fY J)));rw[ae_iff]
 have o:{e:v | ¬ac q a e b≠0} = (fun e=>ac q a e b) ⁻¹' ({0}:Set eC):=by ext e; simp
 rw[o,<-jL N (jO 0),p,fy,jJ 0 K,lB _ (jO 0)];simp
private lemma dg {η : eC} (q : 0 < η) {g : eC -> eC}
 (h6 : fe g) {B : eC} (_ : 0 ≤ B) (h7 : ∀ y, |g y| ≤ B) :
 ∫ y:eC,η⁻¹*eX (|y| / η)*g y = ∫ u in (0:eC)..1,eX u*(g (η*u)+g (-(η*u))):=by
 obtain⟨C₁,w,K⟩:=ax;have h8:fk (eX) := (gl (n:=2)).continuous_deriv (by norm_num)
 have E:∀y:eC,η < |y|->eX (|y| / η)=0:=fun y o =>
  bl ((lf q).mpr (g3 o))
 have Z:fb (fun y:eC=>η⁻¹*eX (|y| / η)*g y) volume:=by
  have O:fb ((Icc (-η) η).indicator fun _:eC=>η⁻¹*C₁*B) volume :=
   (ln (hs:=l1.ne)).integrable_indicator ja
  refine O.mono' (((fM.mul (h8.measurable.comp (by fun_prop))).mul h6).aestronglyMeasurable)
   (eM fun y => ?_)
  by_cases o:y∈Icc (-η) η
  · rw[iu o,fZ,gK,gK,gF (eQ q)];have Q:0<=η⁻¹:=eR (g3 q);have N:η⁻¹ * |eX (|y| / η)|<=η⁻¹*C₁ :=
     f2 (K _) Q
    exact (g8 N (h7 y) (go _) (gk Q w)).trans_eq (by ring)
  · have U:η < |y|:=by
     rw[nP,nL,nU,nU] at o;rcases o with h1 | h2
     · rw[kC (by linarith)]; linarith
     · rw[gF (by linarith)]; linarith
    simp[indicator_of_notMem o,E y U]
 have J:∀e:eC,e=1\/e = -1 -> ∫ y in Ioi (0:eC),η⁻¹*eX (y/η)*g (e*y) =
   ∫ u in (0:eC)..1,eX u*g (e*(η*u)):=by
  intro e u3;have T:∫ y in Ioi (0:eC),η⁻¹*eX (y/η)*g (e*y) =
   ∫ y in Ioc (0:eC) η,η⁻¹*eX (y/η)*g (e*y):=by
   rw[<-iG k5,<-iG jm];refine gb (eM fun y => ?_)
   by_cases o:0<y
   · by_cases hyη:y<=η
     · simp[mem_Ioi.mpr o,mem_Ioc.mpr ⟨o,hyη⟩]
     · have U:η < |y|:=by rw[gF o]; linarith
       simp[mem_Ioi.mpr o,show y ∉ Ioc 0 η from fun h=>hyη h.2,
        show eX (y/η)=0 from by simpa[abs_of_pos o] using E y U]
   · simp[show y ∉ Ioi 0 from o,show y ∉ Ioc 0 η from fun h=>o h.1]
  rw[T,<-gr (g3 q)];have R:=intervalIntegral.integral_comp_mul_left
   (fun u=>eX u*g (e*(η*u))) (inv_ne_zero (gW q))
   (a:=(0:eC)) (b:=η)
  simp only[gC,inv_inv,jh,inv_mul_cancel₀ (gW q)] at R;have Y:∫ x in (0:eC)..η,
   η⁻¹*eX (x/η)*g (e*x) =
   η⁻¹*∫ x in (0:eC)..η, eX (η⁻¹*x)*g (e*(η*(η⁻¹*x))):=by
   rw[<-hO];refine gM fun x _ => ?_
   rw[mul_inv_cancel_left₀ (gW q),ml,ip]
  rw[Y,R,inv_mul_cancel_left₀ (gW q)]
 have h0:=(integral_add_compl (s:=Ioi (0:eC)) k5 Z).symm;rw[h0,compl_Ioi]
 have W:∫ y in Ioi (0:eC),η⁻¹*eX (|y| / η)*g y = ∫ u in (0:eC)..1,eX u*g (η*u):=by
  have hc:∫ y in Ioi (0:eC),η⁻¹*eX (|y| / η)*g y = ∫ y in Ioi (0:eC),η⁻¹*eX (y/η)*g (1*y) :=
   mn k5 fun y (o:0<y)=>by simp[abs_of_pos o]
  rw[hc,J 1 (Or.inl rfl)];simp
 have X:∫ y in Iic (0:eC),η⁻¹*eX (|y| / η)*g y = ∫ u in (0:eC)..1,eX u*g (-(η*u)):=by
  have p:=integral_comp_neg_Ioi (c:=(0:eC)) (fun y:eC=>η⁻¹*eX (|y| / η)*g y);simp only[oy] at p
  rw[<-p];have hc:∫ y in Ioi (0:eC),η⁻¹*eX (|-y| / η)*g (-y) =
   ∫ y in Ioi (0:eC),η⁻¹*eX (y/η)*g ((-1)*y) :=
   mn k5 fun y (o:0<y)=>by rw[lw,gF o,nW]
  rw[hc,J (-1) (Or.inr rfl)];simp
 rw[W,X];have v:∀s:eC,fD (fun u=>eX u*g (s*u)) volume 0 1:=fun s=>by
  refine⟨((ln (hs:=measure_Ioc_lt_top.ne) (C:=C₁*B)).mono'
   ((h8.measurable.mul (h6.comp (fM.mul fP))).aestronglyMeasurable)
   (eM fun u=>by rw[fZ,gK]; exact g8 (K u) (h7 _) (go _) w)),
   by simp⟩
 have u1:=v η;have u0:fD (fun u=>eX u*g (-(η*u))) volume 0 1:=by
  simpa[neg_mul] using v (-η)
 rw[<-intervalIntegral.integral_add u1 u0];exact gM fun u _=>by ring
private lemma bX {Ω : Type*} [MeasurableSpace Ω] {P : fI Ω}
 {J : Ω -> eC -> eC} (N : gX P J) (S : Finset eC)
 (hS : (S : Set eC) ⊆ eF) {a : eC} (v9 : a ∈ S) :
 Tendsto (fun η:eC=>η⁻¹*∫ w, eX (|J w a| / η) * ∏ b∈S.erase a,e4 (|J w b| / η)∂P)
  (eO) (fE (√(2/π)/√(a*(1-a)))):=by
 classical
 have:fF P:=N.1;have ha:a∈eF:=hS v9;have U:0<a*(1-a):=g5 ha.1 (eN ha.2)
 have v1:(a*(1-a)).toNNReal≠0:=(js U).ne';let T:Finset eC:=S.erase a;let m:ℕ:=T.card
 let e:Fin m ≃ ↥T:=(Fintype.equivFinOfCardEq (oD T)).symm;let t:Fin m->eC:=fun j=>(e j).1
 have X:∀j,t j∈eF:=fun j=>hS (iY (e j).2)
 have ht:∀j,t j∈eE:=fun j=>fY (X j)
 have u5:∀j,t j≠a:=fun j=>jU (e j).2
 have u1:=ct N ha ht;let o:eC->eC->eC:=fun η y =>
  ∫ w,∏ j:Fin m, e4 (|ac J a w (t j)+ae a (t j)*y| / η)∂P
 have E:∀ η:eC,fe (o η):=fun η=>by
  have v8:fe (fun p:Ω × eC=>∏ j:Fin m, e4 (|ac J a p.1 (t j)+ae a (t j)*p.2| / η)):=by
   refine iE _ fun j _ =>
    fL.measurable.comp ?_
   have h7:fe (fun w=>ac J a w (t j)) := (N.2.2.1 (t j) (ht j)).sub (fM.mul (N.2.2.1 a (fY ha)))
   exact (mAbs ((h7.comp je).add (fM.mul i8))).div_const η
  exact StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_left v8.stronglyMeasurable)
 have q:∀ η y:eC,0<=o η y/\o η y<=1:=fun η y=>by
  refine⟨iq fun w=>g7 fun _ _ =>
   f1 _,?_⟩
  calc o η y<=∫ _:Ω,(1:eC)∂P:=by
        refine ly ?_ (f7 1) fun w =>
         ii (fun _ _=>f1 _)
          (fun _ _=>gi _)
        refine (f7 (1:eC)).mono' ?_ (eM fun w => ?_)
        · refine (iE _ fun j _ =>
           fL.measurable.comp ?_).aestronglyMeasurable
          have h7:fe (fun w=>ac J a w (t j)) :=
           (N.2.2.1 (t j) (ht j)).sub
            (fM.mul (N.2.2.1 a (fY ha)))
          exact (mAbs (h7.add fM)).div_const η
        · rw[fZ,f6 (g7 fun _ _ =>
           f1 _)]
          exact ii (fun _ _=>f1 _)
           (fun _ _=>gi _)
    _ = 1:=by simp
 let pdf0:eC:=fJ (a*(1-a)).toNNReal 0;have K:∀y:eC,fJ (a*(1-a)).toNNReal y<=pdf0:=fun y=>by
  simp only[pdf0,i6,jr];refine f2 (kc ?_) (by positivity)
  have:0<=y^2/(2*((a*(1-a)).toNNReal:eC)):=by positivity
  simp only[n3 mJ,oy,zero_div];rw[nO]; exact m7 this
 have Y:∀ η:eC,0<η -> η⁻¹*∫ w,eX (|J w a| / η) * ∏ b∈S.erase a,e4 (|J w b| / η)∂P =
  ∫ u in (0:eC)..1,eX u * (fJ (a*(1-a)).toNNReal (η*u)*o η (η*u) +
    fJ (a*(1-a)).toNNReal (-(η*u))*o η (-(η*u))):=by
  intro η O;obtain⟨C₁,_,W⟩:=ax;have u8:fk (eX) := (gl (n:=2)).continuous_deriv (by norm_num)
  let Φ:eC × (Fin m->eC)->eC:=fun p =>
   η⁻¹*eX (|p.1| / η) * ∏ j:Fin m,e4 (|p.2 j+ae a (t j)*p.1| / η)
  have u3:fe Φ:=by
   refine (fM.mul (u8.measurable.comp (by fun_prop))).mul (iE _ fun j _ =>
     fL.measurable.comp ?_)
   have hl:fe (fun p:eC × (Fin m->eC)=>p.2 j+ae a (t j)*p.1) := ((g4 j).comp i8).add (fM.mul je)
   exact (kQ.measurable.comp hl).div_const η
  have v4:fe (fun w=>J w a):=N.2.2.1 a (fY ha);have u7:fe (fun w j=>ac J a w (t j)) :=
   gT fun j=>(N.2.2.1 (t j) (ht j)).sub (fM.mul v4)
  have:fF (P.map (fun w j=>ac J a w (t j))) := gx u7.aemeasurable
  have v3:η⁻¹*(∫ w,eX (|J w a| / η) * ∏ b∈S.erase a,e4 (|J w b| / η)∂P) =
   ∫ p,Φ p∂(P.map (fun w=>(J w a,fun j=>ac J a w (t j)))):=by
   rw[<-gh, gz (μ:=P) (v4.prodMk u7).aemeasurable u3.aestronglyMeasurable]
   refine gb (eM fun w => ?_)
   dsimp only[Φ]; rw[ip]; congr 2;rw[<-Finset.prod_coe_sort T,<-Equiv.prod_comp e (fun b:↥T =>
    e4 (|J w b.1| / η))]
   exact oq rfl fun j _=>by simp[ac,t]
  rw[v3,u1];have h8:fb Φ ((fy (a*(1-a)).toNNReal).prod (P.map (fun w j=>ac J a w (t j)))) :=
   (f7 (η⁻¹*C₁)).mono' u3.aestronglyMeasurable (eM fun p=>by
     rw[fZ,gK,gK,gF (eQ O), f6 (g7 fun _ _=>f1 _)]
     calc η⁻¹ * |eX (|p.1| / η)| *
           ∏ j:Fin m,e4 (|p.2 j+ae a (t j)*p.1| / η)
       _ <= η⁻¹*C₁*1:=g8
          (f2 (W _) (by positivity))
          (ii (fun _ _=>f1 _)
           (fun _ _=>gi _))
          (g7 fun _ _=>f1 _) (by positivity)
       _ = η⁻¹*C₁:=jE _)
  rw[jV Φ h8];have u0:∀y:eC,∫ v,Φ (y,v)∂(P.map (fun w j=>ac J a w (t j))) =
   η⁻¹*eX (|y| / η)*o η y:=fun y=>by
   dsimp only[Φ];have u6:fe (fun v:Fin m->eC=>∏ j:Fin m, e4 (|v j+ae a (t j)*y| / η)) :=
    iE _ fun j _=>by
     have hl:fe (fun v:Fin m->eC=>v j+ae a (t j)*y) := (g4 j).add fM;exact fL.measurable.comp
      ((kQ.measurable.comp hl).div_const η)
   rw[gh,gz u7.aemeasurable u6.aestronglyMeasurable]
  simp_rw[u0];rw[iU v1];have v7:(fun y:eC=>fJ (a*(1-a)).toNNReal y • (η⁻¹*eX (|y| / η)*o η y)) =
   fun y:eC=>η⁻¹*eX (|y| / η) * (fJ (a*(1-a)).toNNReal y*o η y):=by
   ext y; simp only[gC]; ring
  rw[v7];exact dg O ((by fun_prop:Measurable (fJ (a*(1-a)).toNNReal)).mul (E η))
   (gL _ _ 0) fun y=>by rw[f6 (gk (gL _ _ _) (q η y).1)];exact (f9 (gL _ _ _) (q η y).2).trans (K y)
 have R:∀s:eC,Tendsto (fun η:eC=>o η (s*η)) (eO) (fE 1):=by
  intro s;have h0:∀ᵐ w∂P,∀j:Fin m,ac J a w (t j)≠0 := eventually_all.mpr fun j=>dA N ha (X j) (u5 j)
  have h1:(1:eC)=∫ _:Ω,(1:eC)∂P:=by simp
  rw[h1];refine gP (fun _=>(1:eC)) ?_ ?_
   (f7 1) ?_
  · filter_upwards with η
    refine (iE _ fun j _ =>
     fL.measurable.comp ?_).aestronglyMeasurable
    have h7:fe (fun w=>ac J a w (t j)) := (N.2.2.1 (t j) (ht j)).sub (fM.mul (N.2.2.1 a (fY ha)))
    exact (mAbs (h7.add fM)).div_const η
  · filter_upwards with η
    refine eM fun w => ?_
    rw[fZ,f6 (g7 fun _ _ =>
     f1 _)]
    exact ii (fun _ _=>f1 _) (fun _ _=>gi _)
  · filter_upwards[h0] with w hω
    refine gA.congr' ?_
    have v2:∀j:Fin m,∀ᶠ η:eC in eO, 1<=|ac J a w (t j)+ae a (t j)*(s*η)| / η:=by
     intro j;let δj:eC:=|ac J a w (t j)| / (1 + |ae a (t j)*s|)
     have v0:0<δj:=lv (l9 (hω j)) (by positivity);filter_upwards[Ioo_mem_nhdsGT v0] with η O
     rw[lf O.1];have p2:η*(1 + |ae a (t j)*s|)<=|ac J a w (t j)| :=
      (le_div_iff₀ (by positivity)).mp (g3 O.2)
     have p1:|ac J a w (t j)| - |ae a (t j)*s| * η <=
      |ac J a w (t j)+ae a (t j)*(s*η)|:=by
      have h1:=nB (ac J a w (t j)) (-(ae a (t j)*(s*η)));rw[sub_neg_eq_add,lw,<-ip,gK,gF O.1] at h1
      simpa[mul_assoc] using h1
     linarith
    filter_upwards[eventually_all.mpr v2] with η O
    symm;exact m4 fun j _=>hQ (O j)
 have Z:√(2/π)/√(a*(1-a)) = ∫ u in (0:eC)..1,eX u*(2*pdf0):=by
  rw[intervalIntegral.integral_mul_const,bI,iH];simp only[pdf0,i6,g9 _ (g3 U),jr,
   n3 mJ,zero_div,oy,Real.exp_zero,jE]
  rw[lz (by norm_num:(0:eC)<=2),
   i3 (by positivity:(0:eC)<=2*π),
   i3 (by norm_num:(0:eC)<=2)]
  have h2:0<√2:=eS (by norm_num);have hp:0<√π:=eS io;have hv:0<√(a*(1-a)):=eS U
  field_simp[gW h2,gW hp,gW hv];rw[hH (by norm_num:(0:eC)<=2)]
 rw[Z];refine Tendsto.congr' (by
  filter_upwards[i5] with η O using (Y η O).symm) ?_
 simp_rw[gr zero_le_one];obtain⟨C₁,u2,W⟩:=ax;have u8:fk (eX) :=
  (gl (n:=2)).continuous_deriv (by norm_num)
 refine gP (fun _=>C₁*(2*pdf0)) ?_ ?_
  (f7 _) ?_
 · filter_upwards with η
   exact (u8.measurable.mul (((by fun_prop:Measurable (fJ (a*(1-a)).toNNReal)).comp
           (by fun_prop)).mul ((E η).comp (by fun_prop)) |>.add
    (((by fun_prop:Measurable (fJ (a*(1-a)).toNNReal)).comp
           (by fun_prop)).mul ((E η).comp (by fun_prop))))).aestronglyMeasurable
 · filter_upwards with η
   refine eM fun u => ?_
   rw[fZ,gK];refine g8 (W u) ?_ (go _) u2
   have v6:0<=fJ (a*(1-a)).toNNReal (η*u)*o η (η*u) := gk (gL _ _ _) (q η _).1
   have v5:0<=fJ (a*(1-a)).toNNReal (-(η*u))*o η (-(η*u)) := gk (gL _ _ _) (q η _).1
   rw[f6 (add_nonneg v6 v5)];have p5:fJ (a*(1-a)).toNNReal (η*u)*o η (η*u)<=pdf0 :=
    (f9 (gL _ _ _) (q η _).2).trans (K _)
   have p4:fJ (a*(1-a)).toNNReal (-(η*u))*o η (-(η*u)) <= pdf0 :=
    (f9 (gL _ _ _) (q η _).2).trans (K _)
   linarith
 · refine eM fun u=>Tendsto.const_mul _ ?_
   have Q:fk (fJ (a*(1-a)).toNNReal):=by unfold fJ gaussianPDFReal; fun_prop
   have h6:∀v:eC,Tendsto (fun η:eC =>
    fJ (a*(1-a)).toNNReal (v*η)*o η (v*η))
    (eO) (fE (pdf0*1)):=fun v =>
    (Q.continuousAt.tendsto.comp
     (by simpa using ((tendsto_id (x:=fE (0:eC))).mono_left l0).const_mul v)).mul (R v)
   simpa[two_mul,mul_comm u,neg_mul] using (h6 u).add (h6 (-u))
private lemma bM : Integrable (fun a:eC=>(√(2*π*(a*(1-a))))⁻¹) e5:=by
 have h1:fr (fun a:eC=>a^(-(1/2:eC))) (Ioo 0 (1/2)) volume :=
  (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1/2)
   (by norm_num:(-1:eC) < -(1/2))).1.mono_set Ioo_subset_Ioc_self
 have h2:fr (fun a:eC=>(1-a)^(-(1/2:eC))) (Ioo (1/2) 1) volume := (ng f5).mp
   ((((ng f5).mpr h1).comp_sub_left 1).congr (eM fun a=>by
     dsimp only; by_cases e:a∈Ioo (1/2:ℝ) 1
     · have h':1-a∈Ioo (0:eC) (1/2):=⟨by linarith[e.2],by linarith[e.1]⟩;rw[kZ h',kZ e]
     · have h':1-a ∉ Ioo (0:eC) (1/2):=fun h=>e ⟨by linarith[h.2],by linarith[h.1]⟩
       rw[l5 h',l5 e]))
 let n:eC->eC:=fun a=>√π⁻¹ * (if a<=1/2 then a else 1-a)^(-(1/2:eC))
 have q:Integrable n e5:=by
  have w:fr n (Ioo 0 (1/2)) volume:=IntegrableOn.congr_fun
   (h1.const_mul (√π⁻¹)) (fun a e=>by dsimp only[n]; rw[jN e.2.le]) f5
  have v:fr n (Ico (1/2) 1) volume:=(IntegrableOn.congr_fun
   (h2.const_mul (√π⁻¹)) (fun a e=>by dsimp only[n]; rw[l4 (lP e.1)])
   f5).congr_set_ae Ioo_ae_eq_Ico.symm
  simpa only[unitMeasure,IntegrableOn,Ioo_union_Ico_eq_Ioo
   (by norm_num:(0:eC)<1/2) (by norm_num:(1/2:eC)<=1)] using w.union v
 refine q.mono' ((ContinuousOn.inv₀ (by fun_prop) fun a e =>
                                         (eS (g5 jc (g5 e.1 (eN e.2)))).ne')
                                         |>.aestronglyMeasurable f5) ?_
 filter_upwards[gq f5] with a e
 rw[fZ,f6 (by positivity)];have o:∀u:eC,0<u->u<=2*(a*(1-a)) -> (√(2*π*(a*(1-a))))⁻¹ <=
   √π⁻¹*u^(-(1/2:eC)):=fun u hu p=>by
  rw[lZ hu.le,<-mf,<-nk u, <-i3 (eR io.le),<-nw,<-nk];exact ir (inv_anti₀ (g5 io hu)
   (by nlinarith[io]))
 by_cases p:a<=1/2
 · simpa only[n,jN p] using o a e.1 (by nlinarith[e.1])
 · simpa only[n,l4 p] using o (1-a) (eN e.2) (by nlinarith[e.2])
private lemma d6 {h : eC -> eC} (hh : gs h) : fb (fun x=>h x*(x*(1-x))^(-(3:eC)/2)) e5 /\
  ∫ x,iteratedDeriv 2 h x*√(2*x*(1-x)/π)∂e5 = -(1/(2*√(2*π))) * ∫ x,h x*(x*(1-x))^(-(3:eC)/2)∂e5:=by
 have O:fl 2 h:=hh.1;have u0:fk (deriv h):=O.continuous_deriv (by norm_num)
 have h8:fk (iteratedDeriv 2 h):=O.continuous_iteratedDeriv 2 kj
 obtain⟨p8,v8⟩:=iJ.exists_bound_of_continuousOn (s:=eE) u0.continuousOn;let B₁:eC:=max p8 0
 have u1:0<=B₁:=gB _ _;have h7:∀x∈eE,‖deriv h x‖<=B₁:=fun x e =>
  gO (v8 x e) (gv _ _)
 have N:fu h:=O.differentiable (by norm_num);have U:∀x∈eE,|h x|<=2*B₁*(x*(1-x)):=by
  intro x e;rcases ky x (1/2) with hx1 | hx2
  · have u6:=Convex.norm_image_sub_le_of_norm_deriv_le (s:=Icc 0 x) (fun y hy=>N.differentiableAt)
     (fun y hy=>h7 y ⟨hy.1,gO hy.2 e.2⟩) (convex_Icc 0 x)
     (left_mem_Icc.mpr e.1) (right_mem_Icc.mpr e.1)
    simp only[hh.2.1,jr,fZ,f6 e.1] at u6;have w7:1<=2*(1-x):=by linarith
    nlinarith[gk u1 e.1]
  · have u6:=Convex.norm_image_sub_le_of_norm_deriv_le (s:=Icc x 1) (fun y hy=>N.differentiableAt)
     (fun y hy=>h7 y ⟨gO e.1 hy.1,hy.2⟩) (convex_Icc x 1)
     (right_mem_Icc.mpr e.2) (left_mem_Icc.mpr e.2)
    simp only[hh.2.2,jr,fZ, show |x-1| = 1-x from by rw[nD,f6 (by linarith[e.2])]] at u6
    have w6:1<=2*x:=by linarith
    nlinarith[gk u1 (iw e.2)]
 have h6:fb (fun x=>(x*(1-x))^(-(1:eC)/2)) e5 := (bM.const_mul (√(2*π))).congr
   ((gq f5).mono fun x e=>by
    dsimp only;have q0:0<=x*(1-x):=gk e.1.le (iw e.2.le);rw[i3 jc.le,nw,<-ip,
     mul_inv_cancel₀ (eS jc).ne',iH,
     show -(1:eC)/2 = -((1:eC)/2) by ring,lZ q0,mf])
 have J:fb (fun x=>h x*(x*(1-x))^(-(3:eC)/2)) e5:=by
  have q9:ff (fun x=>h x*(x*(1-x))^(-(3:eC)/2)) (eF) :=
   O.continuous.continuousOn.mul (ContinuousOn.rpow_const (by fun_prop) fun x e =>
                                                               Or.inl (gW (g5 e.1 (eN e.2))))
  refine (h6.const_mul (2*B₁)).mono' (q9.aestronglyMeasurable f5) ?_
  filter_upwards[gq f5] with x e
  have p:0<x*(1-x):=g5 e.1 (eN e.2);rw[fZ,gK,gF (lI p _)]
  calc |h x| * (x*(1-x))^(-(3:eC)/2)
    _ <= (2*B₁*(x*(1-x)))*(x*(1-x))^(-(3:eC)/2) :=
       f4 (U x (fY e)) (by positivity)
    _ = 2*B₁*((x*(1-x))^(1:eC)*(x*(1-x))^(-(3:eC)/2)):=by rw[mD]; ring
    _ = 2*B₁*(x*(1-x))^(-(1:eC)/2):=by rw[<-lc p]; norm_num
 refine⟨J,?_⟩
 let w:eC->eC:=fun x=>√(x*(1-x))
 let Y:eC->eC:=fun x=>(1-2*x)/(2*√(x*(1-x)))
 let w2:eC->eC:=fun x=>-(1/4)*(x*(1-x))^(-(3:eC)/2)
 have R:∀x∈eF,fB w (Y x) x:=fun x e=>by
  have p:0<x*(1-x):=g5 e.1 (eN e.2);have hp:fB (fun t:eC=>t*(1-t)) (1-2*x) x:=by
   have:=(hasDerivAt_id' x).mul ((kH x (1:eC)).sub (hasDerivAt_id' x))
   exact this.congr_deriv (by simp only[Pi.sub_apply]; ring)
  exact hp.sqrt (gW p)
 have Z:∀x∈eF,fB Y (w2 x) x:=fun x e=>by
  have p:0<x*(1-x):=g5 e.1 (eN e.2);have u7:0<√(x*(1-x)):=eS p
  have p4:fB (fun t:eC=>1-2*t) (-2) x:=by
   have h1:fB (fun t:eC=>2*t) (2*1) x:=(hasDerivAt_id' x).const_mul 2
   exact ((kH x (1:eC)).sub h1).congr_deriv (by ring)
  have p5:fB (fun t:eC=>2*w t) (2*Y x) x:=(R x e).const_mul 2
  have hq:=p4.div p5 (gW (g5 two_pos u7));refine hq.congr_deriv ?_
  have v7:(x*(1-x))^(-(3:eC)/2) = (x*(1-x)*√(x*(1-x)))⁻¹:=by
   rw[show (-(3:eC)/2) = -((1:eC)+1/2) by ring,lZ (g3 p),
    lc p,mD,<-mf]
  simp only[w,Y,w2,v7];field_simp[gW u7,gW p];rw[hH (g3 p),mul_div_assoc,n6 (gW p)]; ring
 have u4:∀b:eC,0<b->b<1/4 -> ∫ x in b..(1-b),iteratedDeriv 2 h x*w x =
   (deriv h (1-b)*w (1-b)-deriv h b*w b) -
   (h (1-b)*Y (1-b)-h b*Y b) -
   (1/4)*∫ x in b..(1-b),h x*(x*(1-x))^(-(3:eC)/2):=by
  intro b w5 w4;have W:uIcc b (1-b)⊆eF:=by
   rw[lO (by linarith)];exact fun x e=>⟨by linarith[e.1],by linarith[e.2]⟩
  have q8:∀x∈uIcc b (1-b),fB (deriv h) (iteratedDeriv 2 h x) x:=fun x _=>by
   have hd:=((O.differentiable_iteratedDeriv 1 (by norm_num)) x).hasDerivAt
   rw[iteratedDeriv_succ,iteratedDeriv_one]; simpa[iteratedDeriv_one] using hd
  have p7:ff Y (uIcc b (1-b)) := (gd.sub (gd.mul j4)).div (gd.mul (j4.mul (gd.sub j4)).sqrt)
    fun x e=>gW (g5 two_pos (eS (g5 (W e).1 (eN (W e).2))))
  have p6:ff w2 (uIcc b (1-b)) := gd.mul ((j4.mul (gd.sub j4)).rpow_const
     fun x e=>Or.inl (gW (g5 (W e).1 (eN (W e).2))))
  have v4:=ib (u:=w) (v:=deriv h) (u':=Y) (v':=iteratedDeriv 2 h) (fun x e=>R x (W e)) q8
   (p7.intervalIntegrable) (h8.intervalIntegrable _ _)
  have v3:=ib (u:=Y) (v:=h) (u':=w2) (v':=deriv h) (fun x e=>Z x (W e))
   (fun x _=>N.differentiableAt.hasDerivAt)
   (p6.intervalIntegrable) (u0.intervalIntegrable _ _)
  have v1:∫ x in b..(1-b),iteratedDeriv 2 h x*w x = ∫ x in b..(1-b),w x*iteratedDeriv 2 h x :=
   gM fun x _=>iy _ _
  have v0:∫ x in b..(1-b),Y x*deriv h x = (h (1-b)*Y (1-b)-h b*Y b) +
   (1/4)*∫ x in b..(1-b),h x*(x*(1-x))^(-(3:eC)/2):=by
   rw[v3];have u9:∫ x in b..(1-b),w2 x*h x = -(1/4)*∫ x in b..(1-b),h x*(x*(1-x))^(-(3:eC)/2):=by
    rw[<-hO];exact gM fun x _=>by dsimp only[w2]; ring
   rw[u9]; ring
  rw[v1,v4,v0]; ring
 let b:ℕ->eC:=fun n=>1/((n:eC)+5)
 have o:∀n,0<b n:=fun n=>by dsimp only[b]; positivity
 have E:∀n,b n<1/4:=fun n=>by
  dsimp only[b]; rw[div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
 have q:Tendsto b fi (fE 0):=by
  have h1:Tendsto (fun n:ℕ=>((n:eC)+5)⁻¹) fi (fE 0) :=
   nx.comp (tendsto_natCast_atTop_atTop.atTop_add gA)
  simpa[b,one_div] using h1
 have T:∀g:eC->eC,fb g e5 -> Tendsto (fun n=>∫ x in b n..(1-b n),g x) fi (fE (∫ x,g x∂e5)) :=
  fun g hg=>by
   have p3:∀n,∫ x in b n..(1-b n),g x = ∫ x,(Ioc (b n) (1-b n)).indicator g x∂e5:=fun n=>by
    have hs:Ioc (b n) (1-b n)⊆eF:=fun x e =>
     ⟨(o n).trans e.1,e.2.trans_lt (by linarith[o n])⟩
    rw[gr (by linarith[E n]),
     iG jm,jx jm,
     ji hs]
   simp_rw[p3];refine gw (fun x=>|g x|) (fun _=>hg.aestronglyMeasurable.indicator jm) hg.abs
    (fun n=>eM fun x=>by
     by_cases e:x∈Ioc (b n) (1-b n)<;>simp[e]) ?_
   filter_upwards[gq f5] with x e
   refine gA.congr' ?_
   filter_upwards[q.eventually (k9 (lu e.1 (eN e.2)))] with n hn
   have hm:x∈Ioc (b n) (1-b n):=⟨(lt_min_iff.mp hn).1,by linarith[(lt_min_iff.mp hn).2]⟩
   exact (iu hm g).symm
 have u3:=T (fun x=>iteratedDeriv 2 h x*w x) ((aa
  (h8.continuousOn.mul (by unfold w; fun_prop))).integrable one_le_two)
 have Q:=T _ J;have K:∀f:ℕ->eC,(∀n,f n∈eF) -> Tendsto (fun n=>w (f n)) fi (fE 0) ->
  Tendsto (fun n=>deriv h (f n)*w (f n)) fi (fE 0) /\
  Tendsto (fun n=>h (f n)*Y (f n)) fi (fE 0):=by
  intro f hf p9;refine⟨?_,?_⟩
  · have v9:Tendsto (fun n=>B₁*w (f n)) fi (fE 0):=by
     have:=p9.const_mul B₁; rwa[jh] at this
    refine ol (fun n => ?_) v9
    rw[fZ,gK,f6 (eP _)];have q7:|deriv h (f n)|<=B₁:=by simpa only[fZ] using h7 (f n) (fY (hf n))
    exact f4 q7 (eP _)
  · have v9:Tendsto (fun n=>B₁*w (f n)) fi (fE 0):=by
     have:=p9.const_mul B₁; rwa[jh] at this
    refine ol (fun n => ?_) v9
    have u8:=hf n;have p:0<f n*(1-f n):=g5 u8.1 (eN u8.2);have u7:0<√(f n*(1-f n)):=eS p;rw[fZ,gK]
    have w0:|1-2*f n|<=1:=eU ⟨by linarith[u8.2],by linarith[u8.1]⟩
    have p2:|Y (f n)|<=1/(2*√(f n*(1-f n))):=by
     dsimp only[Y];have v2:0<2*√(f n*(1-f n)):=g5 two_pos u7;rw[abs_div,gF v2];exact kL w0 (g3 v2)
    calc |h (f n)| * |Y (f n)|
      _ <= (2*B₁*(f n*(1-f n)))*(1/(2*√(f n*(1-f n)))) :=
         g8 (U (f n) (fY u8)) p2 (go _)
          (by positivity)
      _ = B₁*w (f n):=by
         dsimp only[w]
         field_simp[gW u7]
         rw[hH (g3 p)]; ring
 have X:fk w:=by unfold w; fun_prop
 have p1:Tendsto (fun n=>w (b n)) fi (fE 0):=by
  have h0:=(X.tendsto 0).comp q;have q5:w 0=0:=by simp[w]
  rwa[q5] at h0
 have v6:Tendsto (fun n=>w (1-b n)) fi (fE 0):=by
  have q3:Tendsto (fun n=>1-b n) fi (fE (1-0)):=gA.sub q;rw[jr] at q3;have h1:=(X.tendsto 1).comp q3
  have q4:w 1=0:=by simp[w]
  rwa[q4] at h1
 have q2:=K b (fun n=>⟨o n,by linarith[E n]⟩) p1;have q1:=K (fun n=>1-b n)
  (fun n=>⟨by linarith[E n],by linarith[o n]⟩) v6
 have u2:Tendsto (fun n=>∫ x in b n..(1-b n),iteratedDeriv 2 h x*w x) fi
  (fE (-(1/4)*∫ x,h x*(x*(1-x))^(-(3:eC)/2)∂e5)):=by
  simp_rw[fun n=>u4 (b n) (o n) (E n)]
  have:=((q1.1.sub q2.1).sub (q1.2.sub q2.2)).sub (Q.const_mul (1/4));simpa[neg_mul] using this
 have v5:∫ x,iteratedDeriv 2 h x*w x∂e5 = -(1/4)*∫ x,h x*(x*(1-x))^(-(3:eC)/2)∂e5 := ie u3 u2
 have u5:∫ x,iteratedDeriv 2 h x*√(2*x*(1-x)/π)∂e5 = √(2/π)*∫ x,iteratedDeriv 2 h x*w x∂e5:=by
  rw[<-gh];refine gb ?_
  filter_upwards[gq f5] with x e
  have q0:0<=x*(1-x):=gk (g3 e.1) (by linarith[e.2]);have q6:√(2*x*(1-x)/π)=√(2/π)*w x:=by
   dsimp only[w];rw[<-i3 (by positivity:(0:eC)<=2/π)];congr 1; ring
  rw[q6]; ring
 rw[u5,v5,<-ip];congr 1;rw[lz (by norm_num:(0:eC)<=2),
  i3 (by norm_num:(0:eC)<=2)]
 have h2:0<√2:=eS (by norm_num);have hp:0<√π:=eS io;field_simp[gW h2,gW hp]
 rw[hH (by norm_num:(0:eC)<=2)];ring
private lemma au {α : Type*} [MeasurableSpace α] {μ : fI α}
 [IsFiniteMeasure μ] {f : α -> eC} (hf : fa f μ) (C : eC)
 (b : ∀ᵐ x ∂μ, |f x| ≤ C) : fb f μ :=
 (f7 C).mono' hf (b.mono fun x hx=>by rwa[fZ])
private lemma cL : fk (eX) := (gl (n:=2)).continuous_deriv (by norm_num)
private lemma ci {e : Type*} (T : Finset e) (g : e -> eC) : 0<=∏ b∈T,e4 (g b)/\∏ b∈T,e4 (g b)<=1 :=
 ⟨g7 fun _ _=>f1 _, ii (fun _ _=>f1 _) fun _ _=>gi _⟩
private lemma b4 {Y : Type*} [MeasurableSpace Y]
 {P : fI Y} [IsProbabilityMeasure P] {R : Y -> eC -> eC}
 {W : gf -> eC} {h : eC -> eC} {S : Finset eC} {η : eC}
 (K : ∀ e, ff (R e) (eE)) (X : fe (fun e => fW (R e)))
 (T : fk W) (U : ∀ z, |W z| ≤ 1)
 (hh : gs h) (o : ∀ a ∈ S, a ∈ eF) :
 Tendsto (fun n:eC=>∫ e,W (fW (R e)) * eZ (gD S η n) (fW (R e)) (fW h)∂P) (eO)
  (fE (∑ a∈S,h a*(η⁻¹*∫ e,W (fW (R e)) * eX (R e a/η) * ∏ b∈S.erase a,e4 (R e b/η)∂P))):=by
 obtain⟨C₁,N,p⟩:=ax;have E:=cL;have w:∀n b:eC,fe (fun z:gf=>eY (fW (f8 b n)) z/η) :=
  fun _ _=>((fN.inner fO).div_const η).measurable
 have q:∀n a:eC,fe (fun e=>W (fW (R e)) * eX (eY (fW (f8 a n)) (fW (R e))/η) * ∏ b∈S.erase a,e4
   (eY (fW (f8 b n)) (fW (R e))/η)):=fun n a =>
  (((T.measurable.mul (E.measurable.comp (w n a))).mul (iE _ fun b _ =>
    fL.measurable.comp (w n b))).comp X)
 have v:∀n a e,|W (fW (R e)) * eX (eY (fW (f8 a n)) (fW (R e))/η) * ∏ b∈S.erase a,e4
   (eY (fW (f8 b n)) (fW (R e))/η)|<=C₁:=fun n a e=>by
  obtain⟨Q,O⟩:=ci (S.erase a) fun b=>eY (fW (f8 b n)) (fW (R e))/η
  rw[gK,gK,f6 Q];exact (f9 (by positivity) O).trans ((gu (go _) (U _)).trans (p _))
 refine (kt S fun a J =>
  (aN (o a J) hh.1.continuous.continuousOn).mul ((gP (fun _=>C₁)
    (eM fun n=>(q n a).aestronglyMeasurable)
    (eM fun n=>eM fun e =>
     (fZ _).trans_le (v n a e)) (f7 C₁)
    (eM fun e=>(gA.mul ((E.tendsto _).comp ((aN (o a J) (K e)).div_const η))).mul
     (tendsto_finsetProd _ fun b hb=>(fL.tendsto _).comp ((aN (o b (iY hb))
       (K e)).div_const η)))).const_mul η⁻¹)).congr fun n=>by
  have Z:∀a∈S,fb (fun e =>
   eY (fW (f8 a n)) (fW h)*(η⁻¹*(W (fW (R e)) * eX (eY (fW (f8 a n)) (fW (R e))/η) *
    ∏ b∈S.erase a,e4 (eY (fW (f8 b n)) (fW (R e))/η)))) P:=fun a _ =>
   ((au (q n a).aestronglyMeasurable C₁ (eM (v n a))).const_mul η⁻¹).const_mul _
  simp_rw[<-gh]; rw[<-iZ S Z];exact gb (eM fun e=>by
   dsimp only; unfold eZ; rw[cg,gN];exact ga rfl fun a _=>by ring)
private lemma b0 {O : Type*} [MeasurableSpace O]
 {P : fI O} [IsProbabilityMeasure P] {μ : fI gf} {R : O -> eC -> eC}
 {h : eC -> eC} {S : Finset eC} {η : eC}
 (J : ∀ e, ff (R e) (eE))
 (p : fe (fun e => fW (R e)))
 (n : μ = P.map (fun e => fW (R e)))
 (v : fb (fun z : gf => ‖z‖) μ)
 (hh : gs h) (o : ∀ a ∈ S, a ∈ eF) (_hη : 0 < η) :
 Tendsto (fun q:eC=>ik μ h (gD S η q)) (eO) (fE ((∑ a∈S,η⁻¹*h a*∫ e,eX (R e a/η) *
   ∏ b∈S.erase a,e4 (R e b/η)∂P) +
   ∫ e,(∏ a∈S,e4 (R e a/η)) * eY (fW (e0 h)) (fW (R e))∂P)):=by
 let D_max:eC:=‖fW (e0 h)‖;have w:=b4 (P:=P) (W:=fun _=>1) (η:=η) J p fN (fun _=>by norm_num) hh o
 simp only[iH] at w;rw[show (∑ a∈S,η⁻¹*h a*∫ e,eX (R e a/η) * ∏ b∈S.erase a,e4 (R e b/η)∂P) =
  ∑ a∈S,h a*(η⁻¹*∫ e,eX (R e a/η) * ∏ b∈S.erase a,e4 (R e b/η)∂P) from
  ga rfl fun _ _=>by ring]
 refine (w.add ?_).congr fun q=>by
  have E:=ao (zZ (aF S η q));unfold ik ibpfBoundary; rw[n,integral_map (f:=fun z =>
   eZ (gD S η q) z (fW h)) p.aemeasurable
   ((apply eC eC (fW h)).continuous.comp E.2.1).aestronglyMeasurable,
   gz (f:=fun z=>gD S η q z * eY (fW (e0 h)) z) p.aemeasurable
    (E.1.continuous.mul (fN.inner fO)).aestronglyMeasurable]
 · have K:fb (fun e=>D_max*‖fW (R e)‖) P := ((hD jF.aestronglyMeasurable p.aemeasurable).mp
     (n ▸ v)).const_mul D_max
   exact gP (F:=fun q e=>gD S η q (fW (R e)) * eY (fW (e0 h)) (fW (R e))) (fun e=>D_max*‖fW (R e)‖)
    (eM fun q=>((((ao (zZ (aF S η q))).1.continuous).mul
     (fN.inner fO)).measurable.comp p).aestronglyMeasurable)
    (eM fun q=>eM fun e=>by
     have Q:=aY S η q (fW (R e));rw[fZ,gK,f6 Q.1];exact (gu (go _) Q.2).trans (iD _ _))
    K
    (eM fun e=>(tendsto_finsetProd S fun a N =>
     (fL.tendsto _).comp ((aN (o a N) (J e)).div_const η)).mul gA)

/-- Exact `N`-point boundary-limit formula (Theorem 2): for the reflected Brownian bridge law
`μ^{|β|}`, every test direction `h ∈ D_0^2[0, 1]`, and every finite probe set `S ⊂ (0, 1)`, the
smooth `[0, 1]`-valued cylinder probes `F_{S, η, δ} = multipointProbe S η δ ∈ FC_b^∞(L^2(0, 1))`
satisfy
`lim_{η ↓ 0} lim_{δ ↓ 0} Λ_h(F_{S, η, δ}) = sqrt(2 / π) * ∑_{a ∈ S} h(a) / sqrt(a (1 - a))`
`  + ∫_0^1 h''(x) sqrt(2 x (1 - x) / π) dx`,
together with the exact singular integration-by-parts representation of the bulk drift term. -/
theorem exact_multipoint_ibpf_limit {μ : Measure L2Unit} (hμ : IsReflectedBrownianBridgeLaw μ)
    {h : ℝ → ℝ} (hh : IsDirichletDomainC2 h) (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Ioo 0 1) :
    (∀ η δ : ℝ, IsCylinderFCbSmooth (multipointProbe S η δ) ∧
      ∀ z : L2Unit, 0 ≤ multipointProbe S η δ z ∧ multipointProbe S η δ z ≤ 1) ∧
    (∃ L : ℝ → ℝ,
      (∀ η : ℝ, 0 < η →
        Tendsto (fun δ : ℝ => ibpfBoundary μ h (multipointProbe S η δ)) (𝓝[>] 0) (𝓝 (L η))) ∧
      Tendsto L (𝓝[>] 0)
        (𝓝 (Real.sqrt (2 / Real.pi) * (∑ a ∈ S, h a / Real.sqrt (a * (1 - a))) +
          ∫ x, iteratedDeriv 2 h x * Real.sqrt (2 * x * (1 - x) / Real.pi) ∂unitMeasure))) ∧
    Integrable (fun x => h x * (x * (1 - x)) ^ (-(3 : ℝ) / 2)) unitMeasure ∧
    ibpfBoundary μ h (fun _ => 1) =
      ∫ x, iteratedDeriv 2 h x * Real.sqrt (2 * x * (1 - x) / Real.pi) ∂unitMeasure ∧
    ∫ x, iteratedDeriv 2 h x * Real.sqrt (2 * x * (1 - x) / Real.pi) ∂unitMeasure =
      -(1 / (2 * Real.sqrt (2 * Real.pi))) *
        ∫ x, h x * (x * (1 - x)) ^ (-(3 : ℝ) / 2) ∂unitMeasure := by
 classical
 refine⟨fun η δ=>⟨aF S η δ,aY S η δ⟩, ?_⟩
 obtain⟨Ω,v0,P,β,n,rfl⟩:=hμ;let _:MeasurableSpace Ω:=v0;have:fF P:=n.1
 let Z:Ω->L2Unit:=fun e=>fW (fun x=>|β e x|)
 have X:fe Z:=ah (fun e=>(n.2.1 e).1.abs) fun t ht=>mAbs (n.2.2.1 t ht)
 have o:fk (e0 h):=hh.1.continuous_iteratedDeriv 2 kj;have Y:fj (e0 h) := aa o.continuousOn
 have q:ik (P.map Z) h (fun _=>1) = ∫ x,e0 h x*√(2*x*(1-x)/π)∂e5:=by
  unfold ik ibpfBoundary;have W:∀z:gf,eZ (fun _:gf=>(1:eC)) z (fW h)=0 :=
   fun z=>by unfold eZ; rw[(hasFDerivAt_const (1:eC) z).fderiv]; rfl
  simp_rw[W,integral_zero,lU,iH];have v4:fk (fun z:gf=>eY (fW (e0 h)) z) := fN.inner fO
  rw[gz X.aemeasurable v4.aestronglyMeasurable];have J:∀e,eY (fW (e0 h)) (Z e) =
   ∫ x,e0 h x * |β e x|∂e5:=fun e =>
   aq Y (aa (n.2.1 e).1.abs)
  simp_rw[J];obtain⟨u7,u1⟩:=iJ.exists_bound_of_continuousOn (s:=eE) o.continuousOn
  let B₂:eC:=max u7 0;let K:Ω × eC->eC:=fun p =>
   if p.2∈eF then e0 h p.2 * |β p.1 p.2| else 0
  have u9:fe K:=by
   have v3:=aX (fun e=>(n.2.1 e).1) n.2.2.1;have v5:K=fun p=>if p.2∈eF then
    e0 h p.2 * |if p.2∈eF then β p.1 p.2 else 0| else 0:=by
    ext p; dsimp only[K]; by_cases hp:p.2∈Ioo (0:ℝ) 1<;>simp[hp]
   rw[v5];exact Measurable.ite (measurableSet_Ioo.preimage i8)
    ((o.measurable.comp i8).mul (mAbs v3)) fM
  have u0:fb K (P.prod e5):=by
   refine⟨u9.aestronglyMeasurable,?_⟩
   rw[hasFiniteIntegral_iff_norm,lintegral_prod_symm _ u9.norm.ennreal_ofReal.aemeasurable]
   have v2:∀x∈eF, ∫⁻ e,ofReal ‖K (e,x)‖∂P<=ofReal B₂:=by
    intro x E;have h7:=b2 n (fY E);have u8:=n.2.2.1 x (fY E)
    have u2:0<=x*(1-x):=gk (g3 E.1) (by linarith[E.2]);have R:∫ e,|β e x|∂P<=1:=by
     rw[<-gz u8.aemeasurable (by fun_prop),h7, cz _ u2];have h1:2*(x*(1-x))/π<=1:=by
      rw[jd io];nlinarith[m9,E.1,E.2]
     exact Real.sqrt_le_one.mpr (by simpa[mul_assoc] using h1)
    have O:fb (fun e=>|β e x|) P:=by
     have h6:fb (fun y:eC=>|y|) (fy (x*(1-x)).toNNReal) := ((memLp_id_gaussianReal' (μ:=(0:eC))
       (v:=(x*(1-x)).toNNReal) 1 (by norm_num)).integrable kj).norm
     rw[<-h7] at h6;exact (hD (by fun_prop) u8.aemeasurable).mp h6
    calc ∫⁻ e,ofReal ‖K (e,x)‖∂P
      _ <= ∫⁻ e,ofReal (B₂ * |β e x|)∂P:=by
         refine lintegral_mono fun e=>iz ?_
         simp only[K,jN E,fZ,gK,abs_abs]
         exact f4
          (le_trans (by simpa[Real.norm_eq_abs] using u1 x (fY E))
                         (gv _ _)) (go _)
      _ = ofReal (B₂*∫ e,|β e x|∂P):=by
         rw[<-gY (O.const_mul B₂)
          (eM fun _=>gk (gB _ _) (go _)),
          gh]
      _<=ofReal B₂ :=
         iz (f9 (gB _ _) R)
   calc ∫⁻ x,(∫⁻ e,ofReal ‖K (e,x)‖∂P)∂e5
     _ <= ∫⁻ _,ofReal B₂∂e5:=by
        refine om ?_
        filter_upwards[gq f5] with x E using v2 x E
     _ = ofReal B₂:=by simp
     _ < ⊤:=kO
  have T:(∫ e,(∫ x,e0 h x * |β e x|∂e5)∂P) = ∫ e,(∫ x,K (e,x)∂e5)∂P:=by
   refine gb (eM fun e=>gb ?_)
   filter_upwards[gq f5] with x E
   dsimp only[K]; rw[jN E]
  rw[T,integral_integral_swap u0];refine gb ?_
  filter_upwards[gq f5] with x E
  simp only[K,jN E];rw[gh,<-gz (n.2.2.1 x (fY E)).aemeasurable (by fun_prop),b2 n (fY E),
   cz _ (gk (g3 E.1) (by linarith[E.2]))]
  congr 2; ring
 let L:eC->eC:=fun η =>
  (∑ a∈S,η⁻¹*h a*∫ e,eX (|β e a| / η) * ∏ b∈S.erase a,e4 (|β e b| / η)∂P) +
  ∫ e,(∏ a∈S,e4 (|β e a| / η)) * eY (fW (e0 h)) (Z e)∂P
 have U:=d6 hh;refine⟨⟨L,?_,?_⟩,U.1,q,U.2⟩
 · intro η Q;have u4:fb (fun z:gf=>‖z‖) (P.map Z) := (hD jF.aestronglyMeasurable X.aemeasurable).mpr
     ((bE n).congr (eM fun e=>(bq (n.2.1 e).1).symm))
   exact b0 (fun e=>(n.2.1 e).1.abs) X rfl u4 hh (fun a ha=>hS ha) Q
 · refine Tendsto.add ?_ ?_
   · rw[gN];refine kt S fun a w => ?_
     have h8:=(bX n S hS w).const_mul (h a);have u3:h a*(√(2/π)/√(a*(1-a))) =
      √(2/π)*(h a/√(a*(1-a))):=by ring
     rw[<-u3];exact h8.congr fun η=>by ring
   · rw[<-q];have u6:ik (P.map Z) h (fun _=>1) = ∫ e,eY (fW (e0 h)) (Z e)∂P:=by
      unfold ik ibpfBoundary;have W:∀z:gf,eZ (fun _:gf=>(1:eC)) z (fW h)=0 := fun _=>by simp[eZ]
      simp_rw[W,integral_zero,lU,iH];exact gz X.aemeasurable
       ((fN.inner fO).measurable.aestronglyMeasurable)
     rw[u6];have h0:∀ᵐ e∂P,∀a∈S,β e a≠0 := (eventually_all_finset S).mpr fun a w=>dF n (hS w)
     refine gP (fun e=>‖fW (e0 h)‖*‖fW (β e)‖) ?_ ?_
      ((bE n).const_mul _) ?_
     · filter_upwards with η
       have h6:fe (fun e=>∏ a∈S,e4 (|β e a| / η)) := iE _ fun a w =>
         fL.measurable.comp ((mAbs (n.2.2.1 a (fY (hS w)))).div_const η)
       have v1:fe (fun e=>eY (fW (e0 h)) (Z e)) := ((fN.inner fO).measurable.comp X)
       exact (h6.mul v1).aestronglyMeasurable
     · filter_upwards with η
       refine eM fun e => ?_
       rw[fZ,gK, f6 (g7 fun _ _=>f1 _)];exact (gu (go _) (ii (fun _ _=>f1 _) (fun _ _=>gi _))).trans
        ((iD (fW (e0 h)) (Z e)).trans_eq (kF (‖fW (e0 h)‖ * ·) (bq (n.2.1 e).1)))
     · filter_upwards[h0] with e hω
       refine gA.congr' ?_
       have u5:∀a∈S,∀ᶠ η:eC in eO,1<=|β e a| / η:=fun a w=>by
        filter_upwards[Ioo_mem_nhdsGT (l9 (hω a w))] with η Q
        exact (lf Q.1).mpr (g3 Q.2)
       filter_upwards[(eventually_all_finset S).mpr u5] with η Q
       rw[m4 fun a w=>hQ (Q a w), iH]
/-! ### Theorems 3 & 4: Two-Sided Unboundedness and Universal Vector-fI Non-Representability -/
private lemma bn {h : eC -> eC} (v : ff h (eE)) (W : h 0 = 0) (h1 : h 1 = 0) (E : ¬ EqOn h 0 (eE)) :
 ∃(c d δ₀:eC),0<c/\c<d/\d<1/\0<δ₀ /\ ((∀x∈Icc c d,δ₀<=h x)\/(∀x∈Icc c d,h x<=-δ₀)):=by
 have J:∃b∈eF,h b≠0:=by
  by_contra hall
  push Not at hall;apply E
  intro x q;rcases jG q.1 with rfl | hx0
  · exact W
  · rcases jG q.2 with rfl | hx1
    · exact h1
    · exact hall x ⟨hx0,hx1⟩
 obtain⟨b,e,n⟩:=J;let δ₀:eC:=|h b| / 2;have p:0<δ₀:=i0 (l9 n);obtain⟨r,T,w⟩:=ma (v b (fY e)) δ₀ p
 let ρ:eC:=min (r/2) (min (b/2) ((1-b)/2))
 have U:0<ρ:=lu (i0 T) (lu (by linarith[e.1]) (by linarith[e.2]));have R:ρ<r:=gI (iP _ _) (j1 T)
 have O:0<b-ρ:=by have:ρ<=b/2:=gO (ia _ _) (iP _ _);linarith[e.1]
 have K:b+ρ<1:=by have:ρ<=(1-b)/2:=gO (ia _ _) (ia _ _);linarith[e.2]
 refine⟨b-ρ,b+ρ,δ₀,O,by linarith,K,p,?_⟩
 rcases ke n with hneg | hpos
 · refine Or.inr fun x q => ?_
   have o:dist x b<r:=by rw[gJ,mU]; exact⟨by linarith[q.1],by linarith[q.2]⟩
   have Q:=w ⟨by linarith[q.1],by linarith[q.2]⟩ o;rw[gJ,mU] at Q
   have N:δ₀ = -h b/2:=by dsimp only[δ₀]; rw[kC hneg]
   linarith
 · refine Or.inl fun x q => ?_
   have o:dist x b<r:=by rw[gJ,mU]; exact⟨by linarith[q.1],by linarith[q.2]⟩
   have Q:=w ⟨by linarith[q.1],by linarith[q.2]⟩ o;rw[gJ,mU] at Q
   have N:δ₀=h b/2:=by dsimp only[δ₀]; rw[gF hpos]
   linarith
private noncomputable def ce (c d : eC) (N : ℕ) : Finset eC :=
 (e8 N).image (fun k:ℕ=>c+((k:eC)+1)/((N:eC)+2)*(d-c))
private lemma cu {c d : eC} (U : 0 < c) (Q : c < d) (T : d < 1) (N : ℕ) : (ce c d N).card=N /\
  (ce c d N:Set eC)⊆Icc c d /\
  (ce c d N:Set eC)⊆eF:=by
 have e:(0:eC)<(N:eC)+2:=by positivity
 have b:0<d-c:=eN Q;have v:fV (fun k:ℕ=>c+((k:eC)+1)/((N:eC)+2)*(d-c)):=by
  intro o n O;have h1:((o:eC)+1)/((N:eC)+2)=((n:eC)+1)/((N:eC)+2) :=
   mul_right_cancel₀ (gW b) (add_left_cancel O)
  have h2:(o:eC)=(n:eC):=by have:=(div_eq_div_iff (gW e) (gW e)).mp h1;nlinarith
  exact Nat.cast_injective h2
 have q:(ce c d N).card=N:=by rw[ce,mw _ v,k6]
 have p:(ce c d N:Set eC)⊆Icc c d:=by
  intro x w;simp only[ce,Finset.coe_image,Finset.coe_range,mem_image,mem_Iio] at w
  obtain⟨k,R,rfl⟩:=w;have K:(k:eC)+1<(N:eC)+2:=by
   have:(k:eC)<(N:eC):=nK R;linarith
  have J:0<((k:eC)+1)/((N:eC)+2):=by positivity
  have E:((k:eC)+1)/((N:eC)+2)<1:=(div_lt_one e).mpr K;exact⟨by nlinarith,by nlinarith⟩
 exact⟨q,p,p.trans fun x w=>⟨gj U w.1,gI w.2 T⟩⟩
private lemma cS {μ : fI gf} [IsProbabilityMeasure μ]
 (J : fb (fun z : gf => ‖z‖) μ) {h : eC -> eC} (hh : gs h)
 (u4 : ¬ EqOn h 0 (eE))
 (p : ∀ (h' : eC -> eC), gs h' →
  (∃ c d b : eC, 0 < c ∧ c < d ∧ d < 1 ∧ 0 < b ∧ ∀ x ∈ Icc c d, b ≤ h' x) →
  ∀ K : eC, ∃ F : gf -> eC, iK F ∧ (∀ z, 0 ≤ F z ∧ F z ≤ 1) ∧ K < ik μ h' F) (M : eC) :
 (∃Fpos:gf->eC,iK Fpos/\(∀z,0<=Fpos z/\Fpos z<=1) /\ M < ik μ h Fpos) /\
 (∃Fneg:gf->eC,iK Fneg/\(∀z,0<=Fneg z/\Fneg z<=1) /\ ik μ h Fneg < -M):=by
 let D:eC:=ik μ h (fun _=>1);have q:∀F,iK F -> ik μ h (fun z=>1-F z)=D-ik μ h F:=fun F hFs=>by
  have U:=ao (zZ hFs);obtain⟨h8,T⟩:=U.2.2.1
  have u7:∀z,eZ (fun w=>1-F w) z (fW h) = -eZ F z (fW h) := fun z=>by
    have u1:=((hasFDerivAt_const (1:eC) z).sub (U.1 z).hasFDerivAt).fderiv;rw[mx] at u1
    change eZ ((fun _:gf=>(1:eC))-F) z (fW h) = _;unfold eZ;rw[u1]; rfl
  have u5:fb (fun z=>F z*eY (fW (e0 h)) z) μ := (J.const_mul (max h8 0*‖fW (e0 h)‖)).mono'
    (U.1.continuous.mul (fN.inner fO)).aestronglyMeasurable
    (eM fun z=>by rw[fZ,gK,ip];exact g8 ((T z).trans (gv _ _)) (iD _ _) (go _) (gB _ _))
  have u6:fb (fun z=>eY (fW (e0 h)) z) μ := (J.const_mul ‖fW (e0 h)‖).mono'
    (fN.inner fO).aestronglyMeasurable
    (eM fun z=>fZ _ ▸ iD _ _)
  dsimp only[D]; unfold ik ibpfBoundary;simp_rw[u7,show ∀z:gf,eZ (fun _:gf=>(1:eC)) z (fW h)=0
   from fun _=>by simp[eZ],integral_zero,zero_add,integral_neg,sub_mul,one_mul,
   j0 u6 u5]
  ring
 have O:∀(F:gf->eC),iK F->iK (fun z=>1-F z) := fun _ ⟨k,g,ℓ,⟨hgc,hmd⟩,hFg⟩ =>
   ⟨k,fun y=>1-g y,ℓ,⟨iX.sub hgc,fun r=>by
    rcases eq_or_ne r 0 with rfl | hr
    · obtain⟨M₀,R⟩:=hmd 0;refine⟨1+M₀,fun y => ?_⟩
      have h0:‖g y‖<=M₀:=by
       simpa only[iteratedFDeriv_zero_eq_comp,Function.comp_apply,
        LinearIsometryEquiv.norm_map] using R y
      rw[iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.norm_map]
      exact (norm_sub_le (1:eC) (g y)).trans (by rw[norm_one]; linarith)
    · obtain⟨Mr,u8⟩:=hmd r;refine⟨Mr,fun y => ?_⟩
      change ‖iteratedFDeriv ℝ r ((fun _:Fin k->eC=>(1:eC))-g) y‖<=Mr
      rw[iteratedFDeriv_sub_apply (contDiff_const.contDiffAt (x:=y)) (hgc.contDiffAt.of_le (jA oj)),
       iteratedFDeriv_const_of_ne hr,Pi.zero_apply,mx,norm_neg]
      exact u8 y⟩,fun z=>by simp only[hFg z]⟩
 obtain⟨c,d,b,hc,E,hd,e,Q⟩ := bn hh.1.continuous.continuousOn hh.2.1 hh.2.2 u4
 have v:∀F,ik μ (fun x=>-h x) F = -ik μ h F:=fun F=>by
  have h1:fW (fun x=>-h x) = -fW h:=by
   simpa only[nW,neg_one_smul] using ay (-1:eC) (aa hh.1.continuous.continuousOn)
  have h2:fW (e0 fun x=>-h x) = -fW (e0 h):=by
   have ht:(e0 fun x=>-h x)=fun x=>-e0 h x :=
    funext fun _=>by simpa only[nW] using iteratedDeriv_const_mul (-1:eC) hh.1.contDiffAt
   rw[ht]; simpa only[nW,neg_one_smul] using
    ay (-1:eC) (aa ((hh.1.continuous_iteratedDeriv 2 (by norm_num))).continuousOn)
  unfold ik ibpfBoundary;simp_rw[h1,h2,map_neg,inner_neg_left,mul_neg,lQ]; ring
 rcases Q with hpos | hneg
 · obtain⟨Fp,W,Y,X⟩:=p h hh ⟨c,d,b,hc,E,hd,e,hpos⟩ M
   obtain⟨Fq,n,o,N⟩:=p h hh ⟨c,d,b,hc,E,hd,e,hpos⟩ (D+M);exact⟨⟨Fp,W,Y,X⟩,⟨fun z=>1-Fq z,O Fq n,
    fun z=>⟨by linarith[(o z).2],by linarith[(o z).1]⟩,by rw[q Fq n]; linarith⟩⟩
 · have u0:gs (fun x=>-h x) := ⟨hh.1.neg,by simp[hh.2.1],by simp[hh.2.2]⟩
   have hp':∀x∈Icc c d,b<=-h x:=fun x hx=>by linarith[hneg x hx]
   obtain⟨Fn,Z,h7,h6⟩:=p _ u0 ⟨c,d,b,hc,E,hd,e,hp'⟩ M
   obtain⟨Fq,n,o,N⟩:=p _ u0 ⟨c,d,b,hc,E,hd,e,hp'⟩ (M-D);rw[v] at h6 N;exact⟨⟨fun z=>1-Fq z,O Fq n,
    fun z=>⟨by linarith[(o z).2],by linarith[(o z).1]⟩,by rw[q Fq n]; linarith⟩,
    ⟨Fn,Z,h7,by linarith⟩⟩

/-- Two-sided unboundedness of the Grothaus-Vosshall boundary functional (Theorem 3a): for every
`h ∈ D_0^2[0, 1]` not identically zero on `[0, 1]` and every `M : ℝ`, there exist smooth cylinder
functionals `F₊, F₋ ∈ FC_b^∞(L^2(0, 1))` with `0 ≤ F₊ ≤ 1` and `0 ≤ F₋ ≤ 1` everywhere such that
`Λ_h(F₊) > M` and `Λ_h(F₋) < -M`. -/
theorem ibpfBoundary_two_sided_unbounded {μ : Measure L2Unit}
    (hμ : IsReflectedBrownianBridgeLaw μ) {h : ℝ → ℝ} (hh : IsDirichletDomainC2 h)
    (hne : ¬ EqOn h 0 (Icc 0 1)) (M : ℝ) :
    ∃ Fpos Fneg : L2Unit → ℝ,
      IsCylinderFCbSmooth Fpos ∧ IsCylinderFCbSmooth Fneg ∧
      (∀ z, 0 ≤ Fpos z ∧ Fpos z ≤ 1) ∧ (∀ z, 0 ≤ Fneg z ∧ Fneg z ≤ 1) ∧
      M < ibpfBoundary μ h Fpos ∧ ibpfBoundary μ h Fneg < -M := by
 obtain⟨p,_,E,_⟩:=aU hμ;have:fF μ:=p;obtain⟨⟨Fp,Q,T,R⟩,⟨Fn,hFns,hFnb,hFnl⟩⟩ :=
  cS E hh hne (fun h' hh' ⟨c,d,δ₀,hc,hcd,hd,hδ₀,hpos⟩ K=>by
   let D':eC:=ik μ h' (fun _=>1);let K':eC:=max K 0 + |D'| + 2;obtain⟨N,hN⟩:=kl (K'/(2*√(2/π)*δ₀))
   have h0:K'<(N:eC)*(2*√(2/π)*δ₀) := (div_lt_iff₀ (by positivity)).mp hN;let S:=ce c d N
   obtain⟨q,e,b⟩:=cu hc hcd hd N;obtain⟨U,⟨L,J,n⟩,_,hd1,_⟩:=exact_multipoint_ibpf_limit hμ hh' S b
   rw[<-hd1] at n;have h7:(N:eC)*(2*√(2/π)*δ₀) <= √(2/π)*∑ a∈S,h' a/√(a*(1-a)):=by
    rw[gN,show (N:eC)*(2*√(2/π)*δ₀) = ∑ _ ∈ S,2*√(2/π)*δ₀ by rw[jI,q,km]];refine gR fun a v => ?_
    have ha:=b v;have Y:√(a*(1-a))<=1/2:=by
     rw[<-jP (by norm_num:(0:eC)<=1/2)];exact ir (by nlinarith[iQ (a-1/2)])
    have w:(2:eC)<=(√(a*(1-a)))⁻¹:=by
     simpa only[mT,inv_inv] using inv_anti₀ (eS (g5 ha.1 (eN ha.2))) Y
    have hm:=g8 (hpos a (e v)) w two_pos.le (hδ₀.le.trans (hpos a (e v)))
    calc 2*√(2/π)*δ₀=√(2/π)*(δ₀*2):=by ring
      _<=√(2/π)*(h' a/√(a*(1-a))) :=
         f2 (by rwa[kf]) (eP _)
   have Z:K<√(2/π)*(∑ a∈S,h' a/√(a*(1-a)))+D':=by
    have h1:K + |D'| < (N:eC)*(2*√(2/π)*δ₀) := gI (by dsimp only[K']; linarith[gv K 0]) h0
    linarith[neg_abs_le D']
   obtain⟨W,O,X⟩:=((n.eventually (nh Z)).and i5).exists;obtain⟨δ,o,_⟩ :=
    (((J W X).eventually (nh O)).and i5).exists
   exact⟨gD S W δ,(U W δ).1,(U W δ).2,o⟩) M
 exact⟨Fp,Fn,Q,hFns,T,hFnb,R,hFnl⟩

/-- Exact scalar signed-measure characterization (Theorem 3b): for `μ^{|β|}` and `h ∈ D_0^2[0, 1]`,
`Λ_h` is represented by a finite signed Borel measure on `L^2(0, 1)` (even restricted to
`FC_b^∞(L^2(0, 1))`) if and only if `h` vanishes identically on `[0, 1]`. -/
theorem hasSignedMeasureRep_iff_eqOn_zero {μ : Measure L2Unit}
    (hμ : IsReflectedBrownianBridgeLaw μ) {h : ℝ → ℝ} (hh : IsDirichletDomainC2 h) :
    HasSignedMeasureRep μ h ↔ EqOn h 0 (Icc 0 1) := by
 constructor
 · rintro⟨νPos,νNeg,hfinP,hfinN,hrep⟩;by_contra hne
   let M:eC:=νPos.real univ+νNeg.real univ+1
   obtain⟨Fpos,_,w,_,e,_,v,_⟩:=ibpfBoundary_two_sided_unbounded hμ hh hne M;have E:fk Fpos :=
    (ao (zZ w)).1.continuous
   have o:fb Fpos νPos := (f7 (1:eC)).mono' E.aestronglyMeasurable
     (eM fun z=>by rw[fZ,f6 (e z).1]; exact (e z).2)
   have K:fb Fpos νNeg := (f7 (1:eC)).mono' E.aestronglyMeasurable
     (eM fun z=>by rw[fZ,f6 (e z).1]; exact (e z).2)
   have Q:∫ z,Fpos z ∂νPos<=νPos.real univ:=by
    calc ∫ z,Fpos z ∂νPos<=∫ _,(1:eC) ∂νPos :=
          ly o (f7 1) fun z=>(e z).2
      _ = νPos.real univ:=by simp
   have R:0<=∫ z,Fpos z ∂νNeg:=iq fun z=>(e z).1
   have O:0<=νNeg.real univ:=gV;rw[hrep Fpos w] at v;dsimp only[M] at v;linarith
 · intro n;refine⟨0,0,inferInstance,inferInstance,fun F _ => ?_⟩
   have N:fW h=0:=by rw[<-bj];exact aC fun x J=>n (fY J)
   have p:fW (e0 h)=0:=by
    rw[<-bj];refine aC fun x J => ?_
    have q:h =ᶠ[fE x] (fun _:eC=>(0:eC)):=by
     filter_upwards[Ioo_mem_nhds J.1 J.2] with y hy using n (fY hy)
    unfold e0;rw[q.iteratedDeriv_eq,nY]; simp
   simp[ibpfBoundary,N,p]
private lemma a8 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace eC H] (V : fT gf (fS H))
 [IsFiniteMeasure V.variation] (u : H) (νPos νNeg : fI gf)
 [IsFiniteMeasure νPos] [IsFiniteMeasure νNeg]
 (hV : ∀ B : Set gf, fd B -> V B u = νPos.real B - νNeg.real B)
 {F : gf -> eC} (E : fe F) {C : eC} (hC : 0 ≤ C) (R : ∀ z, |F z| ≤ C) :
 (∫ᵛ z,F z ∂•V) u=(∫ z,F z ∂νPos) - ∫ z,F z ∂νNeg:=by
 let ev:fS H →L[ℝ] eC:=apply eC eC u
 let b:ℕ->SimpleFunc gf eC:=SimpleFunc.approxOn F E (Icc (-C) C) 0 (by rw[nP]; exact⟨m7 hC,hC⟩)
 have q:∀n z,b n z∈Icc (-C) C:=fun n z=>SimpleFunc.approxOn_mem E _ n z
 have e:∀n z,|b n z|<=C:=fun n z=>eU (q n z)
 have o:∀z,Tendsto (fun n=>b n z) fi (fE (F z)):=fun z =>
  SimpleFunc.tendsto_approxOn E _ (by simp[abs_le.mp (R z)])
 have v:∀n:ℕ,(∫ᵛ z,b n z ∂•V) u = (∫ z,b n z ∂νPos) - ∫ z,b n z ∂νNeg:=by
  intro n;have K:(∫ᵛ z,b n z ∂•V) = ∑ y∈(b n).range,y•V ((b n) ⁻¹' {y}):=by
   have w:(b n:gf->eC) = fun z=>∑ y∈(b n).range,((b n) ⁻¹' {y}).indicator (fun _=>y) z:=by
    ext z; symm;rw[jR (b n z)]
    · simp
    · intro y _ h6; exact ho (fun h=>h6 h.symm) _
    · intro h; exact absurd ((b n).mem_range_self z) h
   conv_lhs=>rw[w]
   have T:∀s:Finset eC, (∫ᵛ z,∑ y∈s,((b n) ⁻¹' {y}).indicator (fun _=>y) z ∂•V) =
     ∑ y∈s,y•V ((b n) ⁻¹' {y}):=by
    intro s;induction s using kw with
    | empty=>simp
    | @insert y s hy ih =>
     simp_rw[lE hy];have Q:fb (((b n) ⁻¹' {y}).indicator (fun _=>y)) V.variation :=
      (f7 y).indicator ((b n).measurableSet_preimage {y})
     have O:fb (fun z=>∑ r∈s, ((b n) ⁻¹' {r}).indicator (fun _=>r) z) V.variation := mC s fun r _ =>
       (f7 r).indicator ((b n).measurableSet_preimage {r})
     change (∫ᵛ z,(((b n) ⁻¹' {y}).indicator (fun _=>y) +
      fun z=>∑ r∈s,((b n) ⁻¹' {r}).indicator (fun _=>r) z) z ∂•V) = _
     rw[V.integral_add Q O,ih];congr 1;have h7:fd ((b n) ⁻¹' {y}):=(b n).measurableSet_preimage {y}
     rw[VectorMeasure.integral_eq_setToFun, setToFun_indicator_const _ h7 (jo V.variation _)]
     simp only[VectorMeasure.transpose]; rfl
   exact T (b n).range
  change (∫ᵛ z,b n z ∂•V) u = _;rw[K,sum_apply];have X:∀(ν:fI gf),[IsFiniteMeasure ν] ->
   ∫ z,b n z ∂ν=∑ y∈(b n).range,ν.real ((b n) ⁻¹' {y})*y:=fun ν _=>by
   have W:fb (b n) ν := (f7 C).mono' (b n).aestronglyMeasurable
     (Eventually.of_forall fun z=>by simpa[Real.norm_eq_abs] using e n z)
   rw[<-SimpleFunc.integral_eq_integral (b n) W,SimpleFunc.integral];rfl
  rw[X νPos,X νNeg,<-hT];refine ga rfl fun y _ => ?_
  simp only[ld,gC, hV _ ((b n).measurableSet_preimage {y})];ring
 have J:Tendsto (fun n=>(∫ᵛ z,b n z ∂•V) u) fi (fE ((∫ᵛ z,F z ∂•V) u)):=by
  refine (ev.continuous.tendsto _).comp ?_
  rw[k2];intro ε Z;have p:Tendsto (fun n=>∫ z,‖b n z-F z‖∂V.variation) fi (fE 0):=by
   have:(0:eC)=∫ _:gf,(0:eC)∂V.variation:=by simp
   rw[this];refine gw (fun _=>2*C) (fun n=>((b n).measurable.sub E).norm.aestronglyMeasurable)
    (f7 _)
    (fun n=>eM fun z=>by
     rw[fZ,abs_norm,fZ];linarith[(abs_sub (b n z) (F z)).trans (kh (e n z) (R z))])
    (eM fun z=>by simpa using ((o z).sub_const (F z)).norm)
  obtain⟨N,hN⟩:=eventually_atTop.mp (p.eventually (k9 Z));refine⟨N,fun n hn => ?_⟩
  replace hn:=hN n hn
  rw[jg];have Q:fb (b n) V.variation := (f7 C).mono' (b n).aestronglyMeasurable
    (Eventually.of_forall fun z=>by simpa[Real.norm_eq_abs] using e n z)
  have O:fb F V.variation := (f7 C).mono' E.aestronglyMeasurable
    (Eventually.of_forall fun z=>by simpa[Real.norm_eq_abs] using R z)
  change ‖(∫ᵛ z,b n z ∂•V) - ∫ᵛ z,F z ∂•V‖<ε;rw[<-V.integral_sub Q O]
  have h0:‖∫ᵛ z,(b n-F) z ∂•V‖<=∫ z,‖b n z-F z‖∂V.variation :=
   (V.norm_integral_le_integral_norm (B:=lM eC eC) (f:=fun z=>b n z-F z)).trans (gu (iq fun _=>gG _)
     lV)
  exact gI h0 hn
 have U:Tendsto (fun n=>(∫ z,b n z ∂νPos) - ∫ z,b n z ∂νNeg) fi
  (fE ((∫ z,F z ∂νPos) - ∫ z,F z ∂νNeg)):=by
  have Y:∀ ν:fI gf,[IsFiniteMeasure ν] ->
   Tendsto (fun n=>∫ z,b n z ∂ν) fi (fE (∫ z,F z ∂ν)):=fun ν _ =>
   gw (fun _=>C) (fun n=>(b n).aestronglyMeasurable) (f7 C)
    (fun n=>Eventually.of_forall fun z=>by simpa[Real.norm_eq_abs] using e n z)
    (eM o)
  exact (Y νPos).sub (Y νNeg)
 simp_rw[v] at J;exact ie J U

/-- Universal vector-measure non-representability (Theorem 4a): over ANY real Hilbert space `H`
(in any universe) and ANY continuous linear map `j : H →L[ℝ] L^2(0, 1)` whose range hits a single
nonzero `h ∈ D_0^2[0, 1]`, neither a bounded-variation `H'`-valued Borel vector measure nor a
bounded-semivariation `H'`-valued Borel vector measure can represent `Λ_h` on `FC_b^∞(L^2(0, 1))`
(nor a fortiori on `FC_b^1(L^2(0, 1))`). -/
theorem no_vectorMeasure_representation_general {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure L2Unit} (hμ : IsReflectedBrownianBridgeLaw μ)
    (j : H →L[ℝ] L2Unit) {h : ℝ → ℝ} (hh : IsDirichletDomainC2 h) (hne : ¬ EqOn h 0 (Icc 0 1))
    {u : H} (hju : j u = toL2Unit h) :
    (¬ ∃ V : VectorMeasure L2Unit (StrongDual ℝ H),
      IsFiniteMeasure (VectorMeasure.variation (V := StrongDual ℝ H) V) ∧
      ∀ F : L2Unit → ℝ, IsCylinderFCbSmooth F → ibpfBoundary μ h F = (∫ᵛ z, F z ∂•V) u) ∧
    (¬ ∃ V : VectorMeasure L2Unit (StrongDual ℝ H), HasFiniteSemivariation V ∧
      ∃ νPos νNeg : Measure L2Unit, IsFiniteMeasure νPos ∧ IsFiniteMeasure νNeg ∧
        (∀ B : Set L2Unit, MeasurableSet B → V B u = νPos.real B - νNeg.real B) ∧
        ∀ F : L2Unit → ℝ, IsCylinderFCbSmooth F →
          ibpfBoundary μ h F = (∫ z, F z ∂νPos) - ∫ z, F z ∂νNeg) := by
 have _:=hju;refine⟨?_,?_⟩
 · rintro⟨V,hfin,hrep⟩;let M:eC:=V.variation.real univ*‖u‖+1
   obtain⟨Fpos,_,o,_,e,_,b,_⟩:=ibpfBoundary_two_sided_unbounded hμ hh hne M
   have p:|(∫ᵛ z,Fpos z ∂•V) u|<=V.variation.real univ*‖u‖:=by
    calc |(∫ᵛ z,Fpos z ∂•V) u|
      _ <= ‖∫ᵛ z,Fpos z ∂•V‖*‖u‖ :=
         (fZ ((∫ᵛ z,Fpos z ∂•V) u)).symm.trans_le
          (lj (∫ᵛ z,Fpos z ∂•V) u)
      _<=(1*V.variation.real univ)*‖u‖:=by
         refine f4 ?_ (gG u)
         have n:∀ᵐ z∂V.variation,‖Fpos z‖<=(1:eC):=eM fun z=>by rw[fZ,f6 (e z).1]; exact (e z).2
         exact (V.norm_integral_le_of_norm_le_const
          (B:=lM eC eC) n).trans
          (by rw[iH,iH]; exact gu gV
               lV)
      _ = V.variation.real univ*‖u‖:=by rw[iH]
   rw[hrep Fpos o] at b;have hgt':M < |(∫ᵛ z,Fpos z ∂•V) u|:=gj b (jX _);dsimp only[M] at hgt'
   linarith
 · rintro⟨_,_,νPos,νNeg,hP,hN,_,hrep⟩
   exact hne ((hasSignedMeasureRep_iff_eqOn_zero hμ hh).mp ⟨νPos,νNeg,hP,hN,hrep⟩)
private lemma bH : ∃h:eC->eC,kM h/\gs h/\h (1/2)=1 /\ ¬EqOn h 0 (eE):=by
 let h:eC->eC:=fun x=>j2 (4*(x-1/2))
 have o:fl (⊤:ℕ∞) h := bm.comp (iX.mul (mK.sub iX));have b:fU h⊆Icc (1/4) (3/4):=by
  refine closure_minimal (fun x p => ?_) isClosed_Icc
  rw[Function.mem_support] at p;by_contra hnot
  apply p
  refine aT ?_
  rw[nP,nL,nU,nU] at hnot;rcases hnot with h1 | h2
  · rw[kC (by linarith)]; linarith
  · rw[gF (by linarith)]; linarith
 have w:fs h := CompactIccSpace.isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) b
 have v:h 0=0:=aT (by norm_num);have q:h 1=0:=aT (by norm_num);have n:h (1/2)=1:=by simp[h,eb]
 refine⟨h,⟨o,w,b.trans fun x p=>⟨by linarith[p.1],by linarith[p.2]⟩⟩,
                                     ⟨o.of_le (jA oj),v,q⟩,n,fun e => ?_⟩
 have:h (1/2)=0:=e ⟨by norm_num,by norm_num⟩;linarith

/-- Main Refutation of the Grothaus-Renner Open Problem (`arXiv:2606.11951`, Abstract and
Section 1; Theorem 4b): the reflected Brownian bridge law `μ^{|β|}` on `(L^2(0, 1), B(L^2(0, 1)))`
(which exists uniquely by `reflectedBrownianBridgeLaw_exists_unique`) admits NO bounded-variation
`H'`-valued Borel vector-measure representation of its integration-by-parts boundary functional for
any densely embedded real Hilbert space `H ⊂ L^2(0, 1)` containing `C_c^∞(0, 1)`. -/
theorem arxiv_2606_11951_refutation :
    (∃! μ : Measure L2Unit, IsReflectedBrownianBridgeLaw μ) ∧
    (∀ μ : Measure L2Unit, IsReflectedBrownianBridgeLaw μ → ¬ HasBVVectorMeasureRep μ) ∧
    ¬ ∃ μ : Measure L2Unit, IsReflectedBrownianBridgeLaw μ ∧ HasBVVectorMeasureRep μ := by
 have e:∀ μ:fI gf,jD μ->¬HasBVVectorMeasureRep μ:=by
  intro μ hμ ⟨H,instN,instI,instC,j,V,_,_,hrange,hfin,hrep⟩;let _:NormedAddCommGroup H:=instN
  let _:InnerProductSpace eC H:=instI;let _:CompleteSpace H:=instC;obtain⟨h,o,q,_,p⟩:=bH
  obtain⟨u,n⟩:=hrange h o;exact (no_vectorMeasure_representation_general hμ j q p n).1
   ⟨V,hfin,fun F hFs=>hrep h u o n F (zZ hFs)⟩
 exact⟨reflectedBrownianBridgeLaw_exists_unique,e,fun⟨μ,hμ,hrep⟩=>e μ hμ hrep⟩
private lemma aO (a : eC) : ff (ae a) (eE):=by unfold ae gg bridgeCov; fun_prop
/-! ## Section 4: Sharp Order-1 Bound,Localization,Small-Ball,and Holder Blow-Up -/
private noncomputable def bh (z : gf) : L2Unit := ofLp |toLp z|
private lemma dH (z₁ z₂ : gf) : ‖bh z₁-bh z₂‖<=‖z₁-z₂‖:=by
 change ‖|toLp z₁| - |toLp z₂|‖<=‖toLp z₁-toLp z₂‖;rw[nX,nX]
 refine mR (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
 filter_upwards[nF |toLp z₁| |toLp z₂|,Lp.coeFn_abs (toLp z₁),
  Lp.coeFn_abs (toLp z₂),nF (toLp z₁) (toLp z₂)] with x h1 h2 h3 h4
 simp only[h1,Pi.sub_apply,h2,h3,h4,fZ];exact abs_abs_sub_abs_le_abs_sub _ _
private lemma bb : fk bh :=
 (LipschitzWith.of_dist_le_mul (K:=1) fun e b=>by simpa[dist_eq_norm] using dH e b).continuous
private lemma aQ {f : eC -> eC} (hf : fj f) : bh (fW f)=fW (fun x=>|f x|):=by
 change ofLp |toLp (fW f)| = ofLp (toLp (fW fun x=>|f x|))
 congr 1; rw[az hf,az (f:=fun x=>|f x|) hf.abs, Lp.ext_iff]
 exact Filter.EventuallyEq.trans (Lp.coeFn_abs _)
  (Filter.EventuallyEq.trans (hf.coeFn_toLp.mono fun x b=>kF abs b)
   (MemLp.coeFn_toLp (f:=fun x=>|f x|) hf.abs).symm)
private lemma bw {p : Type*} [MeasurableSpace p] {P : fI p}
 [IsProbabilityMeasure P] {f : p -> eC} (hf : fb f P)
 (e : fb (fun b => (f b) ^ 2) P) (_ : ∀ b, 0 ≤ f b) :
 ∫ b,f b∂P<=√(∫ b,(f b)^2∂P):=by
 let a:eC:=∫ b,f b∂P;have q:0<=∫ b,(((f b)^2-(2*a)*f b)+a^2)∂P :=
  iq fun b=>by change 0<=_; nlinarith[iQ (f b-a)]
 have o:=i9 (e.sub (hf.const_mul (2*a))) (f7 (a^2));have n:=j0 e (hf.const_mul (2*a))
 simp only[Pi.sub_apply] at o n;rw[o,n,gh,kp,i2,my] at q
 exact Real.le_sqrt_of_sq_le (by dsimp only[a] at q ⊢; nlinarith)
private lemma c7 {μ : fI gf} (w : jD μ) (h : eC -> eC) {F : gf -> eC}
 (_ : jH F) {M₀ M₁ : eC} (v : 0 ≤ M₀) (_ : 0 ≤ M₁)
 (q : ∀ z, |F z| ≤ M₀) (p : ∀ z, ‖eZ F z‖ ≤ M₁) :
 |ik μ h F| <= ‖fW h‖*M₁+‖fW (e0 h)‖/√6*M₀:=by
 obtain⟨o,n,b,e⟩:=aU w;have:fF μ:=o;have K:∫ z:gf,‖z‖ ∂μ<=1/√6 := (bw b n fun _=>gG _).trans_eq
   (by rw[e,lz zero_le_one,Real.sqrt_one])
 have J:|∫ z,eZ F z (fW h) ∂μ|<=‖fW h‖*M₁:=by
  refine gQ.trans ((gH (eM fun _=>go _) (f7 (‖fW h‖*M₁)) (eM fun z => ?_)).trans
    (by simp[probReal_univ]))
  exact ((eZ F z).le_opNorm (fW h)).trans ((f4 (p z) (gG _)).trans_eq (iy _ _))
 let c:eC:=M₀*‖fW (e0 h)‖;have E:|∫ z,F z*eY (fW (e0 h)) z ∂μ| <= ‖fW (e0 h)‖/√6*M₀:=by
  refine gQ.trans ((gH (eM fun _=>go _) (b.const_mul c) (eM fun z => ?_)).trans ?_)
  · dsimp only; rw[gK];exact (g8 (q z) (iD _ _) (go _) v).trans_eq (by dsimp only[c]; ring)
  · rw[gh];exact (f2 K (by dsimp only[c]; positivity)).trans_eq
     (by dsimp only[c]; ring)
 exact (jQ _ _).trans (kh J E)
/-! ### Part 4.2: Cameron-Martin Formula on `L^2(0,1)` and Exact Boundary Localization -/
private lemma cD {h : eC -> eC} (hh : gs h) {s : eC} (hs : s ∈ eE) :
 ∫ t,(-iteratedDeriv 2 h t)*gg s t∂e5=h s:=by
 have p:fk (deriv h):=hh.1.continuous_deriv (by norm_num)
 have e:fk (iteratedDeriv 2 h):=hh.1.continuous_iteratedDeriv 2 kj;have o:∀t,fB h (deriv h t) t :=
  fun t=>(hh.1.differentiable (by norm_num) t).hasDerivAt
 have n:∀t,fB (deriv h) (iteratedDeriv 2 h t) t:=fun t=>by
  have w:=((hh.1.differentiable_iteratedDeriv 1 (by norm_num)) t).hasDerivAt
  rw[iteratedDeriv_succ,iteratedDeriv_one]; simpa[iteratedDeriv_one] using w
 have q:fk (gg s):=by unfold gg bridgeCov; fun_prop
 have b:∫ t,(-iteratedDeriv 2 h t)*gg s t∂e5 = (∫ t in (0:eC)..s,(-iteratedDeriv 2 h t)*gg s t) +
  ∫ t in s..1,(-iteratedDeriv 2 h t)*gg s t:=by
  rw[e5,unitMeasure,<-gZ, <-gr zero_le_one];exact (intervalIntegral.integral_add_adjacent_intervals
   ((e.neg.mul q).intervalIntegrable 0 s)
   ((e.neg.mul q).intervalIntegrable s 1)).symm
 have J:∫ t in (0:eC)..s,(-iteratedDeriv 2 h t)*gg s t = (1-s)*(h s-s*deriv h s):=by
  have v:∫ t in (0:eC)..s,(-iteratedDeriv 2 h t)*gg s t =
   -(1-s)*∫ t in (0:eC)..s,t*iteratedDeriv 2 h t:=by
   rw[<-hO];refine gM fun t ht => ?_
   rw[lO hs.1] at ht;simp only[bridgeCov,iR ht.2]; ring
  rw[v,ib (fun t _=>hasDerivAt_id' t)
   (fun t _=>n t) (fN.intervalIntegrable _ _) (e.intervalIntegrable _ _)]
  simp only[iH,gS (fun t _=>o t) (p.intervalIntegrable _ _),hh.2.1]; ring
 have E:∫ t in s..1,(-iteratedDeriv 2 h t)*gg s t = s*((1-s)*deriv h s+h s):=by
  have v:∫ t in s..1,(-iteratedDeriv 2 h t)*gg s t = -s*∫ t in s..1,(1-t)*iteratedDeriv 2 h t:=by
   rw[<-hO];refine gM fun t ht => ?_
   rw[lO hs.2] at ht;simp only[bridgeCov,ij ht.1]; ring
  rw[v,ib (u:=fun t=>1-t) (u':=fun _=>-1)
   (fun t _=>((kH t (1:eC)).sub (hasDerivAt_id' t)).congr_deriv (mx 1))
   (fun t _=>n t) (fN.intervalIntegrable _ _) (e.intervalIntegrable _ _)]
  simp only[nW,li, gS (fun t _=>o t) (p.intervalIntegrable _ _),hh.2.2]; ring
 rw[b,J,E]; ring
private lemma dO {h : eC -> eC} (hh : gs h) : ∫ x,(-iteratedDeriv 2 h x)*h x∂e5=‖fW (deriv h)‖^2:=by
 have b:fk (deriv h):=hh.1.continuous_deriv (by norm_num)
 have p:fk (iteratedDeriv 2 h):=hh.1.continuous_iteratedDeriv 2 kj;have o:∀t,fB h (deriv h t) t :=
  fun t=>(hh.1.differentiable (by norm_num) t).hasDerivAt
 have n:∀t,fB (deriv h) (iteratedDeriv 2 h t) t:=fun t=>by
  have q:=((hh.1.differentiable_iteratedDeriv 1 (by norm_num)) t).hasDerivAt
  rw[iteratedDeriv_succ,iteratedDeriv_one]; simpa[iteratedDeriv_one] using q
 rw[<-ju];rw[<-eY,aq (aa b.continuousOn) (aa b.continuousOn), e5,<-gZ,<-gZ,
  <-gr zero_le_one,<-gr zero_le_one]
 have e:∫ x in (0:eC)..1,(-iteratedDeriv 2 h x)*h x =
  -(∫ x in (0:eC)..1,h x*iteratedDeriv 2 h x):=by
  rw[<-li];exact gM fun x _=>by ring
 rw[e,ib (fun t _=>o t) (fun t _=>n t)
  (b.intervalIntegrable _ _) (p.intervalIntegrable _ _),hh.2.1,hh.2.2]
 ring
private lemma c8 {g : eC -> eC} (hg : ff g (eE)) : Tendsto (fun M:ℕ=>((M+1:ℕ):eC)⁻¹ *
  ∑ j:Fin (M+1),g ((j:eC)/(M+1:ℕ)))
  fi (fE (∫ x,g x∂e5)):=by
 rw[k2];intro ε W;obtain⟨δ,X,Y⟩:=jC (iJ.uniformContinuousOn_of_continuous hg) (ε/2) (i0 W)
 obtain⟨N,hN⟩:=kl δ⁻¹;refine⟨N,fun M hM => ?_⟩
 have e:(0:eC)<((M+1:ℕ):eC):=by positivity
 have O:((M+1:ℕ):eC)⁻¹<δ := inv_lt_of_inv_lt₀ X (gj hN (by exact_mod_cast op hM))
 have K:∫ x,g x∂e5 = ∑ j:Fin (M+1),∫ x in ((j:eC)/(M+1:ℕ))..(((j:ℕ)+1:eC)/(M+1:ℕ)), g x:=by
  rw[e5,unitMeasure,<-gZ, <-gr zero_le_one,Finset.sum_fin_eq_sum_range]
  have w:=intervalIntegral.sum_integral_adjacent_intervals (a:=fun k:ℕ =>
   (k:eC)/(M+1:ℕ)) (n:=M+1) fun k hk =>
   have Q:(k:eC)/(M+1:ℕ)<=((k+1:ℕ):eC)/(M+1:ℕ) := (i7 e).mpr (by exact_mod_cast mL k)
   (hg.mono (by rw[lO Q]; exact fun x p=>⟨gO (by positivity) p.1,
                 gO p.2 ((jd e).mpr (by exact_mod_cast hk))⟩))
                  |>.intervalIntegrable (μ:=volume)
  have U:((M+1:ℕ):eC)/((M+1:ℕ):eC)=1:=n6 e.ne'
  simp only[CharP.cast_eq_zero,zero_div] at w; rw[U] at w
  exact w.symm.trans (ga rfl fun k hk=>by rw[lb (eV hk)]; push_cast; rfl)
 have o:((M+1:ℕ):eC)⁻¹*∑ j:Fin (M+1),g ((j:eC)/(M+1:ℕ)) =
  ∑ j:Fin (M+1),∫ _ in ((j:eC)/(M+1:ℕ))..(((j:ℕ)+1:eC)/(M+1:ℕ)), g ((j:eC)/(M+1:ℕ)):=by
  rw[gN];refine ga rfl fun j _ => ?_
  rw[i1,gC]; congr 1;field_simp[e.ne']; ring
 have v:((M+1:ℕ):eC)⁻¹*(∑ j:Fin (M+1),g ((j:eC)/(M+1:ℕ))) - ∫ x,g x∂e5=∑ j:Fin (M+1),
   ∫ x in ((j:eC)/(M+1:ℕ))..(((j:ℕ)+1:eC)/(M+1:ℕ)), (g ((j:eC)/(M+1:ℕ))-g x):=by
  rw[o,K,<-hT];refine ga rfl fun j _=>(jZ iT ((hg.mono (by
    rw[lO ((i7 e).mpr (by linarith))];exact fun x p=>⟨gO (by positivity) p.1,gO p.2
                            ((jd e).mpr (by exact_mod_cast h9 j.2))⟩))
    |>.intervalIntegrable)).symm
 rw[gJ,v];refine gI (iO _ _) ?_
 have J:∀j:Fin (M+1),
  |∫ x in ((j:eC)/(M+1:ℕ))..(((j:ℕ)+1:eC)/(M+1:ℕ)), (g ((j:eC)/(M+1:ℕ))-g x)| <=
  ((M+1:ℕ):eC)⁻¹*(ε/2):=by
  intro j;set a:=(j:eC)/(M+1:ℕ);set b:=((j:ℕ)+1:eC)/(M+1:ℕ);have E:a<=b:=(i7 e).mpr (by linarith)
  have R:b<=1:=(jd e).mpr (by exact_mod_cast h9 j.2);have T:0<=a:=by positivity
  have Z:ff g (Icc a b) := hg.mono fun x p=>⟨T.trans p.1,p.2.trans R⟩
  refine (k8 E).trans ?_
  have Q:=jf E ((gd.sub Z).abs.intervalIntegrable_of_Icc E) (iT (μ:=volume)) fun x p=>g3 (by
    have hd:dist a x<δ:=by
     rw[gJ,kJ (m6 p.1)];exact gI (by
      have:b-a=((M+1:ℕ):eC)⁻¹:=by dsimp only[a,b]; field_simp[e.ne']; ring
      linarith[p.2]) O
    simpa[Real.dist_eq] using Y a ⟨T,gO E R⟩ x ⟨gO T p.1,gO p.2 R⟩ hd)
  refine Q.trans_eq ?_
  rw[i1,gC];have:b-a=((M+1:ℕ):eC)⁻¹:=by dsimp only[a,b]; field_simp[e.ne']; ring
  rw[this]
 have q:(∑ j:Fin (M+1),
  |∫ x in ((j:eC)/(M+1:ℕ))..(((j:ℕ)+1:eC)/(M+1:ℕ)), (g ((j:eC)/(M+1:ℕ))-g x)|) <=
  ∑ _:Fin (M+1),((M+1:ℕ):eC)⁻¹*(ε/2):=gR fun j _=>J j
 refine gI q ?_
 rw[jI,Finset.card_fin,km,<-ip,mul_inv_cancel₀ e.ne', iH];exact j1 W
private lemma a9 {Ω : Type*} [MeasurableSpace Ω] {P : fI Ω}
 {β : Ω -> eC -> eC} (K : gX P β) {f : eC -> eC}
 (hf : ff f (eE)) :
 P.map (fun E=>eY (fW f) (fW (β E))) = fy (∫ s,(∫ t,f s*f t*gg s t∂e5)∂e5).toNNReal /\
  0<=∫ s,(∫ t,f s*f t*gg s t∂e5)∂e5:=by
 have:fF P:=K.1;let node:ℕ->ℕ->eC:=fun M k=>(k:eC)/(M+1:ℕ)
 have e:∀M (j:Fin (M+1)),node M j∈eE:=fun M j =>
  ⟨by positivity,(jd (by positivity:(0:eC)<((M+1:ℕ):eC))).mpr
       (by exact_mod_cast j.2.le)⟩
 let XM:ℕ->Ω->eC:=fun M E =>
  ∑ j:Fin (M+1),(((M+1:ℕ):eC)⁻¹*f (node M j))*β E (node M j)
 let vM:ℕ->eC:=fun M=>∑ i:Fin (M+1),∑ j:Fin (M+1),
  (((M+1:ℕ):eC)⁻¹*f (node M i))*(((M+1:ℕ):eC)⁻¹*f (node M j)) * gg (node M i) (node M j)
 let v:eC:=∫ s,(∫ t,f s*f t*gg s t∂e5)∂e5;have hK:ff (fun p:eC × eC=>f p.1*f p.2*gg p.1 p.2)
  (eE×ˢeE) :=
  ((hf.comp lh fun p hp=>hp.1).mul (hf.comp mA fun p hp=>hp.2)).mul
   (by unfold gg bridgeCov; fun_prop)
 have v5:Tendsto vM fi (fE v):=by
  rw[k2];intro ε v4;obtain⟨δ,p2,p3⟩:=jC
   ((isCompact_Icc.prod iJ).uniformContinuousOn_of_continuous hK) (ε/2)
   (i0 v4)
  obtain⟨N,hN⟩:=kl δ⁻¹;refine⟨N,fun M hM => ?_⟩
  have o:(0:eC)<((M+1:ℕ):eC):=by positivity
  have T:((M+1:ℕ):eC)⁻¹<δ := inv_lt_of_inv_lt₀ p2 (gj hN (by exact_mod_cast op hM))
  let G:eC->eC:=fun s=>∫ t,f s*f t*gg s t∂e5
  have q:∀g:eC->eC,ff g (eE)->∫ x,g x∂e5 =
   ∑ j:Fin (M+1),∫ x in node M j..node M (j+1),g x:=fun g hg=>by
   rw[e5,unitMeasure,<-gZ, <-gr zero_le_one,Finset.sum_fin_eq_sum_range]
   have w:=intervalIntegral.sum_integral_adjacent_intervals (a:=node M) (n:=M+1) fun k hk=>by
     have p4:node M k<=node M (k+1) := (i7 o).mpr (by exact_mod_cast mL k)
     exact (hg.mono (by rw[lO p4]; exact fun x hx =>
                         ⟨gO (by positivity) hx.1, gO hx.2 ((jd o).mpr (by exact_mod_cast hk))⟩))
     |>.intervalIntegrable (μ:=volume)
   have u5:node M (M+1)=1:=n6 o.ne';have v1:node M 0=0:=by simp[node]
   rw[v1,u5] at w;exact w.symm.trans (ga rfl fun k hk=>by rw[lb (eV hk)])
  have v9:ff G (eE):=by
   unfold ff;rw[Metric.continuousOn_iff];intro s w η v3;obtain⟨δ',u3,u4⟩:=jC
    ((isCompact_Icc.prod iJ).uniformContinuousOn_of_continuous hK) (η/2)
    (i0 v3)
   refine⟨δ',u3,fun s' v6 u6 => ?_⟩
   rw[gJ];have hi:∀u∈eE,fb (fun t=>f u*f t*gg u t) e5:=fun u hu=>(aa (hK.comp
     (fN.prodMk fO).continuousOn fun t ht=>⟨hu,ht⟩)).integrable
     kb
   rw[<-j0 (hi s' v6) (hi s w)];refine gI (gQ.trans (gH (eM fun _=>go _) (f7 (η/2)) ?_)) (by
     rw[kp,i2,my]; exact j1 v3)
   filter_upwards[gq f5] with t ht
   have hd':dist (s',t) (s,t)<δ':=by simpa[Prod.dist_eq] using u6
   have hv:=u4 (s',t) ⟨v6,fY ht⟩ (s,t) ⟨w,fY ht⟩ hd';rw[gJ] at hv; exact hv.le
  have b:∀j:Fin (M+1),node M (j+1)-node M j=((M+1:ℕ):eC)⁻¹ :=
   fun j=>by simp only[node,Nat.cast_add,ow]; field_simp[o.ne']; ring
  have W:v=∑ i:Fin (M+1),∫ s in node M i..node M (i+1),
   ∑ j:Fin (M+1),∫ t in node M j..node M (j+1),f s*f t*gg s t:=by
   dsimp only[v]; rw[q G v9];refine ga rfl fun i _=>gM fun s w => ?_
   have O:s∈eE:=by
    rw[lO (by linarith[b i,eQ o])] at w;exact⟨gO (by positivity) w.1,
                  gO w.2 ((jd o).mpr (by exact_mod_cast h9 i.2))⟩
   exact q _ (hK.comp (fN.prodMk fO).continuousOn fun t ht=>⟨O,ht⟩)
  rw[gJ,W];have X:vM M=∑ i:Fin (M+1),((M+1:ℕ):eC)⁻¹ * ∑ j:Fin (M+1),((M+1:ℕ):eC)⁻¹ *
    (f (node M i)*f (node M j)*gg (node M i) (node M j)):=by
   dsimp only[vM]; simp_rw[gN]; refine ga rfl fun i _ =>
    ga rfl fun j _=>by ring
  rw[X,<-hT];refine gI (iO _ _) ?_
  have h6:∀i:Fin (M+1),
   |((M+1:ℕ):eC)⁻¹*∑ j:Fin (M+1),((M+1:ℕ):eC)⁻¹ *
    (f (node M i)*f (node M j)*gg (node M i) (node M j)) -
    ∫ s in node M i..node M (i+1),∑ j:Fin (M+1), ∫ t in node M j..node M (j+1),f s*f t*gg s t| <=
   ((M+1:ℕ):eC)⁻¹*(ε/2):=fun i=>by
   have U:node M i<=node M (i+1):=by linarith[b i,eQ o]
   have h7:node M (i+1)<=1 := (jd o).mpr (by exact_mod_cast h9 i.2)
   have J:∀s∈Icc (node M i) (node M (i+1)),
    |(∑ j:Fin (M+1),((M+1:ℕ):eC)⁻¹ * (f (node M i)*f (node M j)*gg (node M i) (node M j))) -
     G s|<=ε/2:=fun s w=>by
    have O:s∈eE:=⟨gO (by positivity) w.1,gO w.2 h7⟩;dsimp only[G]
    rw[q (fun t=>f s*f t*gg s t) (hK.comp (fN.prodMk fO).continuousOn fun t ht=>⟨O,ht⟩), <-hT]
    refine (iO _ _).trans ((gR (g:=fun _:Fin (M+1)=>((M+1:ℕ):eC)⁻¹*(ε/2))
      fun j _ => ?_).trans_eq (by
       rw[jI,Finset.card_fin,km,<-ip, mul_inv_cancel₀ o.ne',iH]))
    have Q:node M j<=node M (j+1):=by linarith[b j,eQ o]
    have v7:node M (j+1)<=1 := (jd o).mpr (by exact_mod_cast h9 j.2);have p5:((M+1:ℕ):eC)⁻¹ *
     (f (node M i)*f (node M j)*gg (node M i) (node M j)) =
     ∫ _ in node M j..node M (j+1), f (node M i)*f (node M j)*gg (node M i) (node M j):=by
     rw[i1,gC,b j]
    have v8:ff (fun t=>f s*f t*gg s t) (Icc (node M j) (node M (j+1))) :=
     hK.comp ((fN.prodMk fO).continuousOn) fun t ht =>
      ⟨O,gO (by positivity) ht.1,gO ht.2 v7⟩
    rw[p5,<-jZ iT (v8.intervalIntegrable_of_Icc Q)];refine (k8 Q).trans ((jf Q
      ((gd.sub v8).abs.intervalIntegrable_of_Icc Q)
      iT fun t ht=>g3 ?_).trans_eq
      (by rw[i1,gC,b j]))
    have hd:dist (node M i,node M j) (s,t)<δ:=by
     rw[nE,max_lt_iff,gJ,gJ, kJ (m6 w.1),kJ (m6 ht.1)];exact⟨gI (by linarith[w.2,b i]) T,
                   gI (by linarith[ht.2,b j]) T⟩
    simpa[Real.dist_eq] using p3 (node M i,node M j) ⟨e M i,e M j⟩ (s,t)
     ⟨O,gO (by positivity) ht.1,gO ht.2 v7⟩ hd
   have v2:∫ s in node M i..node M (i+1),
    (∑ j:Fin (M+1),∫ t in node M j..node M (j+1),f s*f t*gg s t) =
    ∫ s in node M i..node M (i+1),G s :=
    gM fun s w=>by
     rw[lO U] at w;have O:s∈eE:=⟨gO (by positivity) w.1,gO w.2 h7⟩;exact (q _ (hK.comp
     (fN.prodMk fO).continuousOn fun t ht=>⟨O,ht⟩)).symm
   have p6:((M+1:ℕ):eC)⁻¹*(∑ j:Fin (M+1),((M+1:ℕ):eC)⁻¹ *
    (f (node M i)*f (node M j)*gg (node M i) (node M j))) =
    ∫ _ in node M i..node M (i+1),∑ j:Fin (M+1),((M+1:ℕ):eC)⁻¹ *
     (f (node M i)*f (node M j)*gg (node M i) (node M j)):=by
    rw[i1,gC,b i]
   have h0:ff G (Icc (node M i) (node M (i+1))) :=
    v9.mono fun s w=>⟨gO (by positivity) w.1,gO w.2 h7⟩
   rw[v2,p6,<-jZ iT (h0.intervalIntegrable_of_Icc U)];exact (k8 U).trans ((jf U
     ((gd.sub h0).abs.intervalIntegrable_of_Icc U)
     iT J).trans_eq
     (by rw[i1,gC,b i]))
  refine gI (gR fun i _=>h6 i) ?_
  rw[jI,Finset.card_fin,km,<-ip,mul_inv_cancel₀ o.ne', iH];exact j1 v4
 have R:0<=v:=ge_of_tendsto v5 (eM fun M =>
  br _ (e M))
 have Y:∀E,Tendsto (fun M=>XM M E) fi (fE (eY (fW f) (fW (β E)))):=fun E=>by
  have u8:=(hf.mul (K.2.1 E).1);rw[aq (aa hf) (aa (K.2.1 E).1)];refine (c8 u8).congr fun M => ?_
  dsimp only[XM,node]; rw[gN];exact ga rfl fun j _=>by simp only[Pi.mul_apply]; ring
 have p7:fe (fun E=>eY (fW f) (fW (β E))) := (fN.inner fO).measurable.comp
   (ah (fun E=>(K.2.1 E).1) K.2.2.1)
 have Z:∀M,fe (XM M):=fun M =>
  hJ _ fun j _=>fM.mul (K.2.2.1 _ (e M j))
 refine⟨ll (funext fun u => ?_),R⟩
 have u9:Tendsto (fun M=>charFun (P.map (XM M)) u) fi
  (fE (charFun (P.map (fun E=>eY (fW f) (fW (β E)))) u)):=by
  simp_rw[j6];rw[gz p7.aemeasurable (by fun_prop)];refine (gw (fun _=>(1:eC))
   (fun M=>(by fun_prop:Continuous fun x:eC =>
                gE ((u:ℂ)*(x:ℂ)*I)).aestronglyMeasurable.comp_measurable (Z M))
   (f7 1)
   (fun _=>eM fun E=>kP (by
    simpa[mul_assoc] using hX (u*XM _ E)))
   (eM fun E=>((kB.comp (by fun_prop:Continuous fun x:eC=>(u:ℂ)*(x:ℂ)*I)).tendsto _).comp
    (Y E))).congr fun M =>
   (gz (Z M).aemeasurable (by fun_prop)).symm
 have u7:Tendsto (fun M=>charFun (P.map (XM M)) u) fi (fE (charFun (fy v.toNNReal) u)):=by
  have v0:∀M,charFun (P.map (XM M)) u = gE (-(u:ℂ)^2*((vM M:eC):ℂ)/2):=fun M=>by
   rw[K.2.2.2 (M+1) _ _ (e M),jy, g9 _ (br _ (e M))];congr 1; dsimp only[vM]; push_cast
   simp only[jh,ka,mx,jp,gN, Finset.sum_div,<-lm];exact ga rfl fun _ _=>ga rfl fun _ _=>by ring
  simp only[v0,jy,g9 v R,mS, jh,ka,mx];have ht:Tendsto (fun M=>-((u:ℂ)^2*((vM M:eC):ℂ)/2)) fi
   (fE (-((u:ℂ)^2*(v:ℂ)/2))) :=
   ((((kU.tendsto v).comp v5).const_mul ((u:ℂ)^2)).div_const 2).neg
  rw[iy (v:ℂ)];exact ((kB.tendsto _).comp ht).congr fun M=>by simp[neg_div]
 exact ie u9 u7
private lemma bx (v : eC) (o : 0 ≤ v) (a b : eC) : fb (fun x:eC=>fQ (a*x)) (fy v.toNNReal) /\
 ∫ x:eC,(fQ (a*x):ℂ)*gE ((b*x:eC)*I) ∂(fy v.toNNReal) = gE (((v:ℂ)*((a:ℂ)+(b:ℂ)*I)^2)/2):=by
 have n:fb (fun x:eC=>fQ (a*x)) (fy v.toNNReal) := integrable_exp_mul_gaussianReal a;refine⟨n,?_⟩
 have e:=complexMGF_id_gaussianReal (μ:=(0:eC)) (v:=v.toNNReal) ((a:ℂ)+(b:ℂ)*I);rw[g9 v o] at e
 refine Eq.trans ?_ (e.trans (by simp))
 refine gb (eM fun x => ?_)
 change (fQ (a*x):ℂ)*gE ((b*x:eC)*I) = gE (((a:ℂ)+(b:ℂ)*I)*(x:ℂ))
 rw[Complex.ofReal_exp,<-j5]; congr 1; push_cast; ring
private lemma cZ {μ : fI gf} (w8 : iL μ) {h : eC -> eC} (hh : gs h) : μ.map (fun z=>z+fW h) =
  μ.withDensity (fun z=>ofReal (fQ (-eY (fW (e0 h)) z - (1/2)*‖fW (deriv h)‖^2))):=by
 obtain⟨Ω,w7,P,β,Y,rfl⟩:=w8;let _:MeasurableSpace Ω:=w7;have:fF P:=Y.1
 let μB:fI L2Unit:=P.map (fun ω=>fW (β ω));have Z:fe (fun ω=>fW (β ω)) :=
  ah (fun ω=>(Y.2.1 ω).1) Y.2.2.1
 have:fF μB:=gx Z.aemeasurable;let g:eC->eC:=fun x=>-e0 h x
 have J:fk g:=(hh.1.continuous_iteratedDeriv 2 kj).neg;have p5:fW g = -fW (e0 h):=by
  simpa[g] using ay (-1) (aa (hh.1.continuous_iteratedDeriv 2 kj).continuousOn)
 let q:eC:=(1/2)*‖fW (deriv h)‖^2;let E:gf->eC:=fun z=>fQ (eY (fW g) z-q)
 have p7:E=fun z=>fQ (-eY (fW (e0 h)) z-q):=by ext z; simp[E,p5]
 have y4:fk E:=by unfold E; fun_prop
 let Q:(eC->eC)->eC:=fun u =>
  ∫ s,(∫ t,u s*u t*gg s t∂e5)∂e5
 have h8:Q g=‖fW (deriv h)‖^2:=by
  refine (gb ?_).trans (dO hh)
  filter_upwards[gq f5] with s hs
  have hp:(fun t=>g s*g t*gg s t)=fun t=>g s*(g t*gg s t):=by ext t; ring
  rw[hp,gh,cD hh (fY hs)]
 have v8:∀a:eC,fb (fun z=>fQ (a*eY (fW g) z)) μB:=by
  intro a;obtain⟨q5,hv⟩:=a9 Y J.continuousOn;have hi:=(bx (Q g) hv a 0).1;rw[<-q5] at hi
  have u2:μB.map (fun z:gf=>eY (fW g) z) = P.map (fun ω=>eY (fW g) (fW (β ω))) :=
   jv (fN.inner fO).measurable Z
  have v6:fa (fun x:eC=>fQ (a*x)) (μB.map fun z:gf=>eY (fW g) z):=by fun_prop
  rw[<-u2,fb,hD v6 (fN.inner fO).aemeasurable] at hi;exact hi
 have q3:fb E μB:=by simpa[E,sub_eq_add_neg,Real.exp_add,mul_comm] using (v8 1).mul_const (fQ (-q))
 have u5:∀f:eC->eC,ff f (eE) -> ∫ z,(E z:ℂ)*gE ((eY z (fW f):eC)*I) ∂μB =
   gE ((eY (fW h) (fW f):eC)*I) * charFun μB (fW f):=fun f hf=>by
  have u9:∀o e:eC->eC,ff o (eE)->ff e (eE) -> fb (fun p:eC × eC=>o p.1*e p.2*gg p.1 p.2)
    (e5.prod e5):=fun o e h6 O=>by
   have hc:ff (fun p:eC × eC=>o p.1*e p.2*gg p.1 p.2) (eE×ˢeE) := ((h6.comp lh fun p hp=>hp.1).mul
     (O.comp mA fun p hp=>hp.2)).mul
     (((continuous_fst.min iW).continuousOn).sub (lh.mul mA))
   rw[e5,unitMeasure,Measure.prod_restrict]
   exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod iJ) hc).mono_set
    (Set.prod_mono fY fY)
  have u3:∀o e:eC->eC,ff o (eE)->ff e (eE) -> fb (fun s=>∫ t,o s*e t*gg s t∂e5) e5 :=
   fun o e h6 O=>(u9 o e h6 O).integral_prod_left
  have u8:∀r:eC,Q (fun x=>g x+r*f x) = ‖fW (deriv h)‖^2+2*r*eY (fW h) (fW f)+r^2*Q f:=by
   intro r;have p0:∀o e:eC->eC,ff o (eE)->ff e (eE) -> ∀s∈eF,fb (fun t=>o s*e t*gg s t) e5 :=
    fun o e _ O s _=>(aa ((gd.mul O).mul (by unfold gg bridgeCov; fun_prop))).integrable one_le_two
   have p3:∫ s,(∫ t,f s*g t*gg s t∂e5)∂e5 = eY (fW h) (fW f):=by
    rw[aq (aa hh.1.continuous.continuousOn) (aa hf)];refine gb ?_
    filter_upwards[gq f5] with s hs
    have hp:(fun t=>f s*g t*gg s t)=fun t=>f s*(g t*gg s t) :=
     funext fun _=>by ring
    rw[hp,gh,cD hh (fY hs),iy]
   have w0:∫ s,(∫ t,g s*f t*gg s t∂e5)∂e5 = eY (fW h) (fW f):=by
    have hK:=u9 g f J.continuousOn hf;rw[<-jV _ hK,ob _ hK,<-p3];exact gb (eM fun t=>gb
     (eM fun s=>by dsimp only; rw[bW]; ring))
   have q8:Q (fun x=>g x+r*f x) = Q g+r*(∫ s,(∫ t,g s*f t*gg s t∂e5)∂e5) +
    r*(∫ s,(∫ t,f s*g t*gg s t∂e5)∂e5) +
    r^2*Q f:=by
    have q2:(fun s=>∫ t,(g s+r*f s)*(g t+r*f t)*gg s t∂e5) =ᵐ[e5] fun s =>
     (∫ t,g s*g t*gg s t∂e5) +
     r*(∫ t,g s*f t*gg s t∂e5) +
     r*(∫ t,f s*g t*gg s t∂e5) +
     r^2*(∫ t,f s*f t*gg s t∂e5):=by
     filter_upwards[gq f5] with s hs
     have p9:=p0 g g J.continuousOn J.continuousOn s hs;have q0:=p0 g f J.continuousOn hf s hs
     have w3:=p0 f g hf J.continuousOn s hs;have x6:=p0 f f hf hf s hs
     have v3:(fun t=>(g s+r*f s)*(g t+r*f t)*gg s t)=fun t =>
      ((g s*g t*gg s t+r*(g s*f t*gg s t)) + r*(f s*g t*gg s t))+r^2*(f s*f t*gg s t) :=
      funext fun _=>by ring
     have a1:=i9 ((p9.add (q0.const_mul r)).add (w3.const_mul r)) (x6.const_mul (r^2))
     have a2:=i9 (p9.add (q0.const_mul r)) (w3.const_mul r);have a3:=i9 p9 (q0.const_mul r)
     simp only[Pi.add_apply] at a1 a2 a3;rw[v3,a1,a2,a3,gh,gh,gh]
    dsimp only[Q];have Hgg:=u3 g g J.continuousOn J.continuousOn;have Hgf:=u3 g f J.continuousOn hf
    have Hfg:=u3 f g hf J.continuousOn;have Hff:=u3 f f hf hf
    have A1:=i9 ((Hgg.add (Hgf.const_mul r)).add (Hfg.const_mul r)) (Hff.const_mul (r^2))
    have A2:=i9 (Hgg.add (Hgf.const_mul r)) (Hfg.const_mul r);have A3:=i9 Hgg (Hgf.const_mul r)
    simp only[Pi.add_apply] at A1 A2 A3;rw[gb q2,A1,A2,A3,gh,gh, gh]
   rw[q8,h8,p3,w0]; ring
  obtain⟨y2,v7⟩:=a9 Y hf;obtain⟨y1,u1⟩:=a9 Y J.continuousOn;by_cases hvg:‖fW (deriv h)‖=0
  · have x4:fW h=0:=by
     have x7:fW (deriv h)=0:=norm_eq_zero.mp hvg;have q9:deriv h =ᵐ[e5] 0:=by
      have:=(aa (hh.1.continuous_deriv (by norm_num)).continuousOn)
       |>.coeFn_toLp
      have h0:toLp (fW (deriv h))=0:=by rw[x7]; rfl
      rw[az (aa (hh.1.continuous_deriv (by norm_num)).continuousOn)] at h0;have h0':(aa
       (hh.1.continuous_deriv (by norm_num)).continuousOn).toLp (deriv h)=0:=h0
      exact this.symm.trans (by rw[h0']; exact Lp.coeFn_zero eC 2 e5)
     have x5:∀x∈eE,h x=0:=fun x hx=>by
      have y0:fk (deriv h):=hh.1.continuous_deriv (by norm_num);have h1:=gS (a:=0) (b:=x)
       (fun t _=>(hh.1.differentiable (by norm_num) t).hasDerivAt)
       (y0.intervalIntegrable _ _)
      rw[hh.2.1,jr,gr hx.1, gZ] at h1;rw[<-h1];exact setIntegral_eq_zero_of_ae_eq_zero (by
       filter_upwards[ae_restrict_iff' f5 |>.mp q9] with t ht htx
       exact ht ⟨htx.1,gj htx.2 hx.2⟩)
     exact (aC fun x hx=>x5 x (fY hx)).trans bj
    have q7:(fun z:gf=>eY (fW g) z) =ᵐ[μB] 0:=by
     have u2:μB.map (fun z:gf=>eY (fW g) z)=fy 0:=by
      rw[jv (g:=fun z:gf=>eY (fW g) z) (by fun_prop) Z]
      exact y1.trans (by dsimp only[Q] at h8; rw[h8,hvg]; simp)
     rw[fy,gaussianReal_zero_var] at u2;have h0:μB {z | eY (fW g) z≠0} = 0:=by
      have:=kF (fun ν=>ν ({0}ᶜ:Set eC)) u2;rw[jL (f:=fun z:gf=>eY (fW g) z) (by fun_prop)
       (jO (0:eC)).compl,Measure.dirac_apply' 0
       (jO (0:eC)).compl] at this
      simpa[Set.preimage,Set.compl_def] using this
     exact ae_iff.mpr h0
    rw[x4,eY,inner_zero_left,kI];simp only[mS,ka,Complex.exp_zero,iH]
    refine gb (q7.mono fun z hz => ?_)
    simp[E,q,hvg,hz]
  · have v0:0<Q g:=by rw[h8]; positivity
    let α:eC:=eY (fW h) (fW f)/Q g;let w:eC->eC:=fun x=>f x-α*g x
    have p8:ff w (eE):=hf.sub (gd.mul J.continuousOn);obtain⟨z7,u0⟩:=a9 Y p8
    have R:Q w=Q f-α^2*Q g:=by
     by_cases hα:α=0
     · have hw:w=f:=funext fun x=>by simp[w,hα]
       rw[hw,hα]; ring
     · have x0:Q w=(-α)^2*Q (fun x=>(-α)⁻¹*w x):=by
        dsimp only[Q];simp_rw[show ∀s t,(-α)⁻¹*w s*((-α)⁻¹*w t)*gg s t =
         ((-α)^2)⁻¹*(w s*w t*gg s t) from fun s t=>by field_simp[hα],
         gh]
        rw[<-ip,mul_inv_cancel₀ (pow_ne_zero 2 (neg_ne_zero.mpr hα)),iH]
       have v4:(fun x=>g x+(-α)⁻¹*f x)=fun x=>(-α)⁻¹*w x:=by
        ext x; dsimp only[w]; field_simp[hα]; ring
       have h2:=u8 (-α)⁻¹;rw[v4] at h2; rw[x0,h2,<-h8]
       have T:α*Q g=eY (fW h) (fW f):=div_mul_cancel₀ _ v0.ne';rw[<-T]; field_simp[hα]; ring
    let X:Ω->eC:=fun ω=>eY (fW g) (fW (β ω))
    let W:Ω->eC:=fun ω=>eY (fW w) (fW (β ω))
    have w4:fe X:=(fN.inner fO).measurable.comp Z;have w5:fe W:=(fN.inner fO).measurable.comp Z
    have q6:P.map (fun ω=>(X ω,W ω)) = (fy (Q g).toNNReal).prod (fy (Q w).toNNReal):=by
     refine lG (funext fun L => ?_)
     let a:eC:=L (1,0); let b:eC:=L (0,1);have hL:∀p:eC × eC,L p=a*p.1+b*p.2:=fun p=>by
      have hp:p=p.1•((1:eC),(0:eC))+p.2•((0:eC),(1:eC)):=by ext<;>simp
      conv_lhs=>rw[hp]
      rw[map_add,nf,nf]; simp[a,b,mul_comm]
     have u4:P.map (fun ω=>a*X ω+b*W ω) = fy (a^2*Q g+b^2*Q w).toNNReal:=by
      have v4:(fun ω=>a*X ω+b*W ω) = fun ω=>eY (fW (fun x=>(a-b*α)*g x+b*f x)) (fW (β ω)):=by
       ext ω;have v9:=aa J.continuousOn;have h7:=aa hf;have h1:fW (fun x=>(a-b*α)*g x+b*f x) =
        (a-b*α)•fW g+b•fW f:=by
        rw[bv (v9.const_mul _) (h7.const_mul _), ay _ v9,ay _ h7]
       have h2:fW w=fW f-α•fW g:=by rw[aM h7 (v9.const_mul _),ay _ v9]
       simp only[X,W,h1,h2,inner_add_left,m8,k4]; simp; ring
      obtain⟨hl,_⟩:=a9 Y (f:=fun x=>(a-b*α)*g x+b*f x) ((gd.mul J.continuousOn).add (gd.mul hf))
      rw[v4,hl]; congr 1; congr 1;by_cases hc:a-b*α=0
      · have p6:a=b*α:=sub_eq_zero.mp hc;have hq:Q (fun x=>(a-b*α)*g x+b*f x)=b^2*Q f:=by
         simp only[hc,ka,lU,Q];simp_rw[show ∀s t,b*f s*(b*f t)*gg s t =
          b^2*(f s*f t*gg s t) from fun _ _=>by ring,gh]
        exact hq.trans (by rw[R,p6]; ring)
      · have hq:Q (fun x=>(a-b*α)*g x+b*f x) = (a-b*α)^2*Q (fun x=>g x+(b/(a-b*α))*f x):=by
         dsimp only[Q];have v3:∀s t,((a-b*α)*g s+b*f s) * ((a-b*α)*g t+b*f t)*gg s t =
          (a-b*α)^2*((g s+b/(a-b*α)*f s) * (g t+b/(a-b*α)*f t)*gg s t) :=
          fun _ _=>by field_simp[hc]
         simp_rw[v3,gh]
        rw[show ∫ s,_∂e5 = _ from hq,u8,<-h8,R]
        have T:α*Q g=eY (fW h) (fW f):=div_mul_cancel₀ _ v0.ne';rw[<-T]; field_simp[hc]; ring
     have U:charFunDual (P.map (fun ω=>(X ω,W ω))) L = charFun (P.map (fun ω=>a*X ω+b*W ω)) 1:=by
      rw[jK,j6, gz (w4.prodMk w5).aemeasurable (by fun_prop), gz (by fun_prop) (by fun_prop)]
      exact gb (eM fun ω=>by simp[hL])
     rw[U,u4,jy, g9 _ (by positivity),charFunDual_prod,
      show L.comp (inl eC eC eC)=a•(ContinuousLinearMap.id eC eC) from
       ContinuousLinearMap.ext fun x=>by
        have:L (x,0)=L (x•((1:eC),(0:eC))):=by simp
        simp only[ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,this,
         nf,ld,ContinuousLinearMap.id_apply,a,
         gC,iy],
      show L.comp (inr eC eC eC)=b•(ContinuousLinearMap.id eC eC) from
       ContinuousLinearMap.ext fun x=>by
        have:L (0,x)=L (x•((0:eC),(1:eC))):=by simp
        simp only[ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,this,
         nf,ld,ContinuousLinearMap.id_apply,b,
         gC,iy]]
     have hr:∀(u v:eC),0<=v->charFunDual (fy v.toNNReal)
      (u•ContinuousLinearMap.id eC eC)=gE (-(u:ℂ)^2*(v:ℂ)/2):=by
      intro u v hv;rw[jK];have:∫ x:eC,gE (((u*x:eC):ℂ)*I)
       ∂(fy v.toNNReal)=charFun (fy v.toNNReal) u:=by
       rw[j6]; congr 1; ext x; push_cast; ring
      exact (gb (eM fun x=>by simp)).trans (this.trans ((jy (μ:=0) (v:=v.toNNReal) u).trans
        (by simp[Real.coe_toNNReal v hv,neg_div,mul_comm (v:ℂ)])))
     rw[hr a (Q g) u1,hr b (Q w) u0,<-j5];congr 1; push_cast; ring
    have hY:∀ ω,eY (fW (β ω)) (fW f)=α*X ω+W ω:=fun ω=>by
     have w9:fW w=fW f-α•fW g:=by
      rw[aM (aa hf) ((aa J.continuousOn).const_mul _), ay _ (aa J.continuousOn)]
     simp only[X,W,w9,lx (toL2Unit (β ω)),m8,k4, starRingEnd_apply,star_trivial];ring
    let Φ:eC × eC->ℂ:=fun p =>
     ((fQ (p.1-q):ℂ)*gE ((α*p.1:eC)*I)) * gE ((p.2:eC)*I)
    have U:∫ z,(E z:ℂ)*gE ((eY z (fW f):eC)*I) ∂μB =
     ∫ p,Φ p∂((fy (Q g).toNNReal).prod (fy (Q w).toNNReal)):=by
     rw[gz Z.aemeasurable (by fun_prop),<-q6, gz (w4.prodMk w5).aemeasurable (by fun_prop)]
     refine gb (eM fun ω => ?_)
     simp only[E,X,hY,Φ]; rw[ip,<-j5]; congr 2; push_cast; ring
    rw[U,oo (f:=fun x:eC=>(fQ (x-q):ℂ) * gE ((α*x:eC)*I)) (g:=fun y:eC=>gE ((y:eC)*I))]
    have h1:∫ x:eC,(fQ (x-q):ℂ)*gE ((α*x:eC)*I) ∂(fy (Q g).toNNReal) = (fQ (-q):ℂ) *
      gE (((Q g:ℂ)*((1:ℂ)+(α:ℂ)*I)^2)/2):=by
     have v3:(fun x:eC=>(fQ (x-q):ℂ)*gE ((α*x:eC)*I)) = fun x=>(fQ (-q):ℂ) *
       ((fQ (1*x):ℂ)*gE ((α*x:eC)*I)):=by
      ext x; rw[sub_eq_add_neg,fQ,ls,Complex.ofReal_mul,iH]; ring
     rw[v3,gh,(bx (Q g) u1 1 α).2];simp only[oi]
    have h2:=(bx (Q w) u0 0 1).2;simp only[ka,Real.exp_zero,oi,iH,iH,mS, lU] at h2
    have x8:charFun μB (fW f)=gE (-(Q f:ℂ)/2):=by
     have:charFun μB (fW f)=charFun (fy (Q f).toNNReal) 1:=by
      rw[<-y2,kI,j6, gz Z.aemeasurable (by fun_prop), gz (φ:=fun ω=>eY (fW f) (fW (β ω)))
        (((fN.inner fO:fk fun z:gf =>
         eY (fW f) z).measurable).comp Z).aemeasurable
        (by fun_prop)]
      exact gb (eM fun ω=>by simp[real_inner_comm (toL2Unit f)])
     rw[this,jy,g9 (Q f) v7]; simp[neg_div]
    rw[h1,h2,x8,Complex.ofReal_exp,<-j5,<-j5, <-j5];congr 1
    have T:(α:ℂ)*(Q g:ℂ)=((eY (fW h) (fW f):eC):ℂ):=by
     exact_mod_cast (div_mul_cancel₀ (eY (fW h) (fW f)) v0.ne')
    have y3:(I:ℂ)^2 = -1:=Complex.I_sq
    have x9:((-q:eC):ℂ) = -(Q g:ℂ)/2:=by dsimp only[q]; rw[<-h8]; push_cast; ring
    have p8:((Q w:eC):ℂ)=(Q f:ℂ)-(α:ℂ)^2*(Q g:ℂ):=by rw[R]; push_cast; ring
    rw[x9,p8];linear_combination T*I+((Q f:ℂ)/2)*y3
 have w1:∀ ξ:gf, ∫ z,(E z:ℂ)*gE ((eY z ξ:eC)*I) ∂μB =
   gE ((eY (fW h) ξ:eC)*I)*charFun μB ξ:=fun ξ=>by
  obtain⟨fn,u6,q1⟩:∃fn:ℕ->eC->eC,(∀n,ff (fn n) (eE)) /\ Tendsto (fun n=>fW (fn n)) fi (𝓝 ξ):=by
   have hd:∀ ε > (0:eC),∃f:eC->eC,fk f/\dist (fW f) ξ<ε:=by
    intro ε v2;obtain⟨f,_,u6,x3⟩:=(Lp.memLp (toLp ξ)).exist_eLpNorm_sub_le
     (by norm_num:(2:ℝ≥0∞) ≠ ⊤) kb (i0 v2)
    have h7:=aa u6.continuous.continuousOn;refine⟨f,u6.continuous,?_⟩
    rw[jg]; change ‖toLp (fW f)-toLp ξ‖<ε;rw[az h7,nX];refine (jt (i0 v2).le ?_).trans_lt (j1 v2)
    have q2:(↑(toLp (ofLp (h7.toLp f))-toLp ξ):eC->eC) =ᵐ[e5] (f-(toLp ξ:eC->eC)) :=
     (nF _ _).trans (h7.coeFn_toLp.sub (EventuallyEq.refl _ _))
    rw[oB q2,oA]; exact x3
   choose fn u6 v4 using fun n:ℕ=>hd (1/((n:eC)+1)) (by positivity)
   refine⟨fn,fun n=>(u6 n).continuousOn,Metric.tendsto_atTop.mpr fun ε v2 => ?_⟩
   obtain⟨N,hN⟩:=kl ε⁻¹;exact⟨N,fun n hn=>(v4 n).trans (mT ((n:eC)+1) ▸ inv_lt_of_inv_lt₀ v2
    (hN.trans (by linarith[show (N:eC)<=n from Nat.cast_le.mpr hn])))⟩
  have U:Tendsto (fun n=>∫ z,(E z:ℂ) * gE ((eY z (fW (fn n)):eC)*I) ∂μB) fi
   (fE (∫ z,(E z:ℂ)*gE ((eY z ξ:eC)*I) ∂μB)) :=
   gw E (fun n=>(by fun_prop:Continuous fun z:gf =>
                 (E z:ℂ)*gE ((eY z (fW (fn n)):eC)*I))
                 |>.aestronglyMeasurable)
    q3
    (fun n=>eM fun z=>by rw[norm_mul,hX,jE,Complex.norm_real, fZ,gF (i4 _)])
    (eM fun z=>gA.mul ((kB.tendsto _).comp (((kU.tendsto _).comp
       ((fN.inner fO).tendsto ξ |>.comp q1)).mul
       gA)))
  have v1:Tendsto (fun n =>
   gE ((eY (fW h) (fW (fn n)):eC)*I) * charFun μB (fW (fn n))) fi
   (fE (gE ((eY (fW h) ξ:eC)*I)*charFun μB ξ)):=by
   refine Tendsto.mul ((kB.tendsto _).comp (((kU.tendsto _).comp
      ((fN.inner fO).tendsto ξ |>.comp q1)).mul
      gA)) ?_
   simp_rw[kI];exact gw (fun _=>(1:eC)) (fun n=>(by fun_prop:Continuous fun z:gf =>
                 gE ((eY z (fW (fn n)):eC)*I)).aestronglyMeasurable)
    (f7 1)
    (fun _=>eM fun _=>kP (hX _))
    (eM fun z=>(kB.tendsto _).comp (((kU.tendsto _).comp ((fN.inner fO).tendsto ξ |>.comp q1)).mul
      gA))
  exact ie (U.congr fun n=>(u5 (fn n) (u6 n)).symm ▸ rfl) v1
 have u7:(μB.withDensity fun z=>ofReal (E z)) univ=1:=by
  rw[lB _ MeasurableSet.univ,Measure.restrict_univ, <-gY q3 (eM fun _=>(i4 _).le)]
  have h0:=kF Complex.re (w1 0);simp only[inner_zero_right,mS,ka,Complex.exp_zero,jE,
   charFun_zero,i2] at h0
  have x1:(∫ z,(E z:ℂ) ∂μB).re=∫ z,E z ∂μB:=by
   have:=(RCLike.reCLM (K:=ℂ)).integral_comp_comm q3.ofReal;simpa using this.symm
  simp only[iH,oi,Complex.one_re,x1] at h0;rw[h0,ENNReal.ofReal_one]
 have z4:fF (μB.withDensity fun z=>ofReal (E z)):=⟨u7⟩;have x2:fF (μB.map fun z=>z+fW h) :=
  gx (fP.add fM).aemeasurable
 have z6:fG (μB.map fun z=>z+fW h) := ⟨by rw[x2.measure_univ]; exact ENNReal.one_lt_top⟩
 have z5:fG (μB.withDensity fun z=>ofReal (E z)) := ⟨by rw[u7]; exact ENNReal.one_lt_top⟩
 suffices hgoal:Measure.map (fun z=>z+fW h) μB = μB.withDensity fun z=>ofReal (E z) by
  rw[p7] at hgoal; exact hgoal
 exact ll (funext fun ξ=>by
  rw[kI,kI, gz (φ:=fun z:gf=>z+fW h) (fP.add fM).aemeasurable (by fun_prop),
   integral_withDensity_eq_integral_toReal_smul y4.measurable.ennreal_ofReal (eM fun _=>kO)]
  have v1:∫ z,(ofReal (E z)).toReal • gE ((eY z ξ:eC)*I) ∂μB = ∫ z,(E z:ℂ)*gE ((eY z ξ:eC)*I) ∂μB :=
   gb (eM fun z=>by dsimp only[E]; rw[ix (i4 _).le,Complex.real_smul])
  rw[v1,w1 ξ,kI,<-gh]
  exact gb (eM fun z=>by dsimp only; rw[inner_add_left,<-j5]; congr 1; push_cast; ring))
private lemma cv {μ : fI gf} (o : iL μ) {h : eC -> eC} (hh : gs h) {n : gf -> eC}
 (e : fe n) {B : eC} (_ : ∀ z, |n z| ≤ B) :
 ∫ z,n (z+fW h) ∂μ=∫ z,n z * fQ (-eY (fW (e0 h)) z - (1/2)*‖fW (deriv h)‖^2) ∂μ:=by
 have q:=cZ o hh;have b:fa n (μ.map fun z=>z+fW h):=e.aestronglyMeasurable
 have p:=gz (μ:=μ) (φ:=fun z=>z+fW h) (fP.add fM).aemeasurable b;rw[<-p,
  q,integral_withDensity_eq_integral_toReal_smul (by fun_prop) (eM fun _=>kO)]
 exact gb (eM fun z=>by dsimp only; rw[ix (i4 _).le,gC,iy])
private lemma b9 {μ : fI gf} (N : iL μ) {h : eC -> eC} (hh : gs h) {J : gf -> eC} (o : fe J)
 {B : eC} (hB : 0 ≤ B) (v : ∀ z, |J z| ≤ B) :
 fB (fun t:eC=>∫ z,J (z+t•fW h) ∂μ) (∫ z,J z*(-eY (fW (e0 h)) z) ∂μ) 0:=by
 let a:gf->eC:=fun z=>-eY (fW (e0 h)) z
 let b:eC:=(1/2)*‖fW (deriv h)‖^2;have h0:∀t:eC,gs (fun x=>t*h x):=fun t =>
  ⟨iX.mul hh.1,by simp[hh.2.1],by simp[hh.2.2]⟩
 have R:∀t:eC,∫ z,J (z+t•fW h) ∂μ = ∫ z,J z*fQ (t*a z-t^2*b) ∂μ:=fun t=>by
  have h1:t•fW h=fW (fun x=>t*h x) := (ay t (aa hh.1.continuous.continuousOn)).symm
  have h2:fW (e0 (fun x=>t*h x)) = t•fW (e0 h):=by
   have:e0 (fun x=>t*h x)=fun x=>t*e0 h x:=by
    ext x; exact iteratedDeriv_const_mul t (hh.1.contDiffAt (x:=x))
   rw[this]; exact ay t (aa (hh.1.continuous_iteratedDeriv 2 kj).continuousOn)
  have h3:‖fW (deriv (fun x=>t*h x))‖^2=t^2*‖fW (deriv h)‖^2:=by
   have:deriv (fun x=>t*h x)=fun x=>t*deriv h x :=
    funext fun x=>deriv_const_mul t (hh.1.differentiable (by norm_num) x)
   rw[this,ay t (aa (hh.1.continuous_deriv (by norm_num)).continuousOn),kE,fZ,la, sq_abs]
  rw[h1,cv N (h0 t) o v];refine gb (eM fun z => ?_)
  dsimp only; simp only[h2,h3,k4,RCLike.conj_to_real,a,b]; congr 2; ring
 have e:∀s:eC,fb (fun z=>fQ (s*a z)) μ:=fun s=>by
  obtain⟨Ω,K,P,Y,n,rfl⟩:=N;let _:MeasurableSpace Ω:=K;have h7:fe (fun E=>fW (Y E)) :=
   ah (fun E=>(n.2.1 E).1) n.2.2.1
  have h6:fk (e0 h):=hh.1.continuous_iteratedDeriv 2 kj;obtain⟨W,hv⟩:=a9 n h6.continuousOn
  have hi:=(bx _ hv (-s) 0).1;have X:fe (fun z:gf=>eY (fW (e0 h)) z) := (fN.inner fO).measurable
  have T:P.map (fun E=>eY (fW (e0 h)) (fW (Y E))) = (P.map fun E=>fW (Y E)).map
    (fun z=>eY (fW (e0 h)) z) :=
   (jv X h7).symm
  rw[<-W,T] at hi;exact ((hD (g:=fun x:eC=>fQ (-s*x)) (f:=fun z:gf=>eY (fW (e0 h)) z)
   (by fun_prop:Continuous fun x:eC=>fQ (-s*x)).aestronglyMeasurable
   X.aemeasurable).mp hi).congr
   (eM fun z=>by dsimp only[a,Function.comp_def]; congr 1; ring)
 let p:gf->eC:=fun z =>
  B*(|a z| + 2*b)*(fQ (a z)+fQ (-a z))
 have w:fb p μ:=by
  have:∀z,|a z| + 2*b<=(2*b+1)*(fQ (a z)+fQ (-a z)):=fun z=>by
   have h1:|a z|<=fQ (a z)+fQ (-a z):=by
    rcases ky 0 (a z) with h | h
    · rw[f6 h]; linarith[Real.add_one_le_exp (a z),i4 (-a z)]
    · rw[kJ h]; linarith[Real.add_one_le_exp (-a z),i4 (a z)]
   have h2:(1:eC)<=fQ (a z)+fQ (-a z):=by
    rcases ky 0 (a z) with h | h
    · linarith[Real.one_le_exp h,i4 (-a z)]
    · linarith[Real.one_le_exp (neg_nonneg.mpr h),i4 (a z)]
   have Q:0<=b:=by positivity
   nlinarith
  refine (((e 2).add (e (-2))).add ((e 0).const_mul 2)
   |>.const_mul (B*(2*b+1))).mono' (by unfold p a; fun_prop)
   (eM fun z => ?_)
  have u3:=i4 (a z); have u2:=i4 (-a z);rw[fZ,f6 (gk (gk hB (by positivity)) (by positivity))]
  have Z:(fQ (a z)+fQ (-a z))^2 = fQ (2*a z)+fQ (-2*a z)+2*fQ (0*a z):=by
   have e1:fQ (a z)^2=fQ (2*a z):=by rw[sq,<-ls]; congr 1; ring
   have e2:fQ (-a z)^2=fQ (-2*a z):=by rw[sq,<-ls]; congr 1; ring
   have e3:fQ (a z)*fQ (-a z)=fQ (0*a z):=by rw[<-ls]; congr 1; ring
   linarith[add_sq (fQ (a z)) (fQ (-a z)),e1,e2,e3]
  calc p z=B*((|a z| + 2*b)*(fQ (a z)+fQ (-a z))):=by
        dsimp only[p]; ring
    _<=B*((2*b+1)*(fQ (a z)+fQ (-a z)) *
       (fQ (a z)+fQ (-a z))) :=
       f2 (f4 (this z) (by positivity)) hB
    _ = B*(2*b+1)*(fQ (a z)+fQ (-a z))^2:=by ring
    _ = _:=by dsimp only[Pi.add_apply]; rw[Z]
 have:fF μ:=by
  obtain⟨_,K,P,Y,n,rfl⟩:=N; let _:=K; have:=n.1;exact gx (ah
   (fun E=>(n.2.1 E).1) n.2.2.1).aemeasurable
 have hd:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=fun t z=>J z*fQ (t*a z-t^2*b))
  (F':=fun t z=>J z*((a z-2*t*b)*fQ (t*a z-t^2*b)))
  (x₀:=0) (s:=fR 0 1) (bound:=p) (jz 0 jW)
  (eM fun t=>(o.mul (by unfold a; fun_prop)).aestronglyMeasurable)
  (au (o.mul (by unfold a; fun_prop)).aestronglyMeasurable B
                  (Eventually.of_forall fun z=>by simpa using v z))
  (o.mul (by unfold a; fun_prop)).aestronglyMeasurable
  (eM fun z t ht=>by
   have O:|t|<=1:=(mem_ball_zero_iff.mp ht).le;have Q:0<=b:=by positivity
   have q:fQ (t*a z-t^2*b)<=fQ (a z)+fQ (-a z):=by
    rcases ky 0 (a z) with ha | ha
    · linarith[kc (show t*a z-t^2*b<=a z by nlinarith[kR O,iQ t]),i4 (-a z)]
    · linarith[kc (show t*a z-t^2*b<=-a z by nlinarith[kR O,iQ t]),i4 (a z)]
   have U:|a z-2*t*b|<=|a z| + 2*b:=(abs_sub _ _).trans (by
    have u1:|2*t*b|<=2*b:=by rw[gK,gK,gF two_pos,f6 Q];linarith[gu Q O]
    linarith)
   rw[fZ,gK,gK,gF (i4 _)];exact (g8 (v z) (g8 U q (i4 _).le (by positivity))
                                          (by positivity) hB).trans_eq (by dsimp only[p]; ring))
  w
  (eM fun z t _=>by
   have h1:fB (fun s:eC=>s*a z-s^2*b) (a z-2*t*b) t := (((hasDerivAt_id' t).mul_const (a z)).sub
     ((hasDerivAt_pow 2 t).mul_const b)).congr_deriv (by push_cast; ring)
   exact (h1.exp.const_mul (J z)).congr_deriv (by ring))
 simpa[a,funext R] using hd.2
private lemma be {α : Type*} [MeasurableSpace α] {ν : fI α}
 [IsProbabilityMeasure ν] {Z : α -> gf} (p : fe Z)
 (q : fb (fun x => ‖Z x‖) ν) (h : eC -> eC) {F : gf -> eC}
 (hF : jH F) :
 fb (fun x=>eZ F (Z x) (fW h)) ν /\
 fb (fun x=>F (Z x)*eY (fW (e0 h)) (Z x)) ν:=by
 obtain⟨o,e⟩:=hF.2.2.1; obtain⟨n,b⟩:=hF.2.2.2;refine⟨au ((((apply eC eC (fW h)).continuous.comp
  hF.2.1).measurable.comp p).aestronglyMeasurable) (max n 0*‖fW h‖)
  (eM fun x=>((eZ F _).le_opNorm _).trans (f4 ((b _).trans (gv _ _)) (gG _))),
  (q.const_mul (max o 0*‖fW (e0 h)‖)).mono' (((hF.1.continuous.mul (fN.inner fO)).measurable.comp
    p).aestronglyMeasurable)
   (eM fun x=>by rw[fZ,gK,ip];exact g8 ((e _).trans (gv _ _)) (iD _ _) (go _) (gB _ _))⟩
private lemma bo {μ : fI gf} (n : iL μ) : fF μ/\fb (fun z:gf=>‖z‖) μ:=by
 obtain⟨Ω,p,P,q,b,rfl⟩:=n; have:=b.1;have e:=ah (fun o=>(b.2.1 o).1) b.2.2.1
 have v:fF (P.map fun o=>fW (q o)) := gx e.aemeasurable
 refine⟨v,((((hD (jF.pow 2).aestronglyMeasurable
  e.aemeasurable).mpr (a7 b).1).add (f7 (1:eC))).mono'
  jF.aestronglyMeasurable (eM fun z=>by
   change ‖‖z‖‖<=‖z‖^2+1; rw[norm_norm]; nlinarith[iQ (‖z‖-1)]))⟩
private lemma cJ {μ : fI gf} (p : iL μ) {h : eC -> eC} (hh : gs h) {F : gf -> eC} (hF : jH F) :
 ik μ h F=0:=by
 obtain⟨hp,E⟩:=bo p;obtain⟨e,b⟩:=hF.2.2.1; obtain⟨o,n⟩:=hF.2.2.2
 have v:=b9 p hh hF.1.continuous.measurable (gB e 0) fun z=>(b z).trans (gv _ _)
 have w:fB (fun t:eC=>∫ z,F (z+t•fW h) ∂μ) (∫ z,eZ F z (fW h) ∂μ) 0:=by
  simpa only[n7,lF] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
    (F:=fun (t:eC) (z:gf)=>F (z+t•fW h))
    (F':=fun (t:eC) (z:gf)=>eZ F (z+t•fW h) (fW h))
    (x₀:=0) (s:=fR 0 1) (bound:=fun _=>max o 0*‖fW h‖)
    (jz 0 jW)
    (eM fun _ =>
     (hF.1.continuous.comp (fO.add fN)).aestronglyMeasurable)
    (au (hF.1.continuous.comp (fO.add fN)).aestronglyMeasurable (max e 0)
     (eM fun z=>(b _).trans (gv _ _)))
    (((apply eC eC (fW h)).continuous.comp hF.2.1).comp (fO.add fN)).aestronglyMeasurable
    (eM fun z t _=>by
     rw[fZ];exact ((eZ F (z+t•fW h)).le_opNorm (fW h)).trans (f4 ((n _).trans (gv _ _)) (gG _)))
    (f7 _)
    (eM fun z t _=>(hF.1 (z+t•fW h)).hasFDerivAt.comp_hasDerivAt t
     ((((hasDerivAt_id' t).smul_const (fW h)).const_add z).congr_deriv (my eC (fW h))))).2
 have q:=w.unique v;simp_rw[mul_neg,lQ] at q;unfold ik ibpfBoundary; linarith

/-- Classical Boundary-Free Integration by Parts for the Unreflected Brownian Bridge Law `μ^β`:
every Brownian bridge law `μ^β` on `L^2(0, 1)` satisfies `ibpfBoundary μ^β h F = 0` for all
`h ∈ D_0^2[0, 1]` and `F ∈ FC_b^1(L^2(0, 1))`, and hence admits a bounded-variation
vector-measure representation `HasBVVectorMeasureRep μ^β` (with `H = L^2(0, 1)`, `j = id`, and
zero boundary measure `V = 0`), isolating reflection at `0` as the sole obstruction. -/
theorem brownianBridge_hasBVVectorMeasureRep {μ : Measure L2Unit}
    (hμ : IsBrownianBridgeLaw μ) :
    (∀ (h : ℝ → ℝ) (F : L2Unit → ℝ), IsDirichletDomainC2 h → IsCylinderFCb1 F →
      ibpfBoundary μ h F = 0) ∧
    HasBVVectorMeasureRep μ := by
 have b:∀(h:eC->eC) (F:gf->eC),gs h->kr F -> ik μ h F=0:=fun h F hh e =>
  cJ hμ hh (ao e)
 refine⟨b,gf,inferInstance,inferInstance,inferInstance,
  ContinuousLinearMap.id eC gf,0,Function.injective_id,Function.surjective_id.denseRange,
  fun h _=>⟨fW h,rfl⟩,by rw[VectorMeasure.variation_zero]; infer_instance,
  fun h u hh _ F e => ?_⟩
 have n:gs h:=⟨hh.1.of_le (jA oj), lH fun o=>(na (0:eC)) (hh.2.2 (nG h o)).1,
  lH fun o=>(na (1:eC)) (hh.2.2 (nG h o)).2⟩
 rw[<-ik,b h F n e]; simp
private lemma cG {μ : fI gf} (q1 : jD μ) {h : eC -> eC} (hh : IsCompactlySupportedC2 h)
 {c d ε : eC} (hc : 0 < c) (y4 : c ≤ d) (hd : d < 1) (N : fU h ⊆ Icc c d)
 (X : 0 < ε) {F : gf -> eC} (hF : jH F)
 (u4 : ∀ f : eC -> eC, ff f (eE) -> f 0 = 0 -> f 1 = 0 →
  (∃ x ∈ Icc c d, |f x| ≤ ε) -> F (fW f) = 0) :
 ik μ h F=0:=by
 have v5:gs h := ⟨hh.1,iV fun T=>by linarith[(N T).1],
   iV fun T=>by linarith[(N T).2]⟩
 rcases jG y4 with rfl | u6
 · have p4:h=0:=funext fun x=>by
    by_cases hxc:x=c
    · subst hxc;have:∀ᶠ y in 𝓝[≠] x,h y=0:=eventually_nhdsWithin_iff.mpr (eM
       fun y hy=>iV fun T=>hy (ni (N T).2 (N T).1))
      exact ie (hh.1.continuous.continuousAt.tendsto.mono_left
       l0) (gA.congr' (this.mono fun _ hy=>hy.symm))
    · exact iV fun T =>
       hxc (ni (N T).2 (N T).1)
   have h1:fW h=0:=by rw[p4]; exact bj
   have h2:fW (e0 h)=0:=by
    have:e0 h=fun _=>0:=by rw[p4]; ext x; simp
    rw[this]; exact bj
   simp[ibpfBoundary,h1,h2]
 have Q:gX ad ab:=ak;have q7:fe (fun e=>fW (ab e)) := ah (fun e=>(Q.2.1 e).1) Q.2.2.1
 let μB:fI L2Unit:=ad.map (fun e=>fW (ab e));have v2:iL μB:=⟨af,inferInstance,ad,ab,Q,rfl⟩
 have u9:μ=ad.map (fun e=>bh (fW (ab e))):=by
  refine (reflectedBrownianBridgeLaw_exists_unique.choose_spec.2 μ q1).trans
   (reflectedBrownianBridgeLaw_exists_unique.choose_spec.2 _ ⟨af,inferInstance,ad,ab,Q,?_⟩).symm
  congr 1; ext e; exact aQ (aa (Q.2.1 e).1)
 obtain⟨w7,q0⟩:=hF.2.2.1; obtain⟨w6,p9⟩:=hF.2.2.2;let B₀:eC:=max w7 0; let v3:eC:=max w6 0
 have u3:fu F:=hF.1;have h7:fk F:=hF.1.continuous;obtain⟨Mh,y6⟩:=iJ.exists_bound_of_continuousOn
  (s:=eE) hh.1.continuous.continuousOn
 let Bh:eC:=max Mh 0+1;have q8:0<Bh:=by dsimp only[Bh]; positivity
 have y2:∀x∈eE,|h x|<=Bh:=fun x w =>
  by linarith[fZ (h x) ▸ y6 x w,gv Mh 0]
 let r₀:eC:=ε/(2*Bh);have O:0<r₀:=lv X (g5 two_pos q8)
 have p8:MemLp ((Icc c d).indicator fun _:eC=>(1:eC)) 2 e5 := (jj (1:eC)).indicator ja
 let p2:L2Unit:=fW ((Icc c d).indicator fun _=>(1:eC));let Epos:Set L2Unit:={z | 0<eY p2 z}
 have q6:fd Epos := lN fM (fN.inner fO).measurable;have W:∀f:eC->eC,ff f (eE) ->
  eY p2 (fW f)=∫ x in Icc c d,f x∂e5:=fun f hf=>by
  rw[aq p8 (aa hf), <-iG ja];exact gb (eM fun x=>by by_cases w:x∈Icc c d<;>simp[w])
 have J:∀f:eC->eC,ff f (eE)->(∀x∈Icc c d,0<f x) -> fW f∈Epos:=fun f hf v6=>by
  change 0<eY p2 (fW f);have p5:Icc c d⊆eF := fun x w=>⟨gj hc w.1,gI w.2 hd⟩
  rw[W f hf,e5,unitMeasure,jx ja, ji p5,integral_Icc_eq_integral_Ioc, <-gr u6.le]
  have x3:0<∫ x in Ioc c d,f x := (setIntegral_pos_iff_support_of_nonneg_ae
    (gq jm |>.mono fun x w=>(v6 x (lT w)).le)
    (((hf.mono (fun x w=>fY (p5 w))).integrableOn_Icc).mono_set lT)).mpr
    (gj (by rw[Real.volume_Ioc]; exact jk (eN u6))
             (j7 fun x w=>⟨(v6 x (lT w)).ne',w⟩))
  rwa[gr u6.le]
 have o:∀f:eC->eC,ff f (eE)->(∀x∈Icc c d,f x<0) -> fW f ∉ Epos:=fun f hf y3=>not_lt.mpr<|by
  change eY p2 (fW f)<=0;rw[W f hf];exact setIntegral_nonpos ja fun x w=>(y3 x w).le
 have K:∀f:eC->eC,ff f (eE) -> (∃x∈Icc c d,|f x|<=ε/2)\/(∀x∈Icc c d,ε/2<f x) \/
   (∀x∈Icc c d,f x < -(ε/2)):=fun f hf=>by
  by_cases hhit:∃x∈Icc c d,|f x|<=ε/2
  · exact Or.inl hhit
  · push Not at hhit;refine Or.inr ?_
    have p7:ff f (Icc c d) := hf.mono fun u hu=>⟨by linarith[hu.1],by linarith[hu.2]⟩
    rcases lt_abs.mp (hhit c ⟨kj,u6.le⟩) with hpc | hnc
    · refine Or.inl fun x w=>(lt_abs.mp (hhit x w)).resolve_right fun x7 => ?_
      obtain⟨y,hy,q2⟩:=intermediate_value_Icc' w.1 (p7.mono fun u hu =>
       ⟨hu.1,hu.2.trans w.2⟩) (⟨by linarith,by linarith⟩:(0:eC)∈Icc (f x) (f c))
      linarith[hhit y ⟨hy.1,hy.2.trans w.2⟩,show |f y| = 0 by simp[q2]]
    · refine Or.inr fun x w=>by
       have x7:=(lt_abs.mp (hhit x w)).resolve_left fun y8=>by
        obtain⟨y,hy,q2⟩:=intermediate_value_Icc w.1 (p7.mono fun u hu =>
         ⟨hu.1,hu.2.trans w.2⟩) (⟨by linarith,by linarith⟩:(0:eC)∈Icc (f c) (f x))
        linarith[hhit y ⟨hy.1,hy.2.trans w.2⟩,show |f y| = 0 by simp[q2]]
       linarith
 let Φp:gf->eC:=Epos.indicator (fun z=>F (bh z));have U:fe Φp:=(h7.comp bb).measurable.indicator q6
 have v0:∀z,|Φp z|<=B₀:=fun z=>by by_cases hz:z∈Epos<;>simp[Φp,hz,B₀,(q0 _).trans (le_max_left _ _)]
 have p3:∀t∈fR (0:eC) r₀,∀x∈eE,|t*h x| < ε/2 := fun t ht x w=>by
   have ht':|t| < r₀:=by simpa[Real.dist_eq] using ht
   rw[gK];exact (f2 (y2 x w) (go _)).trans_lt
    ((nm ht' q8).trans_eq (by dsimp only[r₀]; field_simp[q8.ne']))
 have u1:∀z:gf, HasDerivAt (fun t:eC=>F (z+t•fW h)) (eZ F z (fW h)) 0:=fun z =>
  (by simpa using (u3 z).hasFDerivAt :
       fC F (eZ F z) (z+(0:eC)•fW h)).comp_hasDerivAt 0
       (by simpa using ((hasDerivAt_id (0:eC)).smul_const (fW h)).const_add z)
 have Z:∀(f:eC->eC),ff f (eE)->f 0=0->f 1=0 -> (∃x∈Icc c d,|f x|<=ε/2) ->
  F (bh (fW f))=0/\eZ F (bh (fW f)) (fW h)=0 :=
  fun f hfc hf0 hf1 ⟨E,p,v4⟩ =>
   ⟨by rw[aQ (aa hfc)]
       exact u4 _ hfc.abs (by simp[hf0]) (by simp[hf1])
        ⟨E,p,by rw[abs_abs]; linarith⟩,
    (u1 _).unique ((kH 0 0).congr_of_eventuallyEq (by
     filter_upwards[jz (0:eC) O] with t ht
     rw[aQ (aa hfc), <-ay t (aa hh.1.continuous.continuousOn),
      <-bv (f:=fun x=>|f x|) (g:=fun x=>t*h x) (aa hfc).abs
       ((aa hh.1.continuous.continuousOn).const_mul t)]
     exact u4 _ (hfc.abs.add (gd.mul hh.1.continuous.continuousOn))
      (by simp[hf0,v5.2.1]) (by simp[hf1,v5.2.2])
      ⟨E,p,by
       have h1:=p3 t ht E ⟨by linarith[p.1],by linarith[p.2]⟩
       linarith[jQ |f E| (t*h E),abs_abs (f E)]⟩))⟩
 have n:∀(b:af->eC->eC),gX ad b -> fb (fun e=>eZ F (bh (fW (b e))) (fW h)) ad /\
  fb (fun e=>F (bh (fW (b e))) * eY (fW (e0 h)) (bh (fW (b e)))) ad :=
  fun b v=>by
   have hBm':=ah (fun e=>(v.2.1 e).1) v.2.2.1;have hμ':ad.map (fun e=>fW (b e))=μB :=
    (brownianBridgeLaw_exists_unique.choose_spec.2 _ ⟨af,inferInstance,ad,b,v,rfl⟩).trans
     (brownianBridgeLaw_exists_unique.choose_spec.2 μB v2).symm
   have w0:μ=ad.map (bh ∘ fun e=>fW (b e)):=by
    rw[u9,show (fun e=>bh (fW (ab e))) = bh ∘ fun e=>fW (ab e) from rfl, <-jv bb.measurable q7,
     <-jv bb.measurable hBm',hμ']
   have h3:=(aU q1).2.2.1; rw[w0] at h3;exact be (bb.measurable.comp hBm')
    (by simpa only[Function.comp_def] using (hD
         jF.aestronglyMeasurable
         (bb.measurable.comp hBm').aemeasurable).mp h3) h hF
 have v1:∀(b:af->eC->eC),gX ad b -> ∫ e,(Epos.indicator (fun _=>(1:eC)) (fW (b e))) *
   (eZ F (bh (fW (b e))) (fW h) + F (bh (fW (b e))) * eY (fW (e0 h)) (bh (fW (b e))))∂ad=0:=by
  intro b v;have hBm':fe (fun e=>fW (b e)) := ah (fun e=>(v.2.1 e).1) v.2.2.1
  have hμ':ad.map (fun e=>fW (b e))=μB := (brownianBridgeLaw_exists_unique.choose_spec.2 _
    ⟨af,inferInstance,ad,b,v,rfl⟩).trans
    (brownianBridgeLaw_exists_unique.choose_spec.2 μB v2).symm
  have w8:∀e,(∀t∈fR (0:eC) r₀,
   |Φp (fW (b e)+t•fW h)-Φp (fW (b e))| <= v3*‖fW h‖ * |t|) /\
   HasDerivAt (fun t:eC=>Φp (fW (b e)+t•fW h)) (Epos.indicator (fun _=>(1:eC)) (fW (b e)) *
     eZ F (bh (fW (b e))) (fW h)) 0:=fun e=>by
   have q:=(v.2.1 e).1;have q3:∀t:eC,fW (b e)+t•fW h = fW (fun x=>b e x+t*h x):=fun t=>by
    rw[<-ay t (aa hh.1.continuous.continuousOn), <-bv (aa q)
      ((aa hh.1.continuous.continuousOn).const_mul t)]
   rcases K (b e) q with ⟨E,p,v4⟩ | hpos | hneg
   · have R:∀t∈fR (0:eC) r₀, Φp (fW (b e)+t•fW h)=0:=fun t ht=>by
      rw[q3 t]; dsimp only[Φp];by_cases T:fW (fun x=>b e x+t*h x)∈Epos
      · rw[iu T,aQ (f:=fun x=>b e x+t*h x) (aa (q.add (gd.mul hh.1.continuous.continuousOn)))]
        refine u4 _ (q.add (gd.mul hh.1.continuous.continuousOn)).abs
         (by simp[(v.2.1 e).2.1,v5.2.1]) (by simp[(v.2.1 e).2.2,v5.2.2])
         ⟨E,p,?_⟩
        rw[abs_abs];linarith[jQ (b e E) (t*h E), p3 t ht E ⟨by linarith[p.1],by linarith[p.2]⟩]
      · exact ho T _
     have w3:=(Z _ q (v.2.1 e).2.1 (v.2.1 e).2.2 ⟨E,p,v4⟩).2;refine⟨fun t ht=>by
      have v7:=R 0 (nS O);simp only[n7,lF] at v7;rw[R t ht,v7,ko,l8]
      exact gk (gk (gB _ _) (gG _)) (go _),
      by rw[w3,jh]
         exact (kH (0:eC) (0:eC)).congr_of_eventuallyEq
          (by filter_upwards[jz 0 O] with t ht; exact R t ht)⟩
   · have u7:∀t∈fR (0:eC) r₀, Φp (fW (b e)+t•fW h) = F (bh (fW (b e))+t•fW h):=fun t ht=>by
      have v6:∀x∈Icc c d,0<b e x+t*h x:=fun x w =>
       by linarith[hpos x w,(mG (p3 t ht x
           ⟨by linarith[w.1],by linarith[w.2]⟩)).1]
      have w9:ff (fun x=>b e x+t*h x) (eE) := q.add (gd.mul hh.1.continuous.continuousOn)
      rw[q3 t,show Φp (fW fun x=>b e x+t*h x) = F (bh (fW fun x=>b e x+t*h x)) from
       iu (J _ w9 v6) _]
      congr 1;rw[aQ (f:=fun x=>b e x+t*h x) (aa w9), aQ (aa q),
       <-ay t (aa hh.1.continuous.continuousOn),
       <-bv (f:=fun x=>|b e x|) (g:=fun x=>t*h x) (aa q).abs
        ((aa hh.1.continuous.continuousOn).const_mul t)]
      refine aC fun x w => ?_
      by_cases hxcd:x∈Icc c d
      · rw[gF (v6 x hxcd),gF (lq (i0 X) (hpos x hxcd))]
      · have p4:h x=0:=iV fun T=>hxcd (N T)
        simp only[p4,jh,lF]
     refine⟨fun t ht => ?_,?_⟩
     · have u5:=u7 0 (nS O);simp only[n7,lF] at u5;rw[u7 t ht,u5]
       have:=Convex.norm_image_sub_le_of_norm_fderiv_le (s:=univ) (f:=F) (C:=v3)
        (x:=bh (fW (b e))) (y:=bh (fW (b e))+t•fW h)
        (fun z _=>u3 z) (fun z _=>(p9 z).trans (gv _ _)) convex_univ
        (n5 _) (n5 _)
       simpa[Real.norm_eq_abs,norm_smul,mul_assoc,mul_comm |t|] using this
     · rw[iu (J _ q fun x w=>lq (i0 X) (hpos x w)), iH];refine (u1 _).congr_of_eventuallyEq ?_
       filter_upwards[jz 0 O] with t ht; exact u7 t ht
   · have R:∀t∈fR (0:eC) r₀, Φp (fW (b e)+t•fW h)=0:=fun t ht=>by
      rw[q3 t]; refine ho (o (fun x=>b e x+t*h x)
       (q.add (gd.mul hh.1.continuous.continuousOn)) fun x w =>
       by linarith[hneg x w,(mG (p3 t ht x
           ⟨by linarith[w.1],by linarith[w.2]⟩)).2]) _
     refine⟨fun t ht=>by
      have v7:=R 0 (nS O);simp only[n7,lF] at v7;rw[R t ht,v7,ko,l8]
      exact gk (gk (gB _ _) (gG _)) (go _),
      by rw[ho (o _ q fun x w =>
          lq (hneg x w) (mN (i0 X))),ka]
         exact (kH (0:eC) (0:eC)).congr_of_eventuallyEq
          (by filter_upwards[jz 0 O] with t ht; exact R t ht)⟩
  have p1:HasDerivAt (fun t:eC=>∫ z,Φp (z+t•fW h) ∂μB)
   (∫ e,Epos.indicator (fun _=>(1:eC)) (fW (b e)) * eZ F (bh (fW (b e))) (fW h)∂ad) 0:=by
   have x4:(fun t:eC=>∫ z,Φp (z+t•fW h) ∂μB) = fun t=>∫ e,Φp (fW (b e)+t•fW h)∂ad:=funext fun t=>by
    rw[<-hμ',gz (f:=fun z=>Φp (z+t•fW h)) hBm'.aemeasurable
     (U.comp (fP.add fM)).aestronglyMeasurable]
   rw[x4,hasDerivAt_iff_tendsto_slope_zero];have v9:∀t:eC,fa
    (fun e=>t⁻¹•(Φp (fW (b e)+t•fW h)-Φp (fW (b e))))
    ad:=fun t =>
    ((U.comp (hBm'.add fM)).sub (U.comp hBm')).aestronglyMeasurable.const_smul t⁻¹
   have hsm_sl':∀ᶠ t:eC in 𝓝[≠] (0:eC),fa (fun e=>t⁻¹•(Φp (fW (b e)+t•fW h)-Φp (fW (b e))))
    ad:=eM v9
   have u0:(fun t:eC=>t⁻¹ • ((∫ e,Φp (fW (b e)+(0+t)•fW h)∂ad) -
     ∫ e,Φp (fW (b e)+(0:eC)•fW h)∂ad)) =
    fun t:eC=>∫ e,t⁻¹ • (Φp (fW (b e)+t•fW h)-Φp (fW (b e)))∂ad :=
    funext fun t=>by
     have p6:∀s:eC,fb (fun e=>Φp (fW (b e)+s•fW h)) ad:=fun s =>
      au (U.comp (hBm'.add fM)).aestronglyMeasurable B₀ (eM fun e=>v0 _)
     have x2:=j0 (p6 t) (p6 0);simp only[lU,n7,lF,gC] at x2 ⊢;rw[<-x2,<-gh]
   rw[u0];exact gP (fun _=>v3*‖fW h‖) hsm_sl' (by
     filter_upwards[l0 (jz (0:eC) O)] with t ht
     exact eM fun e=>by
      change ‖t⁻¹*(Φp (fW (b e)+t•fW h)-Φp (fW (b e)))‖<=_;rw[fZ,gK,abs_inv];by_cases ht0:t=0
      · rw[ht0,l8,inv_zero,ka];exact gk (gB _ _) (gG _)
      · exact (f2 ((w8 e).1 t ht) (by positivity)).trans_eq (by field_simp[abs_ne_zero.mpr ht0]))
    (f7 _)
    (eM fun e=>by simpa only[lU,n7,lF,gC] using hasDerivAt_iff_tendsto_slope_zero.mp (w8 e).2)
  have p0:=b9 v2 v5 U (gB _ _) v0;have u7:=p1.unique p0;have u8:∫ z,Φp z*(-eY (fW (e0 h)) z) ∂μB =
   -(∫ e,Epos.indicator (fun _=>(1:eC)) (fW (b e)) * (F (bh (fW (b e))) *
     eY (fW (e0 h)) (bh (fW (b e))))∂ad):=by
   rw[<-hμ',gz (f:=fun z=>Φp z*(-eY (fW (e0 h)) z)) hBm'.aemeasurable
    (U.mul (fN.inner fO).neg.measurable).aestronglyMeasurable,
    <-lQ]
   refine gb (eM fun e => ?_)
   have q:=(v.2.1 e).1;rcases K (b e) q with ⟨E,p,v4⟩ | hpos | hneg
   · have q5:F (bh (fW (b e)))=0:=by
      rw[aQ (aa q)];exact u4 _ q.abs (by simp[(v.2.1 e).2.1]) (by simp[(v.2.1 e).2.2])
       ⟨E,p,by rw[abs_abs]; linarith⟩
     by_cases T:fW (b e)∈Epos<;>simp[Φp,T,q5]
   · have T:fW (b e)∈Epos := J _ q fun x w=>lq (i0 X) (hpos x w)
     have w1:eY (fW (e0 h)) (fW (b e)) = eY (fW (e0 h)) (bh (fW (b e))):=by
      have x0:=aa (hh.1.continuous_iteratedDeriv 2 kj).continuousOn;rw[aQ (aa q), aq x0 (aa q),
       aq (f:=e0 h) (g:=fun x=>|b e x|) x0 (aa q).abs]
      refine gb (eM fun x => ?_)
      by_cases hxcd:x∈Icc c d
      · dsimp only; rw[gF (lq (i0 X) (hpos x hxcd))]
      · have u5:h =ᶠ[fE x] 0:=Filter.eventuallyEq_iff_exists_mem.mpr
         ⟨(fU h)ᶜ,(isClosed_tsupport h).isOpen_compl.mem_nhds (fun T=>hxcd (N T)),fun y hy=>iV hy⟩
        have h0:iteratedDeriv 2 h x=0:=by simpa using u5.iteratedDeriv_eq 2
        dsimp only; simp[h0]
     simp[Φp,T,w1]
   · have T:fW (b e) ∉ Epos := o _ q fun x w=>lq (hneg x w) (mN (i0 X))
     simp[Φp,T]
  rw[u8] at u7;have Y:∀{g:af->eC},fb g ad ->
   fb (fun e=>Epos.indicator (fun _=>(1:eC)) (fW (b e))*g e) ad:=fun hg =>
   hg.norm.mono' (((fM.indicator q6).comp hBm').aestronglyMeasurable.mul
    hg.aestronglyMeasurable) (eM fun e=>by by_cases T:fW (b e)∈Epos<;>simp[T])
  have y1:=Y (n b v).1;have y0:=Y (n b v).2
  have w5:(fun e=>Epos.indicator (fun _=>(1:eC)) (fW (b e)) * (eZ F (bh (fW (b e))) (fW h) +
    F (bh (fW (b e))) * eY (fW (e0 h)) (bh (fW (b e))))) =
   fun e=>Epos.indicator (fun _=>(1:eC)) (fW (b e)) * eZ F (bh (fW (b e))) (fW h) +
    Epos.indicator (fun _=>(1:eC)) (fW (b e)) * (F (bh (fW (b e))) *
      eY (fW (e0 h)) (bh (fW (b e)))) :=
   funext fun _=>n8 _ _ _
  rw[w5,i9 y1 y0,u7,neg_add_cancel]
 have h6:gX ad (fun e t=>-ab e t) := ⟨Q.1,fun e=>⟨(Q.2.1 e).1.neg,by simp[bS],by simp[b3]⟩,
   fun t ht=>(Q.2.2.1 t ht).neg,fun m a t ht=>by
    convert Q.2.2.2 m (fun i=>-a i) t ht using 2
    · ext e; simp[neg_mul,mul_neg]
    · congr 1; exact ga rfl fun i _ =>
       ga rfl fun j _=>by ring⟩
 have x6:=v1 ab Q;have x5:=v1 (fun e t=>-ab e t) h6;let G:gf->eC:=fun z =>
  eZ F z (fW h)+F z*eY (fW (e0 h)) z
 have q9:∫ e,G (bh (fW (ab e)))∂ad = (∫ e,Epos.indicator (fun _=>(1:eC)) (fW (ab e)) *
   G (bh (fW (ab e)))∂ad) +
  ∫ e,Epos.indicator (fun _=>(1:eC)) (fW (fun t=>-ab e t)) * G (bh (fW (fun t=>-ab e t)))∂ad:=by
  have y7:fb (fun e=>G (bh (fW (ab e)))) ad := (n ab Q).1.add (n ab Q).2
  have u2:∀(b:af->eC->eC) (q4:fe fun e=>fW (b e)), (∀e,bh (fW (b e))=bh (fW (ab e))) ->
   fb (fun e=>Epos.indicator (fun _=>(1:eC)) (fW (b e)) * G (bh (fW (b e)))) ad:=fun b q4 y5 =>
   y7.norm.mono' (((fM.indicator q6).comp q4).mul
    (((((apply eC eC (fW h)).continuous.comp hF.2.1).add
     (h7.mul (fN.inner fO))):fk G).measurable.comp
     (bb.measurable.comp q4))).aestronglyMeasurable
    (eM fun e=>by rw[y5 e]; by_cases T:fW (b e)∈Epos<;>simp[T])
  have h8:∀e,bh (fW fun t=>-ab e t) = bh (fW (ab e)):=fun e=>by
   have T:=aa (Q.2.1 e).1;rw[aQ (f:=fun t=>-ab e t) T.neg,aQ T];simp_rw[lw]
  rw[<-i9 (u2 ab q7 fun _=>rfl) (u2 _ (ah (fun e=>(h6.2.1 e).1) h6.2.2.1) h8)]
  refine gb (eM fun e => ?_)
  dsimp only; rw[h8 e];have q:=(Q.2.1 e).1;rcases K (ab e) q with ⟨E,p,v4⟩ | hpos | hneg
  · obtain⟨q5,w4⟩:=Z _ q (bS e) (b3 e) ⟨E,p,v4⟩;simp[G,q5,w4]
  · rw[iu (J _ q fun x w=>lq (i0 X) (hpos x w)), ho (o (fun t=>-ab e t) q.neg fun x w =>
      mN (lq (i0 X) (hpos x w)))]; ring
  · rw[ho (o _ q fun x w =>
     lq (hneg x w) (mN (i0 X))),
     iu (J (fun t=>-ab e t) q.neg fun x w =>
      neg_pos.mpr (lq (hneg x w) (mN (i0 X))))]; ring
 have x9:ik μ h F=∫ e,G (bh (fW (ab e)))∂ad:=by
  unfold ik ibpfBoundary G;have x1:fe (fun e=>bh (fW (ab e))) := bb.measurable.comp q7
  have x8:=(aU q1).2.2.1;rw[u9] at x8 ⊢;rw[gz (f:=fun z=>eZ F z (fW h)) x1.aemeasurable
   ((apply eC eC (fW h)).continuous.comp hF.2.1).aestronglyMeasurable,
   gz (f:=fun z=>F z*eY (fW (e0 h)) z) x1.aemeasurable (h7.mul (fN.inner fO)).aestronglyMeasurable,
   <-i9 (n ab Q).1 (n ab Q).2]
 rw[x9,q9,x6,x5,lF]
private noncomputable def bP (f : eC -> eC) (N : ℕ) (t : eC) : eC := if t<=0 then f 0
 else if 1<=t then f 1
 else
  let k:ℕ:=Nat.floor ((2:eC)^N*t);let u:eC:=(2:eC)^N*t-k
  (1-u)*f ((k:eC)/(2:eC)^N)+u*f (((k:eC)+1)/(2:eC)^N)
private lemma dr {f : eC -> eC} (X : f 0 = 0) (W : f 1 = 0) (N : ℕ) : ∃c:ℕ->eC,∀t∈eE,
  bP f N t=∑ n∈e8 N,∑ k∈e8 (2^n), c (al n k)*ar n k t:=by
 induction N with
 | zero =>
  refine⟨fun _=>0,fun t ht => ?_⟩
  simp only[Finset.range_zero,Finset.sum_empty,bP,pow_zero,iH];split_ifs with h1 h2
  · exact X
  · exact W
  · have Y:Nat.floor t=0:=Nat.floor_eq_zero.mpr (not_le.mp h2);simp[Y,X,W]
 | succ N ih =>
  obtain⟨U,w⟩:=ih;let b:ℕ->eC:=fun k=>2*((2:eC)^N).sqrt * (f ((2*(k:eC)+1)/(2:eC)^(N+1)) -
    (f ((k:eC)/(2:eC)^N)+f (((k:eC)+1)/(2:eC)^N))/2)
  let c:ℕ->eC:=fun E =>
   if E<2^N-1 then U E else b (E-(2^N-1))
  refine⟨c,fun t ht => ?_⟩
  rw[g6];have v:∑ n∈e8 N,∑ k∈e8 (2^n), c (al n k)*ar n k t=bP f N t:=by
   rw[w t ht];exact ga rfl fun n hn=>ga rfl fun k Y=>by
    simp only[c,jN (cN (Finset.mem_range.mp hn) (Finset.mem_range.mp Y))]
  have R:∑ k∈e8 (2^N),c (al N k)*ar N k t = ∑ k∈e8 (2^N),b k*ar N k t := ga rfl fun k _=>by
    have h7:¬al N k<2^N-1:=by unfold al; omega
    have T:al N k-(2^N-1)=k:=by unfold al; omega
    simp only[c,l4 h7,T]
  rw[v,R];rcases jG ht.1 with rfl | ht0
  · simp[bP,d4]
  rcases jG ht.2 with rfl | ht1
  · have h0:∑ k∈e8 (2^N),b k*ar N k 1=0 := jT fun k Y=>by simp[d9 N (Finset.mem_range.mp Y)]
    simp[bP,h0]
  have h2:(0:eC)<(2:eC)^N:=by positivity
  let k₀:ℕ:=Nat.floor ((2:eC)^N*t);have e:k₀<2^N:=(ov (by positivity)).mpr
   (by push_cast; exact kz (by positivity) ht1)
  have o:∑ k∈e8 (2^N),b k*ar N k t = b k₀*ar N k₀ t:=by
   rw[jR k₀]
   · intro k _ h6;have hz:bt ((2:eC)^N*t-k)=0:=by
      rcases ke h6 with hlt | hgt
      · have:(k:eC)+1<=(k₀:eC):=by exact_mod_cast h9 hlt
        exact bU (by linarith[lR (gk h2.le ht0.le)])
      · have:(k₀:eC)+1<=(k:eC):=by exact_mod_cast h9 hgt
        exact bC (by linarith[j8 ((2:eC)^N*t)])
     simp[ar,hz]
   · intro h; exact absurd (eW e) h
  rw[o];have p:2*((2:eC)^N).sqrt*(((2:eC)^N)⁻¹.sqrt*(2:eC)⁻¹)=1:=by rw[nk]; field_simp[gW (eS h2)]
  set u:eC:=(2:eC)^N*t-k₀;have u1:0<=u:=iw (lR (by positivity))
  have u0:u<1:=sub_lt_iff_lt_add'.mpr (j8 _)
  have u2:(2:eC)^(N+1)*t=2*(k₀:eC)+2*u:=by dsimp only[u]; rw[lp]; ring
  have h8:bP f N t = (1-u)*f ((k₀:eC)/(2:eC)^N)+u*f (((k₀:eC)+1)/(2:eC)^N):=by
   simp[bP,not_le.mpr ht0,not_le.mpr ht1,k₀,u]
  have Z:b k₀*ar N k₀ t = (f ((2*(k₀:eC)+1)/(2:eC)^(N+1)) -
    (f ((k₀:eC)/(2:eC)^N)+f (((k₀:eC)+1)/(2:eC)^N))/2) *
   bt u:=by
   dsimp only[b,ar]; set A:=f _ - _; calc
    2*((2:eC)^N).sqrt*A*(((2:eC)^N)⁻¹.sqrt*2⁻¹*bt u)
    _ = (2*((2:eC)^N).sqrt*(((2:eC)^N)⁻¹.sqrt*2⁻¹))*(A*bt u):=by ring
    _ = A*bt u:=by rw[p,iH]
  rw[h8,Z];rcases lt_or_ge u (1/2) with huh | huh
  · have K:Nat.floor ((2:eC)^(N+1)*t)=2*k₀ := (Nat.floor_eq_iff (by positivity)).mpr
      (by have he:(2:eC)^(N+1)*t=2*((k₀:eC)+u):=by
           dsimp only[u]; rw[lp]; ring
          exact⟨by push_cast; linarith,by push_cast; linarith⟩)
    have J:bt u=2*u:=by rw[bt,kC (by linarith),iA (by linarith)]; ring
    have Q:((2*k₀:ℕ):eC)/(2:eC)^(N+1)=(k₀:eC)/(2:eC)^N:=by push_cast; rw[lp]; field_simp[gW h2]
    have O:(((2*k₀:ℕ):eC)+1)/(2:eC)^(N+1) = (2*(k₀:eC)+1)/(2:eC)^(N+1):=by push_cast; ring
    simp only[bP,lP ht0,lP ht1,↓reduceIte,K,Q,O,J]
    have q:(2:eC)^(N+1)*t-((2*k₀:ℕ):eC)=2*u:=by push_cast; linarith
    rw[q]; ring
  · have K:Nat.floor ((2:eC)^(N+1)*t)=2*k₀+1 := (Nat.floor_eq_iff (by positivity)).mpr
      (by have he:(2:eC)^(N+1)*t=2*((k₀:eC)+u):=by
           dsimp only[u]; rw[lp]; ring
          exact⟨by push_cast; linarith,by push_cast; linarith⟩)
    have J:bt u=2-2*u:=by rw[bt,f6 (by linarith),iA (by linarith)]; ring
    have Q:((2*k₀+1:ℕ):eC)/(2:eC)^(N+1) = (2*(k₀:eC)+1)/(2:eC)^(N+1):=by push_cast; ring
    have O:(((2*k₀+1:ℕ):eC)+1)/(2:eC)^(N+1) = ((k₀:eC)+1)/(2:eC)^N:=by
     push_cast; rw[lp]; field_simp[gW h2]; ring
    simp only[bP,lP ht0,lP ht1,↓reduceIte,K,Q,O,J]
    have q:(2:eC)^(N+1)*t-((2*k₀+1:ℕ):eC)=2*u-1:=by push_cast; linarith
    rw[q]; ring
private lemma dB {f : eC -> eC} (hf : ff f (eE)) {ε : eC} (q : 0 < ε) :
 ∃e:ℕ,∀ N ≥  e,∀t∈eE,|bP f N t-f t| < ε:=by
 obtain⟨δ,Q,w⟩:=jC (iJ.uniformContinuousOn_of_continuous hf) ε q;obtain⟨e,p⟩:=kl (1/δ)
 refine⟨e,fun N hN t ht => ?_⟩
 have h2:(0:eC)<(2:eC)^N:=by positivity
 have v:((2:eC)^N)⁻¹<δ:=by
  have T:(N:eC)<(2:eC)^N:=by exact_mod_cast Nat.lt_two_pow_self
  have h1:1/δ<(2:eC)^N:=lq p (gI (by exact_mod_cast hN) T);rw[mT] at h1
  simpa using inv_lt_of_inv_lt₀ Q h1
 unfold bP;rcases jG ht.1 with rfl | ht0
 · simp[q]
 rcases jG ht.2 with rfl | ht1
 · norm_num[q]
 simp only[lP ht0,lP ht1,↓reduceIte];set k:ℕ:=Nat.floor ((2:eC)^N*t);set u:eC:=(2:eC)^N*t-k
 have b:k<2^N:=(ov (by positivity)).mpr (by push_cast; exact kz h2 ht1)
 have E:0<=u:=iw (lR (by positivity));have R:u<1:=sub_lt_iff_lt_add'.mpr (j8 _)
 have o:(k:eC)/(2:eC)^N∈eE := ⟨by positivity,(jd h2).mpr (by exact_mod_cast g3 b)⟩
 have n:((k:eC)+1)/(2:eC)^N∈eE := ⟨by positivity,(jd h2).mpr (by exact_mod_cast h9 b)⟩
 have J:|f ((k:eC)/(2:eC)^N)-f t| < ε:=by
  suffices hd:dist ((k:eC)/(2:eC)^N) t<δ by simpa[Real.dist_eq] using w _ o t ht hd
  rw[gJ,mU];have h1:(k:eC)/(2:eC)^N<=t:=(div_le_iff₀ h2).mpr
   (by simpa[k,mul_comm] using lR (gk h2.le ht0.le))
  have h2':t-(k:eC)/(2:eC)^N=u*((2:eC)^N)⁻¹:=by dsimp only[u]; field_simp[gW h2]
  have:u*((2:eC)^N)⁻¹<δ := gI (gu (by positivity) R.le) v;exact⟨by linarith,by linarith⟩
 have U:|f (((k:eC)+1)/(2:eC)^N)-f t| < ε:=by
  suffices hd:dist (((k:eC)+1)/(2:eC)^N) t<δ by simpa[Real.dist_eq] using w _ n t ht hd
  rw[gJ,mU]
  have h2':((k:eC)+1)/(2:eC)^N-t=(1-u)*((2:eC)^N)⁻¹:=by dsimp only[u]; field_simp[gW h2]; ring
  have:(1-u)*((2:eC)^N)⁻¹<=((2:eC)^N)⁻¹ := gu (eR h2.le) (by linarith)
  have O:t<=((k:eC)+1)/(2:eC)^N:=(le_div_iff₀ h2).mpr (g3
   (by simpa[k,mul_comm] using j8 ((2:eC)^N*t)))
  have K:((k:eC)+1)/(2:eC)^N-t=(1-u)*((2:eC)^N)⁻¹:=by dsimp only[u]; field_simp[h2.ne']; ring
  exact⟨by linarith,by linarith⟩
 calc |(1-u)*f ((k:eC)/(2:eC)^N)+u*f (((k:eC)+1)/(2:eC)^N)-f t|
   _ = |(1-u)*(f ((k:eC)/(2:eC)^N)-f t) +
      u*(f (((k:eC)+1)/(2:eC)^N)-f t)|:=by congr 1; ring
   _<=(1-u) * |f ((k:eC)/(2:eC)^N)-f t| +
      u * |f (((k:eC)+1)/(2:eC)^N)-f t|:=by
      refine (jQ _ _).trans ?_
      rw[gK,gK,f6 (by linarith),f6 E]
   _ < (1-u)*ε+u*ε:=by
      rcases jG E with hu0' | hup
      · rw[<-hu0']; simpa using J
      · exact add_lt_add (nz J (by linarith))
         (nz U hup)
   _ = ε:=by ring
private lemma bJ (S : Finset ℕ) (B : ℕ -> Set eC) (n : ∀ i, fd (B i)) :
 ad (⋂ i∈S,{b:af | b i∈B i}) = ∏ i∈S,fy 1 (B i):=by
 have e:(⋂ i∈S,{b:af | b i∈B i})=(↑S:Set ℕ).pi B:=by ext b; simp[Set.mem_pi]
 rw[e]; exact Measure.infinitePi_pi (μ:=fun _:ℕ=>fy 1) (s:=S) fun i _ =>
  n i
private lemma bR {f : eC -> eC} (hf : ff f (eE))
 (q2 : f 0 = 0) (q1 : f 1 = 0) {r : eC} (hr : 0 < r) :
 0<ad {e:af | ∀t∈eE,|ab e t-f t| < r}:=by
 obtain⟨u4,u7⟩:=dB hf (show 0<r/3 by positivity)
 have O:Tendsto (fun N:ℕ=>∑' m:ℕ,bc (m+N)) fi (fE 0):=by
  have q9:=a5.hasSum.tendsto_sum_nat;have u9:(fun N:ℕ=>∑' m:ℕ,bc (m+N)) =
   fun N:ℕ=>(∑' n:ℕ,bc n) - ∑ n∈e8 N,bc n:=by
   ext N; linarith[a5.sum_add_tsum_nat_add N]
  rw[u9]; simpa using (gA (x:=∑' n,bc n)).sub a5.hasSum.tendsto_sum_nat
 obtain⟨u3,u6⟩:=(O.eventually (k9 (show 0<r/3 by positivity))).exists_forall_of_atTop
 let N:ℕ:=max (max u4 u3) 2;have u1:u4<=N:=gO (gv _ _) (gv _ _);have u0:u3<=N:=gO (gB _ _) (gv _ _)
 have q4:2<=N:=gB _ _;obtain⟨c,hc⟩:=dr q2 q1 N;let δ:eC:=r/(3*((N:eC)+1));have p1:0<δ:=by positivity
 let M:ℕ:=2^N-1;let Ehead:Set af:=⋂ o∈e8 M, {e:af | |e o-c o|<=δ}
 let Etail:Set af:=⋂ n:ℕ,⋂ (_:N<=n),⋂ k∈e8 (2^n), {e:af | |e (al n k)|<=2*√(((n:eC)+1)*log 2)}
 have v0:Ehead∩Etail ⊆ {e:af | ∀t∈eE,|ab e t-f t| < r}:=by
  intro e ⟨p4,p3⟩ t ht;have hwt':∀ n ≥  N,∀k<2^n,
   |e (al n k)|<=2*√(((n:eC)+1)*log 2):=fun n R k E=>by
   have:=mem_iInter.mp p3 n;have:=mem_iInter.mp this R;exact mem_iInter₂.mp this k (eW E)
  have hwh':∀n<N,∀k<2^n,|e (al n k)-c (al n k)|<=δ := fun n R k E=>mem_iInter₂.mp p4 _ (eW (cN R E))
  have Y:e∈aE:=⟨N,hwt'⟩;have h6:ab e t=(∑ n∈e8 N,aG n e t) + ∑' m:ℕ,aG (m+N) e t:=by
   rw[ab,jN Y];exact ((bu Y t).sum_add_tsum_nat_add N).symm
  have h1:|(∑ n∈e8 N,aG n e t)-bP f N t| < r/3:=by
   rw[hc t ht,<-hT]
   calc |∑ n∈e8 N,(aG n e t -
         ∑ k∈e8 (2^n),c (al n k)*ar n k t)|
     _ <= ∑ n∈e8 N,δ:=by
        refine (iO _ _).trans (gR fun n R => ?_)
        dsimp only[aG]
        have Z:(∑ k∈e8 (2^n),
         e (al n k)*ar n k t) -
         (∑ k∈e8 (2^n),c (al n k)*ar n k t) =
         ∑ k∈e8 (2^n),
          (e (al n k)-c (al n k))*ar n k t:=by
         rw[<-hT]
         exact ga rfl fun k _=>by ring
        rw[Z]
        calc |∑ k∈e8 (2^n),
              (e (al n k)-c (al n k))*ar n k t|
          _ <= ∑ k∈e8 (2^n),δ*ar n k t:=by
             refine (iO _ _).trans (gR fun k E => ?_)
             rw[gK,f6 (b1 n k t)]
             exact f4
              (hwh' n (eV R) k (eV E))
              (b1 n k t)
          _ = δ*∑ k∈e8 (2^n),ar n k t:=(gN _ _ _).symm
          _<=δ*1:=f2
             ((c5 n t).trans (by
              have:((2:eC)^n)⁻¹.sqrt<=1 :=
               kk (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
              linarith)) p1.le
          _ = δ:=jE δ
     _ = (N:eC)*δ:=by simp
     _ < r/3:=by
        dsimp only[δ];rw[mul_div_assoc',div_lt_div_iff₀ (by positivity) (by norm_num)];linarith
  have h2:|∑' m:ℕ,aG (m+N) e t| < r/3:=by
   have v7:Summable (fun m:ℕ=>bc (m+N)) := a5.comp_injective (l3 N)
   have v8:∀m:ℕ,‖aG (m+N) e t‖<=bc (m+N):=fun m=>by
    rw[fZ];exact cW (m+N) e t (by positivity) (hwt' (m+N) (nJ N m))
   have v6:Summable (fun m:ℕ=>‖aG (m+N) e t‖) := Summable.of_nonneg_of_le (fun _=>gG _) v8 v7
   exact gI ((fZ _ ▸ ny v6).trans (v6.tsum_le_tsum v8 v7)) (u6 N u0)
  have h3:|bP f N t-f t| < r/3:=u7 N u1 t ht;rw[h6]
  have q5:|(∑ n∈e8 N,aG n e t)+(∑' m:ℕ,aG (m+N) e t)-f t| <=
   |(∑ n∈e8 N,aG n e t)-bP f N t| +
   |∑' m:ℕ,aG (m+N) e t| + |bP f N t-f t|:=by
   set A:=∑ n∈e8 N,aG n e t;set B:=∑' m:ℕ,aG (m+N) e t;set C:=bP f N t
   calc |A+B-f t| = |(A-C+B)+(C-f t)|:=by congr 1; ring
     _<=|A-C+B| + |C-f t|:=jQ _ _
     _<=|A-C| + |B| + |C-f t|:=kh (jQ _ _) kj
  linarith
 have h7:ad (Ehead∩Etail)=ad Ehead*ad Etail:=by
  have W:iIndepFun (fun i (e:af)=>e i) ad:=by
   simpa[ad] using nQ (P:=fun _:ℕ=>fy 1) (X:=fun _ (x:eC)=>x) (fun _=>fP)
  let w:ℕ->eC:=fun i =>
   @dite eC (∃p:ℕ × ℕ,p.2<2^p.1/\al p.1 p.2=i) (Classical.propDecidable _)
    (fun h=>2*√(((h.choose.1:eC)+1)*log 2)) (fun _=>0)
  let A:ℕ->Set eC:=fun i =>
   if i<M then {x | |x-c i|<=δ} else {x | |x|<=w i}
  have U:∀i,fd (A i):=fun i=>by
   by_cases h:i<M
   · simp only[A,jN h];exact iM (kQ.measurable.comp (fP.sub fM)) fM
   · simp only[A,l4 h];exact iM kQ.measurable fM
  let q:ℕ->Finset ℕ:=fun K=>(Finset.Ico N (N+K)).biUnion fun n=>(e8 (2^n)).image (al n)
  have v3:∀K i,i∈q K->M<=i:=fun K i hiT=>by
   rcases Finset.mem_biUnion.mp hiT with ⟨n,R,E⟩
   rcases kv E with ⟨k,_,rfl⟩
   have:2^N<=2^n:=k1 (by norm_num) (Finset.mem_Ico.mp R).1;unfold al M; omega
  have h8:∀K,Disjoint (e8 M) (q K):=fun K =>
   Finset.disjoint_left.mpr fun i h1 h2=>not_lt_of_ge (v3 K i h2) (eV h1)
  have T:Antitone (fun K=>⋂ i∈q K,{e:af | e i∈A i}):=fun K₁ K₂ hle =>
   Set.biInter_mono (Finset.biUnion_subset_biUnion_of_subset_left _
    (Finset.Ico_subset_Ico_right (Nat.add_le_add_left hle N))) fun _ _=>subset_rfl
  have p0:Ehead = ⋂ i∈e8 M,{e:af | e i∈A i}:=by
   ext e; simp only[Ehead,nc,iv,A];exact⟨fun h i W=>by simpa[if_pos W] using h i W,
    fun h i W=>by simpa[if_pos W] using h i W⟩
  have v9:Etail = ⋂ K:ℕ,⋂ i∈q K,{e:af | e i∈A i}:=by
   ext e; simp only[Etail,q,nc,Finset.mem_biUnion,Finset.mem_Ico, Finset.mem_image,iv]
   have u2:∀n k,N<=n->k<2^n->A (al n k) = {x | |x|<=2*√(((n:eC)+1)*log 2)}:=fun n k R E=>by
    have q0:¬al n k<M:=not_lt_of_ge (by
     have:2^N<=2^n:=k1 (by norm_num) R;unfold al M; omega)
    have u8:∃p:ℕ × ℕ,p.2<2^p.1/\al p.1 p.2=al n k := ⟨(n,k),E,rfl⟩
    have u9:=(c6 u8.choose_spec.1 E u8.choose_spec.2).1
    classical simp only[A,l4 q0,w,lb u8,u9]
   constructor
   · rintro h K _ ⟨n,⟨hn1,_⟩,k,E,rfl⟩;simpa[u2 n k hn1 E] using h n hn1 k E
   · intro h n R k E;have:=h (n-N+1) (al n k) ⟨n,⟨R,by omega⟩,k,E,rfl⟩;simpa[u2 n k R E] using this
  have v2:∀K,ad (Ehead ∩ ⋂ i∈q K,{e | e i∈A i}) = ad Ehead*ad (⋂ i∈q K,{e | e i∈A i}):=fun K=>by
   have p5:∀(S₁ S₂:Finset ℕ) (B:ℕ->Set eC), ((⋂ i∈S₁,{e:af | e i∈B i}) ∩ ⋂ i∈S₂,{e | e i∈B i}) =
     ⋂ i∈S₁∪S₂,{e | e i∈B i}:=fun S₁ S₂ B=>by
    ext e; simp only[nj,nc,Finset.mem_union];exact⟨fun h i W=>W.elim (h.1 i) (h.2 i),
     fun h=>⟨fun i W=>h i (Or.inl W),fun i W=>h i (Or.inr W)⟩⟩
   rw[p0,p5 (e8 M) (q K) A,bJ _ A U, bJ _ A U,bJ _ A U, Finset.prod_union (h8 K)]
  have hI:Ehead∩Etail = ⋂ K:ℕ,(Ehead ∩ ⋂ i∈q K,{e | e i∈A i}):=by rw[v9,Set.inter_iInter]
  have p7:Tendsto (fun K=>ad (Ehead ∩ ⋂ i∈q K,{e | e i∈A i})) fi (fE (ad (Ehead∩Etail))):=by
   rw[hI]; exact mH (fun K=>((by rw[p0]; exact mI _ fun i _ => (g4 i) (U i):fd Ehead).inter
     (mI _ fun i _ =>
      (g4 i) (U i))).nullMeasurableSet)
    (fun K₁ K₂ hle=>Set.inter_subset_inter_right Ehead (T hle))
    ⟨0,jo _ _⟩
  have p6:Tendsto (fun K=>ad Ehead*ad (⋂ i∈q K,{e | e i∈A i})) fi (fE (ad Ehead*ad Etail)):=by
   rw[v9]; exact ENNReal.Tendsto.const_mul (mH (fun K=>(mI _ fun i _ =>
     (g4 i) (U i)).nullMeasurableSet)
    T ⟨0,jo _ _⟩) (Or.inr (jo _ _))
  exact ie p7 (p6.congr fun K=>(v2 K).symm)
 have Q:0<ad Ehead:=by
  have W:iIndepFun (fun i (e:af)=>e i) ad:=by
   simpa[ad] using nQ (P:=fun _:ℕ=>fy 1) (X:=fun _ (x:eC)=>x) (fun _=>fP)
  have p8:=bJ (e8 M) (fun o=>{x:eC | |x-c o|<=δ}) (fun o=>iM (kQ.measurable.comp (fP.sub fM)) fM)
  change 0<ad (⋂ o∈e8 M,{e | e o ∈ {x:eC | |x-c o|<=δ}});rw[p8]
  refine (pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun o _=>gW ?_))
  have q8:=l6 (μ:=fun _:ℕ=>fy 1) o;rw[show {x:eC | |x-c o|<=δ} = Icc (c o-δ) (c o+δ) by
   ext x; change |x-c o|<=δ<->_; rw[nP,abs_le]
   exact⟨fun⟨a,b⟩=>⟨by linarith,by linarith⟩,fun⟨a,b⟩=>⟨by linarith,by linarith⟩⟩,
   fy,jJ 0 lr,lB _ ja]
  have v1:ofReal (fJ 1 (|c o| + δ)) * volume (Icc (c o-δ) (c o+δ)) <=
   ∫⁻ x in Icc (c o-δ) (c o+δ),gaussianPDF 0 1 x:=by
   rw[<-oa];refine md (nA 0 1) fun x hx => ?_
   rw[gaussianPDF]; refine iz ?_
   simp only[i6,NNReal.coe_one,jE,jr];refine f2 (kc ?_) (by positivity)
   have p2:|x|<=|c o| + δ:=by
    calc |x| = |(x-c o)+c o|:=by congr 1; ring
      _<=|x-c o| + |c o|:=jQ _ _
      _<=δ + |c o|:=kh (eU ⟨by linarith[hx.1],by linarith[hx.2]⟩) kj
      _ = |c o| + δ:=add_comm _ _
   have q7:x^2<=(|c o| + δ)^2:=by rw[<-sq_abs x]; exact pow_le_pow_left₀ (go x) p2 2
   linarith
  refine gj (ENNReal.mul_pos ?_ ?_) v1
  · exact (jk (gaussianPDFReal_pos 0 (1:NNReal) _ lr)).ne'
  · rw[nH]; exact (jk (by linarith)).ne'
 have J:0<ad Etail:=by
  have v:ad Etailᶜ<=(1/2:ℝ≥0∞):=by
   have q3:Etailᶜ ⊆ ⋃ m:ℕ,⋃ k∈e8 (2^(m+N)), {e:af | 2*√((((m+N:ℕ):eC)+1)*log 2) <
     |e (al (m+N) k)|}:=by
    intro e v5;simp only[Etail,mem_compl_iff,nc,iv,not_forall] at v5;obtain⟨n,R,k,E,p9⟩:=v5
    exact mh ⟨n-N,mem_iUnion₂.mpr ⟨k,eW (by rwa[Nat.sub_add_cancel R]),
                by
                 have hgt':2*√(((n:eC)+1)*log 2) <
                  |e (al n k)|:=not_le.mp p9
                 have u5:n-N+N=n:=Nat.sub_add_cancel R;exact u5.symm ▸ hgt'⟩⟩
   calc ad Etailᶜ
     _ <= ∑' m:ℕ,((2:ℝ≥0∞)⁻¹)^(m+N) :=
        (j7 q3).trans ((measure_iUnion_le _).trans
         (ENNReal.tsum_le_tsum fun m=>cY (m+N)))
     _ = ((2:ℝ≥0∞)⁻¹)^N*∑' m:ℕ,((2:ℝ≥0∞)⁻¹)^m:=by
        simp_rw[pow_add,iy (((2:ℝ≥0∞)⁻¹) ^ _) (((2:ℝ≥0∞)⁻¹)^N),
        ENNReal.tsum_mul_left]
     _ = ((2:ℝ≥0∞)⁻¹)^N*2:=by rw[ENNReal.tsum_geometric]; norm_num
     _<=((2:ℝ≥0∞)⁻¹)^2*2 :=
        f4 (pow_le_pow_right_of_le_one'
         (by norm_num:(2:ℝ≥0∞)⁻¹<=1) q4) bot_le
     _ = 1/2:=by
        rw[sq,ip,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),jE,
         mT]
  have v4:fd Etail:=MeasurableSet.iInter fun _=>MeasurableSet.iInter fun _ =>
   MeasurableSet.iInter fun _=>MeasurableSet.iInter fun _ =>
    iM (mAbs (g4 _)) fM
  by_contra h0
  have hz:ad Etail=0:=mo (kD h0);have h1:=prob_add_prob_compl (μ:=ad) v4
  rw[hz,lU] at h1; rw[h1] at v; norm_num at v
 exact gj (ENNReal.mul_pos Q.ne' J.ne') (h7 ▸ j7 v0)
private noncomputable def bz (a b η x : eC) : eC := e4 ((x-(a+η))/η)*e4 ((b-η-x)/η)
private lemma dh {a b η : eC} (v : 0 ≤ a) (q : b ≤ 1) (n : 0 < η) : kM (bz a b η) /\
 (∀x,0<=bz a b η x/\bz a b η x<=1) /\
 (∀x∈Icc (a+2*η) (b-2*η),bz a b η x=1) /\
 (∀x,(x<=a+η\/b-η<=x)->bz a b η x=0):=by
 have p:∀x,(x<=a+η\/b-η<=x)->bz a b η x=0:=fun x e =>
  e.elim (fun h=>by
    unfold bz;unfold e4;rw[iB (mt (by linarith) n.le),ka])
   (fun h=>by unfold bz;unfold e4;rw[iB (mt (by linarith:b-η-x<=0) n.le),jh])
 refine⟨⟨((gl.comp ((mK.sub iX).mul iX)).mul (gl.comp ((iX.sub mK).mul iX))),?_⟩,
  fun x=>⟨gk (f1 _) (f1 _), mul_le_one₀ (gi _) (f1 _) (gi _)⟩, fun x e=>by
   unfold bz;unfold e4;rw[hQ ((lf n).mpr (by linarith[e.1])),
    hQ ((lf n).mpr (by linarith[e.2])),iH],
  p⟩
 by_cases hlt:a+η<b-η
 · have o:Function.support (bz a b η)⊆Icc (a+η) (b-η):=fun x e =>
    ⟨kD fun h=>e (p x (Or.inl h.le)),kD fun h=>e (p x (Or.inr h.le))⟩
   exact⟨HasCompactSupport.of_support_subset_isCompact iJ o,
    (closure_minimal o isClosed_Icc).trans fun x e =>
     ⟨gI v (by linarith[e.1]),gj (by linarith[e.2]) q⟩⟩
 · have w:bz a b η=0:=funext fun x =>
    p x (if h:x<=a+η then Or.inl h else Or.inr (by linarith))
   rw[w]; exact⟨HasCompactSupport.zero,by simp⟩
private lemma bK (z : gf) {ε : eC} (h8 : 0 < ε) : ∃ φ:eC->eC,kM φ/\dist (fW φ) z<ε:=by
 obtain⟨f,_,q,U⟩:=(Lp.memLp (toLp z)).exist_eLpNorm_sub_le
  (by norm_num:(2:ℝ≥0∞) ≠ ⊤) kb (by positivity:0<ε/3)
 have e:=aa q.continuous.continuousOn;have u0:dist (fW f) z<ε/2:=by
  rw[jg]; change ‖toLp (fW f)-toLp z‖<ε/2;rw[az e,nX]
  refine (jt (b:=ε/3) (by positivity) ?_).trans_lt (by linarith)
  have Y:(↑(toLp (ofLp (e.toLp f))-toLp z):eC->eC) =ᵐ[e5] (f-(toLp z:eC->eC)) :=
   (nF _ _).trans (e.coeFn_toLp.sub (EventuallyEq.refl _ _))
  rw[oB Y,oA]; exact U
 obtain⟨Cf,Z⟩:=iJ.exists_bound_of_continuousOn (s:=eE) q.continuous.continuousOn
 let B:eC:=max Cf 0+1;have N:0<B:=by dsimp only[B]; positivity
 let η:eC:=min (1/8) ((ε/(4*B))^2/4);have o:0<η:=by dsimp only[η]; positivity
 obtain⟨v,J,X,_⟩:=dh (le_refl (0:eC)) (le_refl (1:eC)) o;let φ:eC->eC:=fun x=>bz 0 1 η x*f x
 have n:kM φ :=
  ⟨v.1.mul q,v.2.1.mul_right,Set.Subset.trans (tsupport_mul_subset_left (f:=bz 0 1 η) (g:=f)) v.2.2⟩
 refine⟨φ,n,(dist_triangle (fW φ) (fW f) z).trans_lt ?_⟩
 have h7:dist (fW φ) (fW f)<ε/2:=by
  have p:=aa n.1.continuous.continuousOn
  rw[jg,<-aM p e,<-jP (gG _),aR (f:=fun x=>φ x-f x) (p.sub e)]
  have Q:∫ x,(φ x-f x)^2∂e5<=4*η*B^2:=by
   let E:Set eC:=Ioo 0 (2*η)∪Ioo (1-2*η) 1;have K:fd E:=measurableSet_Ioo.union f5
   have R:∀x∈eF,(φ x-f x)^2<=E.indicator (fun _=>B^2) x:=by
    intro x hx;by_cases hm:x∈Icc (0+2*η) (1-2*η)
    · simp only[φ,X x hm,iH,ko,ne_eq,OfNat.ofNat_ne_zero, not_false_eq_true,n3]
      exact Set.indicator_apply_nonneg fun _=>iQ B
    · have O:x∈E:=(not_and_or.mp hm).elim
       (fun h1=>Or.inl ⟨hx.1,by linarith⟩) (fun h2=>Or.inr ⟨by linarith,hx.2⟩)
      rw[kZ O];have W:|f x|<=B:=(fZ _ ▸ Z x (fY hx)).trans (by linarith[gv Cf 0])
      have h0:|bz 0 1 η x-1|<=1 := eU ⟨by linarith[(J x).1],by linarith[(J x).2]⟩
      have:|φ x-f x|<=B:=by
       dsimp only[φ]; rw[show bz 0 1 η x*f x-f x = (bz 0 1 η x-1)*f x by ring,gK]
       exact (gu (go _) h0).trans W
      exact os (by rwa[gF N])
   refine (j9 ((p.sub e).integrable_sq) ((f7 (B^2)).indicator K) ((gq f5).mono R)).trans ?_
   rw[iG K,me,gC];refine f4 ?_ (iQ B)
   have hu:e5 E<=volume (Ioo 0 (2*η))+volume (Ioo (1-2*η) 1) := (oz _ _).trans (kh (lL _ _)
     (lL _ _))
   have w:volume (Ioo 0 (2*η))+volume (Ioo (1-2*η) 1)=ofReal (4*η):=by
    rw[Real.volume_Ioo,Real.volume_Ioo, <-ENNReal.ofReal_add (by linarith[o]) (by linarith[o])]
    congr 1; ring
   exact jt (by positivity) (w ▸ hu)
  have T:4*η*B^2<=(ε/4)^2 := (f4 (f2 (ia _ _) (by norm_num)) (iQ B)).trans_eq (by field_simp[N.ne'])
  exact (ir (Q.trans T)).trans_lt (by rw[jP (by positivity)]; linarith)
 linarith
private lemma dJ (b : gf) {r : eC} (hr : 0 < r) {a : eC} (T : a ∈ eF) : 0<ad {e:af |
  fW (ac ab a e)∈fR b r}:=by
 obtain⟨g,q,v⟩:=bK b (by positivity:0<r/3);have p:ff g (eE):=q.1.continuous.continuousOn
 have h0:g 0=0:=iV fun h=>(na (0:eC)) (q.2.2 h).1
 have Z:g 1=0:=iV fun h=>(na (1:eC)) (q.2.2 h).2
 have u3:‖b-fW g‖<r/3:=by rwa[dist_comm,jg] at v
 obtain⟨Cg,u0⟩:=iJ.exists_bound_of_continuousOn p;let Bg:eC:=max Cg 1;have O:0<Bg:=gj jW (gB _ _)
 let η:eC:=min (min (a/2) ((1-a)/2)) ((r/(6*Bg))^2/2)
 have U:0<η:=lu (lu (by linarith[T.1]) (by linarith[T.2])) (by positivity)
 let f:eC->eC:=fun x=>min 1 (|x-a| / η)*g x
 have n:ff f (eE) := (ContinuousOn.inf gd ((j4.sub gd).abs.div_const η)).mul p
 have h6:f a=0:=by simp[f]
 have h8:f 0=0:=by simp[f,h0]
 have h7:f 1=0:=by simp[f,Z]
 have u4:‖fW g-fW f‖<=r/3:=by
  have K:=aa p;have N:=aa n;rw[<-aM K N];refine lK ?_ (by positivity)
  rw[aR (f:=fun x=>g x-f x) ((aa p).sub (aa n))]
  calc ∫ x,(g x-f x)^2∂e5
    _ <= ∫ x,(Ioo (a-η) (a+η)).indicator (fun _=>Bg^2) x∂e5:=by
       refine j9 (K.sub N).integrable_sq
        ((f7 _).indicator f5) ?_
       filter_upwards[gq f5] with x R
       by_cases hxa:|x-a| < η
       · have o:x∈Ioo (a-η) (a+η) :=
          ⟨by linarith[(mG hxa).1],by linarith[(mG hxa).2]⟩
         rw[iu o]
         have X:0<=min (1:eC) (|x-a| / η):=le_min zero_le_one (by positivity)
         have W:min (1:eC) (|x-a| / η)<=1:=iP _ _
         have Y:|g x|<=Bg:=(fZ (g x) ▸
          u0 x (fY R)).trans (gv _ _)
         have:|g x-f x|<=Bg:=by
          have X:0<=min (1:eC) (|x-a| / η):=le_min zero_le_one (by positivity)
          have W:min (1:eC) (|x-a| / η)<=1:=iP _ _
          have he:g x-f x=(1-min 1 (|x-a| / η))*g x:=by dsimp only[f]; ring
          rw[he,gK,f6 (by linarith)]
          exact (gu (go _) (by linarith)).trans Y
         exact os (by rwa[gF O])
       · have h1:min (1:eC) (|x-a| / η)=1 :=
          ij ((lf U).mpr (kD hxa))
         simp only[f,h1,iH,ko,n3 mJ]
         exact indicator_nonneg (fun _ _=>iQ _) x
    _<=2*η*Bg^2:=by
       rw[k7 _ f5,gC]
       refine f4 ?_ (iQ _)
       calc e5.real (Ioo (a-η) (a+η))
         _ <= volume.real (Ioo (a-η) (a+η)):=mR measure_Ioo_lt_top.ne
            (lL _ _)
         _ = 2*η:=by rw[Measure.real,Real.volume_Ioo,ix (by linarith)]; ring
    _<=(r/3)^2:=by
       have u1:η<=(r/(6*Bg))^2/2:=ia _ _;have:2*η*Bg^2<=2*((r/(6*Bg))^2/2)*Bg^2:=by gcongr
       have he:2*((r/(6*Bg))^2/2)*Bg^2=r^2/36:=by field_simp[gW O]; ring
       nlinarith[iQ r]
 refine gj (bR n h8 h7 (show 0<r/6 by positivity)) (j7 fun e w => ?_)
 have Q:‖fW (ac ab a e)-fW f‖<=r/3:=by
  have J:ff (ac ab a e) (eE) := (aj e).continuousOn.sub ((aO _:ff (ae a) (eE)).mul gd)
  rw[<-aM (aa J) (aa n)];refine aA ((aa J).sub (aa n)) (by positivity) fun x R => ?_
  change |ab e x-ae a x*ab e a-f x|<=r/3;have E:=ch T (fY R);have h1:|ab e x-f x| < r/6:=w x (fY R)
  have h2:|ab e a| < r/6:=by simpa[h6] using w a (fY T)
  have h3:|ae a x*ab e a|<=r/6:=by rw[gK,f6 E.1];exact (gu (go _) E.2).trans h2.le
  calc |ab e x-ae a x*ab e a-f x|
    _ = |(ab e x-f x) + -(ae a x*ab e a)|:=by congr 1; ring
    _<=|ab e x-f x| + |ae a x*ab e a|:=by simpa using jQ (ab e x-f x) (-(ae a x*ab e a))
    _<=r/3:=by linarith
 change dist (fW (ac ab a e)) b<r; rw[jg]
 calc ‖fW (ac ab a e)-b‖
   _ <= ‖fW (ac ab a e)-fW f‖ +
      ‖fW f-fW g‖+‖fW g-b‖:=by
      have h1:=norm_add_le (fW (ac ab a e)-fW f)
       (fW f-b)
      have h2:=norm_add_le (fW f-fW g) (fW g-b)
      simp only[sub_add_sub_cancel] at h1 h2; linarith
   _ < r/3+r/3+r/3:=by
      rw[nC (fW f)]
      have:‖fW g-b‖<r/3:=by rwa[nC]
      linarith
   _ = r:=by ring
private lemma cC {Ω : Type*} [MeasurableSpace Ω] {P : fI Ω}
 {e : Ω -> eC -> eC} (n : gX P e) {a : eC} (ha : a ∈ eF) :
 P.map (fun b=>(e b a,fW (ac e a b))) = (fy (a*(1-a)).toNNReal).prod
   (ad.map (fun b=>fW (ac ab a b))):=by
 have:fF P:=n.1;have R:ff (ae a) (eE):=aO _;have q:fe (fun b=>e b a):=n.2.2.1 a (fY ha)
 have u0:fe (fun b=>fW (ac e a b)) := ah (fun b=>(n.2.1 b).1.sub (R.mul gd))
   fun t ht=>(n.2.2.1 t ht).sub (fM.mul q)
 have Y:fe (fun b=>fW (ac ab a b)) := ah (fun b=>(aj b).continuousOn.sub (R.mul gd))
   fun t _=>(ag t).sub (fM.mul (ag a))
 have:fF (P.map (fun b=>(e b a,fW (ac e a b)))) := gx (q.prodMk u0).aemeasurable
 have:fF (ad.map (fun b=>fW (ac ab a b))) := gx Y.aemeasurable;refine lG (funext fun L => ?_)
 let o:eC:=L (1,0);let L₂:fS L2Unit:=L.comp (inr eC eC gf)
 have hL:∀(y:eC) (z:gf),L (y,z)=y*o+L₂ z:=fun y z=>by
  have h0:L (y,z)=L (y,0)+L (0,z):=by rw[<-map_add]; congr 1; ext<;>simp
  have h1:L (y,0)=L (y•((1:eC),(0:gf))):=by congr 1; exact Prod.ext (by simp) (by simp)
  rw[h0,h1,nf,gC]; rfl
 have w:∀M:ℕ, charFunDual (P.map (fun b=>(e b a,fW (bk (M+1)
   (fun j=>ac e a b ((j:eC)/(M+1:ℕ))))))) L =
  charFun (fy (a*(1-a)).toNNReal) o *
  charFunDual (ad.map (fun b=>fW (bk (M+1) (fun j=>ac ab a b ((j:eC)/(M+1:ℕ)))))) L₂:=by
  intro M;let t:Fin (M+1)->eC:=fun j=>(j:eC)/(M+1:ℕ)
  have ht:∀j,t j∈eE:=fun j =>
   ⟨by positivity,(jd (by positivity:(0:eC)<((M+1:ℕ):eC))).mpr
        (by exact_mod_cast g3 j.2)⟩
  have h8:=ct n ha ht;have J:P.map (fun b j=>ac e a b (t j)) = ad.map (fun b j=>ac ab a b (t j)):=by
   let s:Fin (M+2)->eC:=Fin.cases a t;have hs:∀i,s i∈eE:=Fin.cases (fY ha) ht;have u2:=cH (aZ n)
    (aZ ak) hs
   let Φ:(Fin 1 × Fin (M+2)->eC)->(Fin (M+1)->eC) := fun v j=>v (0,j.succ)-ae a (t j)*v (0,0)
   have U:fe Φ:=gT fun j =>
    (g4 _).sub (fM.mul (g4 _))
   have h1:=kF (Measure.map Φ) u2;rwa[jv U (gT fun p=>n.2.2.1 _ (hs p.2)),
    jv U (gT fun p=>ag _)] at h1
  let S:(Fin (M+1)->eC)->L2Unit:=fun v=>fW (bk (M+1) v)
  have T:fe S:=a4 (M+1);have h6:fe (fun b j=>ac e a b (t j)) :=
   gT fun j=>(n.2.2.1 _ (ht j)).sub (fM.mul q)
  have X:fe (fun b j=>ac ab a b (t j)) := gT fun j =>
    (ag _).sub (fM.mul (ag a))
  have h7:P.map (fun b=>(e b a,S (fun j=>ac e a b (t j)))) = (fy (a*(1-a)).toNNReal).prod
    (ad.map (fun b=>S (fun j=>ac ab a b (t j)))):=by
   have u3:P.map (fun b=>(e b a,S (fun j=>ac e a b (t j)))) =
    (P.map (fun b=>(e b a,fun j=>ac e a b (t j)))).map (Prod.map id S):=by
    rw[jv (fP.prodMap T) (q.prodMk h6)]; rfl
   rw[u3,h8,J,<-Measure.map_prod_map _ _ fP T, Measure.map_id,jv T X]; rfl
  have:fF (ad.map (fun b=>S (fun j=>ac ab a b (t j)))) := gx (T.comp X).aemeasurable
  have Z:∀y z,gE ((L (y,z):eC)*I) = gE ((o*y:eC)*I)*gE ((L₂ z:eC)*I) :=
   fun y z=>by rw[<-j5,hL]; congr 1; push_cast; ring
  rw[h7,jK,jV _ ((f7 (1:eC)).mono' (by fun_prop) (eM fun _=>kP (hX _)))];simp_rw[Z,gh,iF,<-jK]; rfl
 have hl:Tendsto (fun M:ℕ=>charFunDual (P.map (fun b=>(e b a,fW (bk (M+1)
  (fun j=>ac e a b ((j:eC)/(M+1:ℕ))))))) L) fi
  (fE (charFunDual (P.map (fun b=>(e b a,fW (ac e a b)))) L)):=by
  let φ:eC × gf->ℂ:=fun p=>gE ((L p:eC)*I)
  have N:Continuous φ:=by fun_prop
  have O:∀M:ℕ,fe (fun b=>(e b a,fW (bk (M+1) (fun j=>ac e a b ((j:eC)/(M+1:ℕ)))))):=fun M =>
   q.prodMk ((a4 (M+1)).comp (gT fun j =>
    (n.2.2.1 _ ⟨by positivity,(jd (by positivity:(0:eC)<((M+1:ℕ):eC))).mpr
                    (by exact_mod_cast g3 j.2)⟩).sub (fM.mul q)))
  have Q:∀W:Ω->eC × gf,fe W -> charFunDual (P.map W) L=∫ b,φ (W b)∂P:=fun W hW=>by
   rw[jK,gz hW.aemeasurable N.aestronglyMeasurable]
  simp_rw[Q _ (O _),Q _ (q.prodMk u0)];refine gw (fun _=>(1:eC))
   (fun M=>(N.measurable.comp (O M)).aestronglyMeasurable) (f7 1)
   (fun _=>eM fun _=>kP (hX _))
   (eM fun b=>(N.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (a0 ((n.2.1 b).1.sub (R.mul gd)))))
 have hr:Tendsto (fun M:ℕ=>charFun (fy (a*(1-a)).toNNReal) o *
  charFunDual (ad.map (fun b=>fW (bk (M+1) (fun j=>ac ab a b ((j:eC)/(M+1:ℕ)))))) L₂) fi
  (fE (charFunDual ((fy (a*(1-a)).toNNReal).prod (ad.map (fun b=>fW (ac ab a b)))) L)):=by
  have E:charFunDual ((fy (a*(1-a)).toNNReal).prod (ad.map (fun b=>fW (ac ab a b)))) L =
   charFun (fy (a*(1-a)).toNNReal) o *
   charFunDual (ad.map (fun b=>fW (ac ab a b))) L₂:=by
   rw[jK,jV _ ((f7 (1:eC)).mono' (by fun_prop) (eM fun _=>kP (hX _)))]
   have Z:∀y z,gE ((L (y,z):eC)*I) = gE ((o*y:eC)*I)*gE ((L₂ z:eC)*I) :=
    fun y z=>by rw[<-j5,hL]; congr 1; push_cast; ring
   simp_rw[Z,gh,iF,<-jK];congr 1
  rw[E];refine Tendsto.const_mul _ ?_
  let ψ:gf->ℂ:=fun z=>gE ((L₂ z:eC)*I)
  have K:Continuous ψ:=by fun_prop
  have O:∀M:ℕ,fe (fun b=>fW (bk (M+1) (fun j=>ac ab a b ((j:eC)/(M+1:ℕ))))):=fun M =>
   (a4 (M+1)).comp (gT fun j =>
    (ag _).sub (fM.mul (ag a)))
  have Q:∀W:af->gf,fe W -> charFunDual (ad.map W) L₂=∫ b,ψ (W b)∂ad:=fun W hW=>by
   rw[jK,gz hW.aemeasurable K.aestronglyMeasurable]
  simp_rw[Q _ (O _),Q _ Y];refine gw (fun _=>(1:eC))
   (fun M=>(K.measurable.comp (O M)).aestronglyMeasurable) (f7 1)
   (fun _=>eM fun _=>kP (hX _))
   (eM fun b=>(K.tendsto _).comp (a0 ((aj b).continuousOn.sub (R.mul gd))))
 simp_rw[w] at hl;exact ie hl hr
private noncomputable def ap (r : eC) (z : gf) : eC := e4 (2-2*‖z‖^2*(r^2)⁻¹)
private lemma ei {r : eC} (v : 0 < r) : jH (ap r) /\ (∀z,0<=ap r z/\ap r z<=1) /\
 (∀z,z ∉ fR (0:gf) r->ap r z=0) /\
 (∀z,‖z‖<=r/2->ap r z=1):=by
 obtain⟨C₁,K,o⟩:=ax;have q:∀z:gf,fC (ap r) ((-(4/r^2)*eX (2-2*‖z‖^2*(r^2)⁻¹)) •
   innerSL eC z) z:=fun z=>by
  have O:fC (fun w:gf=>‖w‖^2) ((2:eC)•innerSL eC z) z:=by
   have U:IsBoundedBilinearMap eC (fun p:gf × gf=>eY p.1 p.2) := isBoundedBilinearMap_inner
   have h1:fC (fun w:gf=>(w,w))
    ((ContinuousLinearMap.id eC gf).prod (ContinuousLinearMap.id eC gf)) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_id z)
   have h2:fC (fun w:gf=>‖w‖^2) ((U.deriv (z,z)).comp ((ContinuousLinearMap.id eC gf).prod
     (ContinuousLinearMap.id eC gf))) z:=by
    have W:fC ((fun p:gf × gf=>eY p.1 p.2) ∘ fun w:gf=>(w,w))
     ((U.deriv (z,z)).comp ((ContinuousLinearMap.id eC gf).prod
      (ContinuousLinearMap.id eC gf))) z :=
     HasFDerivAt.comp z (U.hasFDerivAt (z,z)) h1
    exact W.congr_of_eventuallyEq (eM fun w=>(ju w).symm)
   refine h2.congr_fderiv ?_
   ext w; simp[real_inner_comm w z,two_mul]
  have J:fC (fun w:gf=>2-2*‖w‖^2*(r^2)⁻¹) ((-(4/r^2))•innerSL eC z) z:=by
   have:=(hasFDerivAt_const (2:eC) z).sub ((O.const_mul 2).mul_const ((r^2)⁻¹))
   refine this.congr_fderiv ?_; ext w; simp[smul_eq_mul]; ring
  have N:=(((gl (n:=1)).differentiable lr).differentiableAt.hasDerivAt).comp_hasFDerivAt z J
  refine N.congr_fderiv ?_; ext w; simp[smul_eq_mul]; ring
 have T:fk (eX) := (gl (n:=2)).continuous_deriv (by norm_num)
 have e:∀z:gf,r<=‖z‖->ap r z=0:=fun z b=>by
  refine iB ?_
  have:1<=‖z‖^2*(r^2)⁻¹:=by rw[<-kf]; exact (lf (lY v)).mpr (pow_le_pow_left₀ v.le b 2)
  linarith
 refine⟨⟨fun z=>(q z).differentiableAt,?_,
  ⟨1,fun z=>by dsimp only[ap];rw[f6 (f1 _)];exact gi _⟩,
  ⟨4/r*C₁,fun z => ?_⟩⟩,
  fun z=>⟨f1 _,gi _⟩,
  fun z b=>e z (by simpa[Metric.mem_ball,dist_eq_norm] using b),
  fun z b=>hQ (by
   have:‖z‖^2/r^2<=1/4:=by rw[div_le_div_iff₀ (lY v) (by norm_num)];nlinarith[gG z]
   rw[ip,<-kf]; linarith)⟩
 · have Q:eZ (ap r)=fun z =>
    (-(4/r^2)*eX (2-2*‖z‖^2*(r^2)⁻¹))•innerSL eC z :=
    funext fun z=>(q z).fderiv
   rw[show fderiv ℝ (ap r) = _ from Q];exact (fN.mul (T.comp (by fun_prop))).smul (innerSL eC
    (E:=gf)).continuous
 · rw[(q z).fderiv,kE,fZ,oc];by_cases b:‖z‖<=r
   · rw[gK,lw,gF (by positivity)]
     calc 4/r^2 * |eX (2-2*‖z‖^2*(r^2)⁻¹)| * ‖z‖
       _ <= 4/r^2*C₁*r:=g8
          (f2 (o _) (by positivity)) b (gG z) (by positivity)
       _ = 4/r*C₁:=by field_simp[gW v]
   · push Not at b;have R:eX (2-2*‖z‖^2*(r^2)⁻¹)=0 := bN (by
       have:1<‖z‖^2/r^2 := (one_lt_div (lY v)).mpr (pow_lt_pow_left₀ b v.le mJ)
       rw[ip,<-kf]; linarith)
     rw[R,jh,l8,ka]; positivity
private lemma cM {μ : fI gf} (z2 : jD μ) {h : eC -> eC} (hh : gs h)
 (z5 : ¬ EqOn h 0 (eE)) {r : eC} (hr : 0 < r) (M : eC) :
 ∃F:gf->eC,jH F/\(∀z,0<=F z/\F z<=1) /\ (∀z,z ∉ fR (0:gf) r->F z=0)/\M < |ik μ h F|:=by
 classical
 have v8:μ=ad.map (fun e=>fW (fun x=>|ab e x|)) :=
  reflectedBrownianBridgeLaw_exists_unique.unique z2 ⟨af,inferInstance,ad,ab,ak,rfl⟩
 rw[v8];let Ω:=af; let P:fI Ω:=ad; let β:Ω->eC->eC:=ab;have w:gX P β:=ak;have:fF P:=w.1
 let Z:Ω->L2Unit:=fun e=>fW (fun x=>|β e x|)
 have v5:fe Z:=ah (fun e=>(w.2.1 e).1.abs) fun t ht=>mAbs (w.2.2.1 t ht)
 obtain⟨p,o,v6,q2⟩:=ei hr;obtain⟨Cχ,v0⟩:=p.2.2.2;let Y:eC:=max Cχ 0;let p₀:eC:=(ad {e:af |
  ∀t∈eE,|ab e t-0| < r/4}).toReal
 have u2:0<p₀:=oh (bR gd rfl rfl (by positivity:0<r/4)).ne' (jo _ _);have p2:∀a∈eF,p₀ <=
  ∫ e,ap r (fW (fun x=>|ac ab a e x|))∂ad:=by
  intro a T;let q1:Set af:={e | ∀t∈eE,|ab e t-0| < r/4}
  have x0:∀e∈q1,ap r (fW (fun x=>|ac ab a e x|))=1:=by
   intro e v3;refine q2 _ ?_
   have X:ff (ac ab a e) (eE) := (aj e).continuousOn.sub ((aO _:ff (ae a) (eE)).mul gd);rw[bq X]
   refine aA (aa X) (by positivity) fun x hx => ?_
   have hb:=ch T (fY hx);have h1:|ab e x|<=r/4:=by simpa using (v3 x (fY hx)).le
   have h2:|ab e a|<=r/4:=by simpa using (v3 a (fY T)).le
   calc |ab e x-ae a x*ab e a|
     _ <= |ab e x| + ae a x * |ab e a|:=by
        simpa[abs_mul,abs_of_nonneg hb.1] using
         abs_sub (ab e x) (ae a x*ab e a)
     _<=r/4+1*(r/4):=kh h1 (g8 hb.2 h2 (go _) zero_le_one)
     _ = r/2:=by ring
  have u4:fe (fun e=>fW (fun x=>|ac ab a e x|)) := ah (fun e=>((aj e).continuousOn.sub
     ((aO _:ff (ae a) (eE)).mul gd)).abs)
    fun t _=>mAbs ((ag t).sub (fM.mul (ag a)))
  have x3:fb (fun e =>
   ap r (fW (fun x=>|ac ab a e x|))) ad :=
   (f7 (1:eC)).mono' (p.1.continuous.measurable.comp u4).aestronglyMeasurable
    (eM fun e=>by rw[fZ,f6 (o _).1]; exact (o _).2)
  let E₁:Set af := {e | 1<=ap r (fW (fun x=>|ac ab a e x|))};have y8:fd E₁ :=
   iM fM (p.1.continuous.measurable.comp u4)
  have p6:ad q1<=∫⁻ e,ofReal (ap r (fW (fun x=>|ac ab a e x|)))∂ad :=
   calc ad q1<=ad E₁:=j7 fun e v3=>(x0 e v3).ge
     _ = ∫⁻ _ in E₁,(1:ℝ≥0∞)∂ad:=by simp
     _<=∫⁻ e in E₁,ofReal
        (ap r (fW (fun x=>|ac ab a e x|)))∂ad :=
        setLIntegral_mono_ae (p.1.continuous.measurable.comp u4).ennreal_ofReal.aemeasurable
         (eM fun e (v3:1<=_)=>ENNReal.one_le_ofReal.mpr v3)
     _<=_:=lintegral_mono' lW kj
  rw[<-gY x3 (eM fun e=>(o _).1)] at p6;exact jt (iq fun e=>(o _).1) p6
 have u1:∀(S:Finset eC) (hS:(S:Set eC)⊆eF) {a:eC} (J:a∈S), Tendsto (fun η:eC=>η⁻¹*∫ e,
   ap r (Z e)*eX (|β e a| / η) * ∏ b∈S.erase a,e4 (|β e b| / η)∂P) (eO)
   (fE (√(2/π)/√(a*(1-a)) * ∫ e,ap r (fW (fun x=>|ac ab a e x|))∂ad)):=by
  intro S hS a J;have T:=hS J;let ca:eC:=√(2/π)/√(a*(1-a))
  let Wp:Ω->eC:=fun e=>ap r (fW (fun x=>|ac β a e x|))
  have X:ff (ae a) (eE):=by
   unfold ae gg bridgeCov;exact (((fO.min fN).continuousOn).sub (j4.mul gd)).div_const _
  have u4:fe (fun e:Ω=>fW (ac β a e)) := ah (fun e=>(w.2.1 e).1.sub (X.mul gd))
    fun t ht=>(w.2.2.1 t ht).sub (fM.mul (w.2.2.1 a (fY T)))
  have w4:Wp=fun e=>ap r (bh (fW (ac β a e))) :=
   funext fun e=>kF (ap r) (aQ (aa ((w.2.1 e).1.sub (X.mul gd)))).symm
  have p9:fe Wp := w4 ▸ ((p.1.continuous.comp bb).measurable.comp u4);obtain⟨v1,_,h8⟩:=ax
  have q6:fk (eX) := (gl (n:=2)).continuous_deriv (by norm_num)
  have q5:∀ η:eC,fe (fun e:Ω=>eX (|β e a| / η)) :=
   fun η=>q6.measurable.comp ((mAbs (w.2.2.1 a (fY T))).div_const η)
  have p8:∀ η:eC,fe (fun e:Ω =>
   ∏ b∈S.erase a,e4 (|β e b| / η)) :=
   fun η=>iE _ fun b hb=>
    fL.measurable.comp ((mAbs (w.2.2.1 b (fY (hS (iY hb))))).div_const η)
  have u3:Tendsto (fun η:eC=>η⁻¹*∫ e,eX (|β e a| / η)∂P) (eO) (fE ca):=by
   simpa[ca,Real.sqrt_div zero_le_two] using bX w {a} (by simpa using T) (Finset.mem_singleton_self
    a)
  have w3:=bX w S hS J;have v7:∀u8 u7:gf,|ap r u8-ap r u7|<=Y*‖u8-u7‖ := fun u8 u7=>by
    simpa[Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
     (s:=univ) (C:=Y) (fun z _=>p.1 z)
     (fun z _=>(v0 z).trans (gv _ _)) convex_univ (n5 u7) (n5 u8)
  have p1:‖fW (ae a)‖<=1 := aA (aa X) zero_le_one fun x hx=>by
    unfold ae gg bridgeCov;rw[abs_div,gF (g5 T.1 (eN T.2)), jd (g5 T.1 (eN T.2))];by_cases hxa:x<=a
    · rw[ij hxa,f6 (by nlinarith[hx.1,T.2])]; nlinarith[hx.1,T.2]
    · rw[iR (mm hxa),f6 (by nlinarith[hx.2,T.1])];nlinarith[hx.2,T.1]
  have m2:Tendsto (fun η:eC=>η⁻¹*∫ e,(ap r (Z e)-Wp e) * eX (|β e a| / η) *
   ∏ b∈S.erase a,e4 (|β e b| / η)∂P) (eO) (fE 0) :=
   squeeze_zero_norm' (a:=fun η=>Y*η * (η⁻¹*∫ e,eX (|β e a| / η)∂P))
    (Eventually.mono i5 fun η (v4:0<η)=>by
    rw[fZ,gK,gF (eQ v4)];have c2:|∫ e,(ap r (Z e)-Wp e)*eX (|β e a| / η) *
     ∏ b∈S.erase a,e4 (|β e b| / η)∂P| <=
     ∫ e,Y*η*eX (|β e a| / η)∂P:=by
     refine gQ.trans (gH (eM fun _=>go _) ((au (f:=fun e=>eX (|β e a| / η))
       (q5 η).aestronglyMeasurable v1
       (eM fun _=>h8 _)).const_mul _)
      (eM fun e => ?_))
     dsimp only;by_cases hle:|β e a|<=η
     · rw[gK,gK,f6 (av _), f6 (g7 fun _ _=>f1 _)];have z3:‖Z e-fW (fun x=>|ac β a e x|)‖<=η:=by
        have h1:=dH (fW (β e)) (fW (ac β a e));rw[aQ (aa (w.2.1 e).1), aQ (f:=ac β a e)
          (aa ((w.2.1 e).1.sub (X.mul gd))),
         <-aM (f:=β e) (g:=ac β a e) (aa (w.2.1 e).1) (aa ((w.2.1 e).1.sub (X.mul gd))),
         show fW (fun x=>β e x-ac β a e x)=β e a•fW (ae a) by
          rw[<-ay _ (aa X)];exact aC fun x _=>by dsimp only[ac]; ring,
         kE,fZ] at h1
        exact h1.trans ((f9 (go _) p1).trans hle)
       exact (f9 (gk (go _) (av _)) (ii (fun _ _=>f1 _) fun _ _=>gi _)).trans (f4 ((v7 _ _).trans
         (f2 z3 (gB _ _)))
         (av _))
     · simp[bl ((one_le_div v4).mpr (le_of_not_ge hle))]
    refine (f2 c2 (eR v4.le)).trans_eq ?_
    rw[gh]; ring)
   (by simpa using ((tendsto_id.mono_left l0).const_mul Y).mul u3)
  have m1:Tendsto (fun η:eC=>η⁻¹*∫ e,Wp e*eX (|β e a| / η) *
   ((∏ b∈S.erase a,e4 (|β e b| / η))-1)∂P) (eO) (fE 0) :=
   squeeze_zero_norm' (a:=fun η =>
    (η⁻¹*∫ e,eX (|β e a| / η)∂P) - η⁻¹*∫ e,eX (|β e a| / η) * ∏ b∈S.erase a,e4 (|β e b| / η)∂P)
    (Eventually.mono i5 fun η (v4:0<η)=>by
    rw[fZ,gK,gF (eQ v4)];have q4:=au (μ:=P) (f:=fun e=>eX (|β e a| / η))
     (q5 η).aestronglyMeasurable v1 (eM fun _=>h8 _)
    have y3:=au (μ:=P) (f:=fun e=>eX (|β e a| / η) * ∏ b∈S.erase a,e4 (|β e b| / η))
     ((q5 η).mul (p8 η)).aestronglyMeasurable v1
     (eM fun _=>by
      rw[gK,f6 (g7 fun _ _=>f1 _)];exact (f9 (go _) (ii (fun _ _=>f1 _)
        fun _ _=>gi _)).trans (h8 _))
    refine (f2 (gQ.trans (gH (eM fun _=>go _) (q4.sub y3) (eM fun e => ?_))) (eR v4.le)).trans_eq
     (by rw[integral_sub' q4 y3,mul_sub])
    dsimp only;have y2:∏ b∈S.erase a,e4 (|β e b| / η)<=1 := ii (fun _ _=>f1 _) fun _ _=>gi _
    rw[gK,gK,f6 (o _).1, f6 (av _),kJ (m6 y2), neg_sub,Pi.sub_apply,<-mul_one_sub];exact f4
     (gu (av _) (o _).2) (iw y2))
   (by simpa only[ca,ko] using u3.sub w3)
  have w1:∀ η:eC,η⁻¹*∫ e,Wp e*eX (|β e a| / η)∂P =
   (η⁻¹*∫ e,eX (|β e a| / η)∂P)*∫ e,Wp e∂P:=fun η=>by
   have x4:=cC w T;let g1:eC->eC:=fun y=>eX (|y| / η)
   let g2:gf->eC:=fun z=>ap r (bh z)
   have q9:fe g1:=q6.measurable.comp ((mAbs fP).div_const η)
   have q8:fe g2:=(p.1.continuous.comp bb).measurable;have c1:∫ e,Wp e*eX (|β e a| / η)∂P =
    ∫ e,g1 (β e a)*g2 (fW (ac β a e))∂P :=
    gb (eM fun e=>by dsimp only[g1,g2,Wp];rw[aQ (f:=ac β a e) (aa ((w.2.1 e).1.sub (X.mul gd))),iy])
   have m3:∫ e,g2 (fW (ac β a e))∂P=∫ e,Wp e∂P :=
    gb (eM fun e=>by dsimp only[g2,Wp]; rw[aQ (f:=ac β a e) (aa ((w.2.1 e).1.sub (X.mul gd)))])
   have x6:∫ x,g1 x∂fy (a*(1-a)).toNNReal = ∫ e,eX (|β e a| / η)∂P:=by
    have h1:P.map (fun e=>β e a)=fy (a*(1-a)).toNNReal := b2 w (fY T)
    rw[<-h1,gz (w.2.2.1 a (fY T)).aemeasurable q9.aestronglyMeasurable]
   have x5:∫ z,g2 z∂ad.map (fun e=>fW (ac ab a e)) = ∫ e,Wp e∂P :=
    (gz u4.aemeasurable q8.aestronglyMeasurable).trans m3
   have x2:∫ e,g1 (β e a)*g2 (fW (ac β a e))∂P = (∫ e,eX (|β e a| / η)∂P)*∫ e,Wp e∂P :=
    (gz ((w.2.2.1 a (fY T)).prodMk u4).aemeasurable (f:=fun q:eC × gf=>g1 q.1*g2 q.2)
     ((q9.comp je).mul (q8.comp i8)).aestronglyMeasurable).symm.trans
     (by rw[x4,oo (f:=g1) (g:=g2),x6,x5])
   rw[c1,x2,<-ip]
  have z9:Tendsto (fun η:eC=>η⁻¹*∫ e,Wp e*eX (|β e a| / η)∂P) (eO) (fE (ca*∫ e,Wp e∂P)) :=
   (u3.mul_const _).congr fun η=>(w1 η).symm
  have p4:=(m2.add m1).add z9;rw[lU,lU] at p4;refine p4.congr' (Eventually.mono i5 fun η _ => ?_)
  have h6:∀(u v:Ω->eC),fe u->fe v -> (∀e,|u e|<=2/\|v e|<=1) ->
   fb (fun e=>u e*eX (|β e a| / η)*v e) P :=
   fun u v hu hv x9=>au (μ:=P) ((hu.mul (q5 η)).mul hv).aestronglyMeasurable (2*v1) (eM fun e=>by
     rw[gK,gK];exact (f9 (by positivity) (x9 e).2).trans (g8 (x9 e).1 (h8 _) (go _) ks))
  have u9:∀e,0<=∏ b∈S.erase a,e4 (|β e b| / η) /\ ∏ b∈S.erase a,e4 (|β e b| / η)<=1 := fun e=>ci _ _
  have y5:=h6 (fun e=>ap r (Z e)-Wp e) _ ((p.1.continuous.measurable.comp v5).sub p9) (p8 η) fun e
   =>
   ⟨eU ⟨by linarith[(o (Z e)).1,(o (fW (fun x=>|ac β a e x|))).2],
            by linarith[(o (Z e)).2,(o (fW (fun x=>|ac β a e x|))).1]⟩,
    (f6 (u9 e).1).trans_le (u9 e).2⟩
  have y4:=h6 Wp (fun e=>(∏ b∈S.erase a,e4 (|β e b| / η))-1) p9 ((p8 η).sub fM) fun e =>
   ⟨(f6 (o _).1).trans_le ((o _).2.trans kb), eU ⟨by linarith[(u9 e).1],by linarith[(u9 e).2]⟩⟩
  have he:fb (fun e=>Wp e*eX (|β e a| / η)) P:=by
   simpa using h6 _ (fun _=>1) p9 fM fun e =>
    ⟨(f6 (o _).1).trans_le ((o _).2.trans kb),by norm_num⟩
  have hi:(∫ e,(ap r (Z e)-Wp e)*eX (|β e a| / η) * ∏ b∈S.erase a,e4 (|β e b| / η)∂P) +
   (∫ e,Wp e*eX (|β e a| / η) * ((∏ b∈S.erase a,e4 (|β e b| / η))-1)∂P) +
   (∫ e,Wp e*eX (|β e a| / η)∂P) =
   ∫ e,ap r (Z e)*eX (|β e a| / η) * ∏ b∈S.erase a,e4 (|β e b| / η)∂P:=by
   have e1:=(i9 y5 y4).symm;have d2:=(i9 (f:=fun e=>(ap r (Z e)-Wp e) * eX (|β e a| / η) *
    ∏ b∈S.erase a,e4 (|β e b| / η) +
    Wp e*eX (|β e a| / η) *
    ((∏ b∈S.erase a,e4 (|β e b| / η))-1)) (y5.add y4) he).symm
   exact (congrArg (· + _) e1).trans (d2.trans (gb (eM fun _=>by ring)))
  dsimp only; rw[<-n8,<-n8,hi]
 obtain⟨c,d,E,hc,q6,hd,u5,p5⟩ := bn hh.1.continuous.continuousOn hh.2.1 hh.2.2 z5
 let C_rem:eC:=Y*‖fW h‖+‖fW (e0 h)‖;let K:eC:=max M 0+C_rem+2;obtain⟨N,hN⟩:=kl (K/(2*√(2/π)*E*p₀))
 have e2:K<(N:eC)*(2*√(2/π)*E*p₀) := (div_lt_iff₀ (by positivity)).mp hN;let S:=ce c d N
 obtain⟨p7,O,Q⟩:=cu hc q6 hd N;let target:eC:=∑ a∈S,h a*(√(2/π)/√(a*(1-a)) *
  ∫ e,ap r (fW (fun x=>|ac ab a e x|))∂ad)
 have u0:K < |target|:=by
  have p3:∀a∈S,2*√(2/π)*E*p₀ <=
   |h a| * (√(2/π)/√(a*(1-a)) * ∫ e,ap r (fW (fun x=>|ac ab a e x|))∂ad):=by
   intro a J;have T:=Q J;have z8:E<=|h a|:=by
    rcases p5 with hp | hn
    · exact (hp a (O J)).trans (jX _)
    · exact (by linarith[hn a (O J)]:E<=-h a).trans (nM _)
   have hk:√(a*(1-a))<=1/2:=by
    rw[<-jP (by norm_num:(0:eC)<=1/2)];exact ir (by nlinarith[iQ (a-1/2)])
   have x7:2*√(2/π) <= √(2/π)/√(a*(1-a)):=by
    rw[le_div_iff₀ (eS (g5 T.1 (eN T.2)))];have:0<=√(2/π):=eP _;nlinarith
   calc 2*√(2/π)*E*p₀
     _ = E*(2*√(2/π)*p₀):=by ring
     _<=|h a| * (√(2/π)/√(a*(1-a)) *
        ∫ e,ap r (fW (fun x=>|ac ab a e x|))∂ad) :=
        g8 z8 (g8 x7 (p2 a T) u2.le (by positivity))
         (by positivity) (go _)
  refine gj e2 ?_
  rcases p5 with hp | hn
  · refine (gO ?_ (jX target))
    calc (N:eC)*(2*√(2/π)*E*p₀)
      _ = ∑ _a∈S,(2*√(2/π)*E*p₀):=by rw[jI,p7,km]
      _<=target:=gR fun a J=>by
         have:=p3 a J
         rwa[gF (gj u5 (hp a (O J)))] at this
  · refine (gO ?_ (nM target))
    have:target<=-((N:eC)*(2*√(2/π)*E*p₀)):=by
     calc target<=∑ _a∈S,-(2*√(2/π)*E*p₀) :=
           gR fun a J=>by
            have:=p3 a J
            rw[kC (gI (hn a (O J)) (neg_neg_of_pos u5)),
             nv] at this
            linarith
       _ = _:=by rw[jI,p7,km]; ring
    linarith
 have v9:Tendsto (fun η:eC=>∑ a∈S,h a*(η⁻¹*∫ e, ap r (Z e)*eX (|β e a| / η) *
   ∏ b∈S.erase a,e4 (|β e b| / η)∂P)) (eO) (fE target) :=
  kt S fun a J=>(u1 S Q J).const_mul (h a)
 obtain⟨η,w8,y7⟩:=((v9.norm.eventually (nh u0)).and i5).exists
 have p0:=b4 (P:=P) (η:=η) (R:=fun e x=>|β e x|) (W:=ap r)
  (fun e=>(w.2.1 e).1.abs) v5 p.1.continuous
  (fun z=>(f6 (o z).1).trans_le (o z).2) hh (fun _ T=>Q T)
 obtain⟨δ,u6,_⟩:=((p0.norm.eventually (nh (by
  rwa[fZ]))).and i5).exists
 let G:gf->eC:=gD S η δ;have h0:jH G := ao (zZ (aF S η δ));have U:=aY S η δ
 let F:gf->eC:=fun z=>G z*ap r z
 have h7:∀z,fC F (G z•eZ (ap r) z+ap r z•eZ G z) z:=fun z =>
  (h0.1 z).hasFDerivAt.mul (p.1 z).hasFDerivAt
 obtain⟨CG1,w0⟩:=h0.2.2.2;have q0:jH F:=by
  refine⟨fun z=>(h7 z).differentiableAt,?_,
   ⟨1,fun z=>by
    dsimp only[F]; rw[f6 (gk (U z).1 (o z).1)];exact mul_le_one₀ (U z).2 (o z).1 (o z).2⟩,
   ⟨Y+max CG1 0,fun z=>by
    rw[(h7 z).fderiv];refine (norm_add_le _ _).trans ?_
    rw[kE,kE,fZ,fZ, f6 (U z).1,f6 (o z).1];exact kh ((gu (gG _) (U z).2).trans (gO (v0 z) (gv _ _)))
     ((gu (gG _) (o z).2).trans (gO (w0 z) (gv _ _)))⟩⟩
  rw[show fderiv ℝ F=fun z=>G z•fderiv ℝ (ap r) z +
   ap r z•fderiv ℝ G z from funext fun z=>(h7 z).fderiv]
  exact (h0.1.continuous.smul p.2.1).add (p.1.continuous.smul h0.2.1)
 refine⟨F,q0,fun z=>⟨gk (U z).1 (o z).1, mul_le_one₀ (U z).2 (o z).1 (o z).2⟩,
  fun z hz=>by simp[F,v6 z hz],?_⟩
 unfold ik ibpfBoundary;have v2:(∫ z,eZ F z (fW h)∂P.map Z) + (∫ z,F z*eY (fW (e0 h)) z∂P.map Z) =
  (∫ e,ap r (Z e)*eZ G (Z e) (fW h)∂P) +
  ((∫ e,G (Z e)*eZ (ap r) (Z e) (fW h)∂P) + (∫ e,F (Z e)*eY (fW (e0 h)) (Z e)∂P)):=by
  rw[gz (f:=fun z:gf=>eZ F z (fW h)) v5.aemeasurable (((apply eC eC (fW h)).continuous.comp
    q0.2.1).aestronglyMeasurable),
   gz (f:=fun z:gf=>F z*eY (fW (e0 h)) z) v5.aemeasurable
    ((q0.1.continuous.mul (fN.inner fO)).aestronglyMeasurable)]
  have z4:(fun e=>eZ F (Z e) (fW h)) = fun e=>G (Z e)*eZ (ap r) (Z e) (fW h) +
    ap r (Z e)*eZ G (Z e) (fW h):=by
   ext e; unfold eZ; rw[(h7 (Z e)).fderiv]; simp[smul_eq_mul]
  have q4:fb (fun e=>G (Z e)*eZ (ap r) (Z e) (fW h)) P := (f7 (Y*‖fW h‖)).mono'
    ((h0.1.continuous.mul ((apply eC eC (fW h)).continuous.comp
     p.2.1)).measurable.comp v5).aestronglyMeasurable
    (eM fun e=>by
     rw[fZ,gK,f6 (U _).1];exact (gu (go _) (U _).2).trans ((lj _ _).trans
       (f4 (gO (v0 _) (gv _ _)) (gG _))))
  have z7:fb (fun e=>ap r (Z e)*eZ G (Z e) (fW h)) P := (f7 (max CG1 0*‖fW h‖)).mono'
    ((p.1.continuous.mul ((apply eC eC (fW h)).continuous.comp
     h0.2.1)).measurable.comp v5).aestronglyMeasurable
    (eM fun e=>by
     rw[fZ,gK,f6 (o _).1];exact (gu (go _) (o _).2).trans ((lj _ _).trans
       (f4 (gO (w0 _) (gv _ _)) (gG _))))
  rw[z4,i9 q4 z7]; ring
 rw[v2];have y1:|∫ e,G (Z e)*eZ (ap r) (Z e) (fW h)∂P| <= Y*‖fW h‖:=by
  refine (fZ _ ▸ ms _).trans ?_
  calc ∫ e,‖G (Z e)*eZ (ap r) (Z e) (fW h)‖∂P
    _ <= ∫ _:Ω,Y*‖fW h‖∂P:=gH
       (eM fun _=>gG _) (f7 _)
       (eM fun e=>by
        change ‖_‖<=_; rw[fZ,gK,f6 (U _).1]
        exact (gu (go _) (U _).2).trans
         ((lj _ _).trans
          (f4 (gO (v0 _) (gv _ _)) (gG _))))
    _ = Y*‖fW h‖:=by simp
 have y0:|∫ e,F (Z e)*eY (fW (e0 h)) (Z e)∂P| <= ‖fW (e0 h)‖:=by
  have q3:∫ e,‖Z e‖∂P<=1:=by
   have x8:∀e,‖Z e‖=‖fW (β e)‖:=fun e=>bq (w.2.1 e).1
   simp_rw[x8];refine (bw (bE w) (a7 w).1 (fun _=>gG _)).trans ?_
   rw[(a7 w).2]; exact kk (by norm_num)
  refine (fZ _ ▸ ms _).trans ?_
  calc ∫ e,‖F (Z e)*eY (fW (e0 h)) (Z e)‖∂P
    _ <= ∫ e,‖fW (e0 h)‖*‖Z e‖∂P:=gH
       (eM fun _=>gG _)
       (((bE w).congr (eM fun e =>
        (bq (w.2.1 e).1).symm)).const_mul _)
       (eM fun e=>by
        change ‖_‖<=_; rw[fZ,gK,f6
         (gk (U _).1 (o _).1)]
        exact (gu (go _)
         (mul_le_one₀ (U _).2 (o _).1 (o _).2)).trans (iD _ _))
    _ = ‖fW (e0 h)‖*∫ e,‖Z e‖∂P:=gh _ _
    _<=‖fW (e0 h)‖:=f9 (gG _) q3
 rw[fZ] at u6;have w9:=nB ((∫ e,ap r (Z e)*eZ G (Z e) (fW h)∂P) +
   ((∫ e,G (Z e)*eZ (ap r) (Z e) (fW h)∂P) + (∫ e,F (Z e)*eY (fW (e0 h)) (Z e)∂P)))
  ((∫ e,G (Z e)*eZ (ap r) (Z e) (fW h)∂P) + (∫ e,F (Z e)*eY (fW (e0 h)) (Z e)∂P))
 rw[add_sub_cancel_right] at w9;have x1:=(jQ _ _).trans (kh y1 y0)
 have e3:K-C_rem=max M 0+2:=by dsimp only[K]; ring
 have hl:|∫ e,G (Z e)*eZ (ap r) (Z e) (fW h)∂P + ∫ e,F (Z e)*eY (fW (e0 h)) (Z e)∂P|<=C_rem:=x1
 have z6:K < |∫ e,ap r (Z e)*eZ G (Z e) (fW h)∂P|:=by simpa[Real.norm_eq_abs] using u6
 set Ig:=∫ e,ap r (Z e)*eZ G (Z e) (fW h)∂P;set Ic:=∫ e,G (Z e)*eZ (ap r) (Z e) (fW h)∂P
 set Id:=∫ e,F (Z e)*eY (fW (e0 h)) (Z e)∂P;have h1:|Ig|<=|Ig+(Ic+Id)| + (|Ic| + |Id|):=by
  have T:=jQ (Ig+(Ic+Id)) (-(Ic+Id));rw[add_neg_cancel_right,lw] at T
  exact T.trans (ns (jQ Ic Id) _)
 have h2:|Ig+Ic+Id| = |Ig+(Ic+Id)|:=by rw[add_assoc]
 linarith[gv M 0,h1,h2,y1,y0,z6,e3]
/-! ### Part 4.4: Fractional-Holder `C_b^α(L^2(0,1))` Blow-Up (`0<=α<2/5`) and Theorem 5 -/
private lemma cV (p : ℕ) : ∃K:eC,0<K/\∀v:eC,0<=v -> fb (fun y:eC=>y^(2*p)) (fy v.toNNReal) /\
  ∫ y:eC,y^(2*p)∂fy v.toNNReal<=K*v^p:=by
 have n:fb (fun z:eC=>z^(2*p)) (fy 1):=by
  rcases oe p with rfl | hp
  · simp
  · have w:=memLp_id_gaussianReal (μ:=(0:eC)) (v:=(1:ℝ≥0)) ((2*p:ℕ):ℝ≥0)
    exact (w.integrable_norm_pow (p:=2*p) (by positivity)).congr (eM fun z=>by
     simpa[Real.norm_eq_abs] using Even.pow_abs ⟨p,by ring⟩ z)
 let K:eC:=max 1 (∫ z:eC,z^(2*p)∂fy 1);refine⟨K,gj jW (gv _ _),fun v q => ?_⟩
 have b:fy v.toNNReal = (fy 1).map (fun z:eC=>√v*z):=by
  dsimp[fy];rw[gaussianReal_map_const_mul];congr 1
  · ring
  · apply Subtype.ext;simp[Real.coe_toNNReal v q,Real.sq_sqrt q]
 have e:fb (fun y:eC=>y^(2*p)) (fy v.toNNReal):=by
  rw[b,fb,hD (kq (2*p)).aestronglyMeasurable (by fun_prop)]
  have o:((fun y:eC=>y^(2*p)) ∘ fun z:eC=>√v*z) = fun z=>v^p*z^(2*p):=by
   ext z; change (√v*z)^(2*p) = _; rw[la,pow_mul,hH q]
  rw[o]; exact n.const_mul _
 refine⟨e,?_⟩
 rw[b,gz (by fun_prop) (kq (2*p)).aestronglyMeasurable]
 have o:(fun z:eC=>(√v*z)^(2*p))=fun z=>v^p*z^(2*p):=by ext z; rw[la,pow_mul,hH q]
 simp_rw[o,gh,iy (v^p)];exact f4 (gB _ _) (ok q p)
private lemma ds {a δ : eC} (N : 0 < δ) (U : 0 < a - δ) (T : a + δ < 1) {p : ℕ} (_hp : 1 ≤ p)
 {g : eC -> eC} (hg : ff g (eE)) (K : ∀ x ∈ eE, 0 ≤ g x) :
 (∫ x,f8 a δ x*g x∂e5)^(2*p) <= ∫ x,f8 a δ x*(g x)^(2*p)∂e5:=by
 let m:eC:=∫ x,f8 a δ x*g x∂e5;have Q:0<=m:=integral_nonneg_of_ae (by
  filter_upwards[gq f5] with x hx
  exact gk (a6 a δ x) (K x (fY hx)))
 have E:∀u:eC,0<=u -> m^(2*p)+((2*p:ℕ):eC)*m^(2*p-1)*(u-m)<=u^(2*p):=by
  intro u hu;have n:∀s t:eC,0<=s->s<=t -> ((2*p:ℕ):eC)*s^(2*p-1)<=((2*p:ℕ):eC)*t^(2*p-1) :=
   fun s t Z O=>f2 (pow_le_pow_left₀ Z O _) (jl _)
  rcases ky m u with hmu | hum
  · have J:u^(2*p)-m^(2*p) = ∫ t in m..u,((2*p:ℕ):eC)*t^(2*p-1) := (gS
      (fun t _=>hasDerivAt_pow (2*p) t)
      ((fN.mul (kq _)).intervalIntegrable m u)).symm
    have Y:((2*p:ℕ):eC)*m^(2*p-1)*(u-m) <= ∫ t in m..u,((2*p:ℕ):eC)*t^(2*p-1):=by
     have W:((2*p:ℕ):eC)*m^(2*p-1)*(u-m) = ∫ _ in m..u,((2*p:ℕ):eC)*m^(2*p-1):=by simp; ring
     rw[W];exact jf hmu iT ((fN.mul (kq _)).intervalIntegrable m u) fun t ht=>n m t Q ht.1
    linarith
  · have J:m^(2*p)-u^(2*p) = ∫ t in u..m,((2*p:ℕ):eC)*t^(2*p-1) := (gS
      (fun t _=>hasDerivAt_pow (2*p) t)
      ((fN.mul (kq _)).intervalIntegrable u m)).symm
    have X:∫ t in u..m,((2*p:ℕ):eC)*t^(2*p-1) <= ((2*p:ℕ):eC)*m^(2*p-1)*(m-u):=by
     have W:((2*p:ℕ):eC)*m^(2*p-1)*(m-u) = ∫ _ in u..m,((2*p:ℕ):eC)*m^(2*p-1):=by simp; ring
     rw[W];exact jf hum ((fN.mul (kq _)).intervalIntegrable u m)
      iT fun t ht=>n t m (gO hu ht.1) ht.2
    linarith
 have w:=aD a δ;have o:fb (f8 a δ) e5:=w.integrable kb;have q:fb (fun x=>f8 a δ x*g x) e5 :=
  w.integrable_mul (aa hg)
 have v:fb (fun x=>f8 a δ x*(g x)^(2*p)) e5 := w.integrable_mul (aa (hg.pow (2*p)))
 let b:eC:=((2*p:ℕ):eC)*m^(2*p-1);have e:∫ x,f8 a δ x*(m^(2*p)+b*(g x-m))∂e5 = m^(2*p):=by
  have R:(fun x=>f8 a δ x*(m^(2*p)+b*(g x-m))) = fun x=>(m^(2*p)-b*m)*f8 a δ x+b*(f8 a δ x*g x):=by
   ext x; ring
  rw[R,i9 (o.const_mul _) (q.const_mul _),gh, gh,aW N U T];change (m^(2*p)-b*m)*1+b*m=m^(2*p); ring
 rw[<-e];refine j9 ((o.const_mul (m^(2*p)-b*m)).add (q.const_mul b)
  |>.congr (eM fun x=>by dsimp only[Pi.add_apply]; ring)) v ?_
 filter_upwards[gq f5] with x hx
 exact f2 (E (g x) (K x (fY hx))) (a6 a δ x)
private lemma co {p : ℕ} (hp : 1 ≤ p) {K : eC}
 (hK : ∀ v : eC, 0 ≤ v -> fb (fun y : eC => y ^ (2 * p)) (fy v.toNNReal) ∧
  ∫ y : eC, y ^ (2 * p) ∂fy v.toNNReal ≤ K * v ^ p)
 {a b δ u : eC} (ha : a ∈ eF) (hb : b ∈ eF)
 (Q : 0 < δ) (u6 : 0 < b - δ) (u5 : b + δ < 1) (hu : 0 < u) :
 ad.real {e:af | u<∫ x,f8 b δ x *
  |ac ab a e x-ac ab a e b|∂e5} <=
  K*(δ/u^2)^p:=by
 have v0:=ak;let R:af->eC->eC:=fun e x =>
  ac ab a e x-ac ab a e b
 have w:∀x∈eF,|x-b|<=δ -> ∃v:eC,0<=v/\v<=δ/\ad.map (fun e=>R e x)=fy v.toNNReal:=by
  intro x Z h8;let s:Fin 3->eC:=![a,x,b];have hs:∀i,s i∈eE:=Fin.cases (fY ha)
   (Fin.cases (fY Z) (Fin.cases (fY hb) fun i=>Fin.elim0 i))
  let c:Fin 3->eC:=![ae a b-ae a x,1,-1];let v:eC:=∑ i,∑ j,c i*c j*gg (s i) (s j)
  have X:0<=v:=br c hs;have v9:(fun e=>R e x)=fun e=>∑ i,c i*ab e (s i):=by
   ext e; simp[Fin.sum_univ_three,c,s,R,ac]; ring
  have h6:v<=δ:=by
   have u7:0<a*(1-a):=g5 ha.1 (eN ha.2);have p6:gg a a=a*(1-a):=by simp[bridgeCov]; ring
   have v1:gg x x=x*(1-x):=by simp[bridgeCov]; ring
   have p5:gg b b=b*(1-b):=by simp[bridgeCov]; ring
   have q0:v=(gg x x-2*gg x b+gg b b) - (gg x a-gg b a)^2/(a*(1-a)):=by
    have p4:c 0=ae a b-ae a x:=rfl;have U:gg a x=gg x a:=bW a x;have W:gg a b=gg b a:=bW a b
    have T:gg b x=gg x b:=bW b x;have p3:c 1=1:=rfl; have p2:c 2 = -1:=rfl
    have v5:s 0=a:=rfl; have v4:s 1=x:=rfl; have v3:s 2=b:=rfl
    simp only[v,Fin.sum_univ_three,Fin.isValue,p4,p3,p2,v5,v4,v3, p6,ae,U,W,T]
    have hap':a-a^2≠0:=by nlinarith[u7]
    field_simp[gW u7,hap']; ring
   have q1:0<=(gg x a-gg b a)^2/(a*(1-a)):=by positivity
   have q2:gg x x-2*gg x b+gg b b =
    |x-b| * (1 - |x-b|):=by
    rw[v1,p5,gg];rcases ky x b with hle | hle
    · unfold bridgeCov;rw[ij hle,kJ (by linarith)]; ring
    · unfold bridgeCov;rw[iR hle,f6 (by linarith)]; ring
   have h1:|x-b| * (1 - |x-b|)<=|x-b| := f9 (go _) (by linarith[go (x-b)]);linarith
  exact⟨v,X,h6,by rw[v9]; exact v0.2.2.2 3 c s hs⟩
 let I:af->eC:=fun e=>∫ x,f8 b δ x * |R e x|∂e5
 have v6:ff (ae a) (eE):=aO _;have o:∀e,ff (R e) (eE):=fun e =>
  ((aj e).continuousOn.sub (v6.mul gd)).sub gd
 have O:∀x∈eE,fe (fun e=>R e x):=fun x _ =>
  ((ag x).sub (fM.mul (ag a))).sub ((ag b).sub (fM.mul (ag a)))
 have p7:fe I:=by
  have u0:=aX o O;have p0:fe (fun q:af × eC =>
   f8 b δ q.2 * |if q.2∈eF then R q.1 q.2 else 0|) :=
   ((by
    have:f8 b δ=fun x=>(δ*g0)⁻¹*j2 ((x-b)/δ):=by ext x; simp[mollifier,Q]
    rw[this]; exact fN.mul (bm.continuous.comp (by fun_prop))
    : fk (f8 b δ)).measurable.comp i8).mul (mAbs u0)
  have p1:I=fun e=>∫ x,f8 b δ x *
   |if x∈eF then R e x else 0|∂e5:=by
   ext e; refine gb ?_
   filter_upwards[gq f5] with x Z; simp[Z]
  rw[p1];exact (StronglyMeasurable.integral_prod_right p0.stronglyMeasurable).measurable
 have u1:∫⁻ e,ofReal ((I e)^(2*p))∂ad <= ofReal (K*δ^p):=by
  have u0:=aX o O;let G:af × eC->ℝ≥0∞:=fun q =>
   ofReal (f8 b δ q.2 * (if q.2∈eF then R q.1 q.2 else 0)^(2*p))
  have p8:fe G:=((((by
   have:f8 b δ=fun x=>(δ*g0)⁻¹*j2 ((x-b)/δ):=by ext x; simp[mollifier,Q]
   rw[this]; exact fN.mul (bm.continuous.comp (by fun_prop))
   : fk (f8 b δ)).measurable.comp i8).mul
   (u0.pow_const (2*p)))).ennreal_ofReal
  calc ∫⁻ e,ofReal ((I e)^(2*p))∂ad
    _ <= ∫⁻ e,(∫⁻ x,G (e,x)∂e5)∂ad:=lintegral_mono fun e=>by
       have hj:=ds Q u6 u5 hp (o e).abs (fun _ _=>go _)
       have hi:fb (fun x=>f8 b δ x * |R e x| ^ (2*p)) e5 :=
        (aD b δ).integrable_mul (aa ((o e).abs.pow (2*p)))
       refine (iz hj).trans ?_
       rw[gY hi
        (eM fun x=>gk (a6 b δ x) (by positivity))]
       refine om ?_
       filter_upwards[gq f5] with x Z
       dsimp only[G]; rw[jN Z,Even.pow_abs ⟨p,by ring⟩]
    _ = ∫⁻ x,(∫⁻ e,G (e,x)∂ad)∂e5 :=
       lintegral_lintegral_swap p8.aemeasurable
    _<=∫⁻ x,ofReal (f8 b δ x*(K*δ^p))∂e5:=by
       refine om ?_
       filter_upwards[gq f5] with x Z
       by_cases h8:|x-b|<=δ
       · obtain⟨v,X,v2,h0⟩:=w x Z h8
         obtain⟨n,h7⟩:=hK v X
         have u3:=O x (fY Z)
         have J:fb (fun e=>(R e x)^(2*p)) ad:=by
          rw[<-h0] at n
          exact (hD (kq _).aestronglyMeasurable
           u3.aemeasurable).mp n
         simp only[G,jN Z]
         rw[<-gY (J.const_mul _)
          (eM fun e=>gk (a6 b δ x)
           (Even.pow_nonneg ⟨p,by ring⟩ _)),
          gh,
          <-gz u3.aemeasurable (kq _).aestronglyMeasurable,h0]
         have Y:0<=K:=by
          have:=(hK 1 zero_le_one).2
          have v7:0<=∫ y:eC,y^(2*p)∂fy (1:eC).toNNReal :=
           iq fun y=>Even.pow_nonneg ⟨p,by ring⟩ y
          simpa using v7.trans this
         exact iz (f2
          (h7.trans (f2 (pow_le_pow_left₀ X v2 p) Y))
          (a6 b δ x))
       · have v8:=aV Q (mm h8)
         simp[G,v8]
    _ = ofReal (K*δ^p):=by
       have Y:0<=K*δ^p:=by
        have:=(iq fun y:eC=>Even.pow_nonneg ⟨p,by ring⟩ y).trans
         (hK 1 zero_le_one).2
        have q3:0<=K:=by simpa using this
        positivity
       rw[<-gY
        (((aD b δ).integrable kb).mul_const _)
        (eM fun x=>gk (a6 b δ x) Y),
        iF,aW Q u6 u5,iH]
 have E:ofReal (u^(2*p))*ad {e | u<I e} <= ofReal (K*δ^p):=by
  calc ofReal (u^(2*p))*ad {e | u<I e}
    _ = ∫⁻ _ in {e | u<I e},ofReal (u^(2*p))∂ad:=by simp
    _<=∫⁻ e in {e | u<I e},ofReal ((I e)^(2*p))∂ad :=
       md (p7.pow_const _).ennreal_ofReal fun e (u9:u<I e) =>
        iz (pow_le_pow_left₀ hu.le u9.le _)
    _<=_:=(lintegral_mono' lW kj).trans u1
 have u4:0<u^(2*p):=pow_pos hu _;have N:=mR ENNReal.ofReal_ne_top E;have Y:0<=K:=by
  have:=(iq fun y:eC=>Even.pow_nonneg ⟨p,by ring⟩ y).trans (hK 1 zero_le_one).2;simpa using this
 rw[ENNReal.toReal_mul,ix u4.le, ix (by positivity)] at N
 have u2:ad.real {e | u<I e}<=K*δ^p/u^(2*p) := (le_div_iff₀' u4).mpr N
 exact u2.trans_eq (by rw[mul_div_assoc,pow_mul,nd])
private lemma c9 (N : ℕ) : ∑ m∈e8 N,(√((m:eC)+1))⁻¹<=2*√(N:eC):=by
 induction N with
 | zero=>simp
 | succ m ih =>
  rw[g6,Nat.cast_succ];have n:0<√((m:eC)+1):=eS (by positivity);have b:2*√(m:eC)+(√((m:eC)+1))⁻¹ <=
   2*√((m:eC)+1):=by
   rw[<-le_sub_iff_add_le',inv_le_iff_one_le_mul₀' n];have o:(2*√((m:eC)+1)-2*√(m:eC)) *
    √((m:eC)+1) =
    2*((m:eC)+1-√(m:eC)*√((m:eC)+1)):=by
    have:=kN (show (0:eC)<=(m:eC)+1 by positivity);linarith[show (2*√((m:eC)+1)-2*√(m:eC)) *
     √((m:eC)+1)=2*(√((m:eC)+1)*√((m:eC)+1)) -
     2*(√(m:eC)*√((m:eC)+1)) by ring]
   have e:√(m:eC)*√((m:eC)+1)<=(m:eC)+1/2:=by
    rw[<-i3 (jl m)];exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith[jl (α:=eC) m]⟩
   linarith
  linarith
private lemma da {S : Finset eC} {η δ C₁ : eC} (J : 0 < η) (K : 0 < δ) (u1 : 0 ≤ C₁)
 (O : ∀ x, |eX x| ≤ C₁)
 (Y : ∀ a ∈ S, ∀ b ∈ S, a ≠ b -> 2 * δ ≤ |a - b|)
 {α : eC} (W : 0 < α) (U : α ≤ 1) :
 let L:eC:=(C₁+1)*(√2/g0)*√((S.card:eC)+1) / (η*√δ);let A:eC:=max 1 (L^α)
 HasHolderBoundL2 α 1 (fun z=>A⁻¹*gD S η δ z):=by
 classical
 intro L A;have p:0<L:=by
  have:=bG;dsimp only[L]; positivity
 have u0:1<=A:=gv _ _;have o:0<A:=gj jW u0;have N:∀a∈S,∀b∈S,a≠b ->
  eY (fW (f8 a δ)) (fW (f8 b δ))=0:=by
  intro a T b R Q;rw[aq (aD a δ) (aD b δ)];refine integral_eq_zero_of_ae (eM fun x => ?_)
  by_cases hxa:δ<=|x-a|
  · change f8 a δ x*f8 b δ x=0;rw[aV K hxa,ka]
  · have u3:δ<=|x-b|:=by
     have h2:=Y a T b R Q;have u6:|a-b|<=|x-a| + |x-b|:=by
      calc |a-b| = |(a-x)+(x-b)|:=by congr 1; ring
        _<=|a-x| + |x-b|:=jQ _ _
        _ = |x-a| + |x-b|:=by rw[nD]
     linarith
    change f8 a δ x*f8 b δ x=0;rw[aV K u3,jh]
 have h6:∀z:gf,‖eZ (gD S η δ) z‖<=L:=fun z=>by
  unfold eZ; rw[(bQ S η δ z).fderiv];let coeff:eC->eC:=fun a =>
   η⁻¹*eX (eY (fW (f8 a δ)) z/η) * ∏ b∈S.erase a,e4 (eY (fW (f8 b δ)) z/η)
  let v:L2Unit:=∑ a∈S,coeff a•fW (f8 a δ)
  have h7:(∑ a∈S,coeff a•innerSL eC (fW (f8 a δ)))=innerSL eC v:=by ext w; simp[v,smul_eq_mul]
  change ‖∑ a∈S,coeff a•innerSL eC (fW (f8 a δ))‖<=L;rw[h7,oc];refine lK ?_ p.le
  have X:‖v‖^2=∑ a∈S,(coeff a)^2*‖fW (f8 a δ)‖^2:=by
   rw[<-ju];simp only[v,inner_sum,sum_inner,k4,mz];simp only[conj_trivial]
   refine ga rfl fun a T => ?_
   rw[jR a]
   · rw[ju]; ring
   · intro b R Q; dsimp only[eY] at N;rw[N b R a T Q]; ring
   · intro h; exact absurd T h
  rw[X];have u5:∀a∈S,|coeff a|<=(C₁+1)/η:=fun a _=>by
   dsimp only[coeff];rw[gK,gK,gF (eQ J), f6 (g7 fun _ _=>f1 _)]
   calc η⁻¹ * |eX (eY (fW (f8 a δ)) z/η)| *
         ∏ b∈S.erase a,e4 (eY (fW (f8 b δ)) z/η)
     _ <= η⁻¹*(C₁+1)*1:=g8
        (f2
         (by linarith[O (eY (fW (f8 a δ)) z/η)])
         (eR J.le))
        (ii (fun _ _=>f1 _)
         (fun _ _=>gi _))
        (g7 fun _ _=>f1 _) (by positivity)
     _ = (C₁+1)/η:=by ring
  have u2:=bG
  calc ∑ a∈S,(coeff a)^2*‖fW (f8 a δ)‖^2
    _ <= ∑ _a∈S,((C₁+1)/η)^2*(√2/(g0*√δ))^2 :=
       gR fun a T=>g8
        (os ((u5 a T).trans_eq (gF (lv (by linarith) J)).symm))
        (pow_le_pow_left₀ (gG _) (df K) 2)
        (iQ _) (iQ _)
    _ = (S.card:eC)*(((C₁+1)/η)^2 *
       (√2/(g0*√δ))^2):=by
       rw[jI,km]
    _<=((S.card:eC)+1)*(((C₁+1)/η)^2 *
       (√2/(g0*√δ))^2) :=
       f4 (by linarith) (by positivity)
    _ = L^2:=by
       dsimp only[L]
       have u4:=bG
       have Z:0<√δ:=eS K
       have h1:(√((S.card:eC)+1))^2=(S.card:eC)+1 :=
        hH (by positivity)
       field_simp[J.ne',u4.ne',Z.ne']; rw[h1]
 refine⟨fun z => ?_,fun n e => ?_⟩
 · have R:=aY S η δ z;rw[gK,gF (eQ o),f6 R.1];exact (f9 (eR o.le) R.2).trans
    (inv_le_one_of_one_le₀ u0)
 · by_cases hd0:‖n-e‖=0
   · rw[sub_eq_zero.mp (norm_eq_zero.mp hd0),ko,l8]; positivity
   have h8:0<‖n-e‖:=lt_of_le_of_ne (gG _) (Ne.symm hd0);have q:|gD S η δ n-gD S η δ e|<=L*‖n-e‖:=by
    have:=Convex.norm_image_sub_le_of_norm_fderiv_le (s:=univ)
     (fun z _=>(bQ S η δ z).differentiableAt)
     (fun z _=>h6 z) convex_univ (n5 e) (n5 n)
    rwa[fZ] at this
   have E:|gD S η δ n-gD S η δ e|<=1:=by
    have h1:=aY S η δ n;have h2:=aY S η δ e;exact eU ⟨by linarith,by linarith⟩
   have h0:|gD S η δ n-gD S η δ e| <= L^α*‖n-e‖^α:=by
    rw[<-Real.mul_rpow p.le h8.le];by_cases hle1:L*‖n-e‖<=1
    · refine q.trans ?_
      conv_lhs=>rw[<-mD (L*‖n-e‖)]
      exact Real.rpow_le_rpow_of_exponent_ge (g5 p h8) hle1 U
    · push Not at hle1;exact E.trans (Real.one_le_rpow hle1.le W.le)
   dsimp only; rw[<-mul_sub,gK,gF (inv_pos.mpr o),iH]
   calc A⁻¹ * |gD S η δ n-gD S η δ e|
     _ <= A⁻¹*(L^α*‖n-e‖^α) :=
        f2 h0 (eR o.le)
     _ = (A⁻¹*L^α)*‖n-e‖^α:=by ring
     _<=1*‖n-e‖^α:=f4
        ((inv_mul_le_iff₀ o).mpr (by rw[jE]; exact gB _ _)) (by positivity)
     _ = ‖n-e‖^α:=iH _
private lemma ep {c d : eC} (N : 0 < c) (K : d < 1)
 {a x b : eC} (E : a ∈ Icc c d) (J : x ∈ eE) (O : b ∈ eE) :
 |ae a x-ae a b|<=|x-b| / (min c (1-d))^2:=by
 let _:=J; let _:=O;let m:eC:=min c (1-d);have q:0<m:=lu N (eN K);have p:m<=a:=(iP _ _).trans E.1
 have w:m<=1-a:=(ia _ _).trans (by linarith[E.2])
 have n:m^2<=a*(1-a):=by rw[sq]; exact g8 p w q.le (by linarith)
 have e:0<a/\a<1:=⟨gj q p,by linarith⟩;have v:|gg x a-gg b a|<=|x-b|:=by
  unfold gg bridgeCov;by_cases hxa:x<=a
  · by_cases hba:b<=a
    · rw[ij hxa,ij hba, show x-x*a-(b-b*a)=(1-a)*(x-b) by ring,
       gK,gF (eN e.2)]
      exact gu (go _) (by linarith[e.1])
    · push Not at hba;rw[ij hxa,iR hba.le,kJ (by linarith:x-b<=0),abs_le]
      exact⟨by nlinarith[e.1,e.2],by nlinarith[e.1,e.2]⟩
  · push Not at hxa;by_cases hba:b<=a
    · rw[iR hxa.le,ij hba,f6 (by linarith:0<=x-b),abs_le]
      exact⟨by nlinarith[e.1,e.2],by nlinarith[e.1,e.2]⟩
    · push Not at hba;rw[iR hxa.le,iR hba.le, show a-x*a-(a-b*a) = -(a*(x-b)) by ring,
       lw,gK,gF e.1]
      exact gu (go _) e.2.le
 unfold ae;rw[<-sub_div,abs_div,gF (gj (lY q) n)];have o:0<a*(1-a):=gj (lY q) n
 exact (kL v o.le).trans (kT (go _) (lY q) n)
private lemma dK (N k : ℕ) : ∑ j∈(e8 N).erase k,(√|(j:eC)-(k:eC)|)⁻¹ <= 4*√(N:eC):=by
 have v:(e8 N).erase k = ((e8 N).filter (· < k))∪((e8 N).filter (k < ·)):=by
  ext j; simp only[Finset.mem_erase,iv,Finset.mem_union,jn];omega
 have w:Disjoint ((e8 N).filter (· < k)) ((e8 N).filter (k < ·)) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2=>by omega
 rw[v,Finset.sum_union w];have hL:∑ j∈(e8 N).filter (· < k),(√|(j:eC)-(k:eC)|)⁻¹ <= 2*√(N:eC):=by
  by_cases hkN:k<=N
  · have h1:∑ j∈(e8 N).filter (· < k),(√|(j:eC)-(k:eC)|)⁻¹ = ∑ m∈e8 k,(√((m:eC)+1))⁻¹ :=
     Finset.sum_bij (fun j _=>k-1-j) (fun j o=>by simp only[jn,iv] at o ⊢; omega)
      (fun q e p b _=>by simp only[jn] at e b; omega)
      (fun m E=>⟨k-1-m, by simp only[jn,iv] at E ⊢; omega,
       by simp only[iv] at E; omega⟩)
      (fun j o=>by
       simp only[jn] at o;have J:(j:eC)<(k:eC):=nK o.2
       have n:(((k-1-j)+1+j:ℕ):eC)=(k:eC):=by exact_mod_cast (show (k-1-j)+1+j=k by omega)
       rw[show |(j:eC)-(k:eC)| = ((k-1-j:ℕ):eC)+1 by
        rw[kC (by linarith)]; push_cast at n; linarith])
    rw[h1];exact (kn (Finset.range_mono hkN) fun _ _ _=>by positivity).trans (c9 N)
  · have h1:∑ j∈(e8 N).filter (· < k),(√|(j:eC)-(k:eC)|)⁻¹ = ∑ i∈e8 N,(√((((i+(k-N):ℕ):eC))+1))⁻¹ :=
     Finset.sum_bij (fun j _=>k-1-j-(k-N)) (fun j o=>by simp only[jn,iv] at o ⊢; omega)
      (fun q e p b _=>by simp only[jn,iv] at e b; omega)
      (fun i K=>⟨k-1-(i+(k-N)), by simp only[jn,iv] at K ⊢; omega,
       by simp only[iv] at K; omega⟩)
      (fun j o=>by
       simp only[jn,iv] at o;have J:(j:eC)<(k:eC):=nK o.2;have Q:(k-1-j-(k-N))+(k-N)+1+j=k:=by omega
       have n:((((k-1-j-(k-N))+(k-N)+1+j:ℕ):eC))=(k:eC):=by exact_mod_cast Q
       rw[show |(j:eC)-(k:eC)| = ((((k-1-j-(k-N))+(k-N):ℕ):eC))+1 by
        rw[kC (by linarith)]; push_cast at n ⊢; linarith])
    rw[h1];exact (gR fun i _=>inv_anti₀ (by positivity)
                                      (ir (by push_cast; linarith[jl (α:=eC) (k-N)]))).trans
                                      (c9 N)
 have hR:∑ j∈(e8 N).filter (k < ·),(√|(j:eC)-(k:eC)|)⁻¹ <= 2*√(N:eC):=by
  have h1:∑ j∈(e8 N).filter (k < ·),(√|(j:eC)-(k:eC)|)⁻¹ = ∑ m∈e8 (N-(k+1)),(√((m:eC)+1))⁻¹:=by
   refine Finset.sum_bij (fun j _=>j-k-1) (fun j o=>by simp only[jn,iv] at o ⊢; omega)
    (fun q e p b h=>by simp only[jn] at e b; omega)
    (fun m E=>⟨m+k+1,by simp only[jn,iv] at E ⊢; omega,
     by omega⟩)
    (fun j o=>by
     simp only[jn] at o;have O:(k:eC)<(j:eC):=nK o.2
     have n:(((j-k-1)+1+k:ℕ):eC)=(j:eC):=by exact_mod_cast (show (j-k-1)+1+k=j by omega)
     rw[show |(j:eC)-(k:eC)| = ((j-k-1:ℕ):eC)+1 by rw[gF (by linarith)]; push_cast at n; linarith])
  rw[h1];exact (kn (Finset.range_mono (Nat.sub_le N (k+1))) fun _ _ _=>by positivity).trans (c9 N)
 linarith
private lemma dP {μ : fI gf} (h7 : jD μ) {h : eC -> eC} (_hh : gs h)
 {N : ℕ} {pt : ℕ -> eC} (q : fV pt)
 {η δ δ₀ q_lb : eC} (h8 : 0 < η) (o : 0 < δ₀) (hq : 0 < q_lb)
 (O : (∀ k < N, δ₀ / 2 ≤ eY (fW (f8 (pt k) δ)) (fW h)) ∨
  (∀ k < N, δ₀ / 2 ≤ -eY (fW (f8 (pt k) δ)) (fW h)))
 (w : ∀ k < N, q_lb ≤ η⁻¹ * ∫ ω, eX (eY (fW (f8 (pt k) δ)) (fW fun t => |ab ω t|) / η) *
  ∏ b ∈ ((e8 N).image pt).erase (pt k), e4 (eY (fW (f8 b δ)) (fW fun t => |ab ω t|) / η) ∂ad)
 (Y : ‖fW (e0 h)‖ ≤ ((δ₀ / 2) * q_lb / 2) * (N : eC)) :
 ((δ₀/2)*q_lb/2)*(N:eC) <=
  |ik μ h (gD ((e8 N).image pt) η δ)|:=by
 let S:Finset eC:=(e8 N).image pt;let Z:af->L2Unit:=fun ω=>fW fun t=>|ab ω t|
 have W:=ak;have p:fe Z:=ah (fun ω=>(aj ω).continuousOn.abs) (fun t _=>mAbs (ag t))
 have J:μ=ad.map Z := (reflectedBrownianBridgeLaw_exists_unique.choose_spec.2 μ h7).trans
   (reflectedBrownianBridgeLaw_exists_unique.choose_spec.2 _ ⟨af,inferInstance,ad,ab,W,rfl⟩).symm
 have K:fk (eX) := (gl (n:=2)).continuous_deriv (by norm_num);obtain⟨U,_,Q⟩:=ax;have X:=ao
  (zZ (aF S η δ))
 have u5:fk (fun z:gf=>eZ (gD S η δ) z (fW h)) := (apply eC eC (fW h)).continuous.comp X.2.1
 let e:eC->af->eC:=fun a ω =>
  eX (eY (fW (f8 a δ)) (Z ω)/η) * ∏ b∈S.erase a,e4 (eY (fW (f8 b δ)) (Z ω)/η)
 have u0:∀a:eC,fb (e a) ad:=fun a =>
  (f7 U).mono' (((K.comp ((fN.inner fO).div_const η)).measurable.comp p).mul (iE _ fun b _ =>
     (fL.comp ((fN.inner fO).div_const η)).measurable.comp p)).aestronglyMeasurable
   (eM fun ω=>by
    dsimp only[e]; rw[fZ,gK, f6 (g7 fun _ _=>f1 _)];exact (f9 (go _) (ii (fun _ _=>f1 _)
      (fun _ _=>gi _))).trans (Q _))
 have h6:∀a:eC,0<=η⁻¹*∫ ω,e a ω∂ad:=fun a =>
  gk (eR h8.le) (iq fun ω =>
   gk (av _) (g7 fun _ _=>f1 _))
 have v:∫ ω,eZ (gD S η δ) (Z ω) (fW h)∂ad = ∑ k∈e8 N,eY (fW (f8 (pt k) δ)) (fW h) *
   (η⁻¹*∫ ω,e (pt k) ω∂ad):=by
  have u4:(fun ω=>eZ (gD S η δ) (Z ω) (fW h)) = fun ω=>∑ a∈S,(eY (fW (f8 a δ)) (fW h)*η⁻¹)*e a ω :=
   funext fun ω=>by
    unfold eZ; rw[cg]; exact ga rfl fun a _=>by
     dsimp only[e]; ring
  rw[u4,iZ S fun a _=>(u0 a).const_mul _, nt (fun i _ j _ u3=>q u3)]
  exact ga rfl fun k _=>by rw[gh]; ring
 have T:(δ₀/2*q_lb)*(N:eC) <=
  |∫ ω,eZ (gD S η δ) (Z ω) (fW h)∂ad|:=by
  rw[v];rcases O with hp | hn
  · refine gO ?_ (jX _)
    calc (δ₀/2*q_lb)*(N:eC)=∑ _k∈e8 N,(δ₀/2*q_lb):=by
          rw[jI,k6,km]; ring
      _<=_:=gR fun k R=>g8 (hp k (eV R))
         (w k (eV R)) hq.le
         (gO (i0 o).le (hp k (eV R)))
  · refine gO ?_ (nM _)
    rw[<-lm]
    calc (δ₀/2*q_lb)*(N:eC)=∑ _k∈e8 N,(δ₀/2*q_lb):=by
          rw[jI,k6,km]; ring
      _<=_:=gR fun k R=>by
         rw[<-nv]
         exact g8 (hn k (eV R))
          (w k (eV R)) hq.le (by linarith[o,hn k (eV R)])
 have h0:|∫ ω,gD S η δ (Z ω) * eY (fW (e0 h)) (Z ω)∂ad| <= ‖fW (e0 h)‖:=by
  have E:=aU ⟨af,inferInstance,ad,ab,W,rfl⟩;have:fF (Measure.map Z ad):=E.1
  have u1:fb (fun ω=>‖Z ω‖) ad:=by
   simpa only[Function.comp_def] using (hD jF.aestronglyMeasurable p.aemeasurable).mp E.2.2.1
  have u2:∫ ω,‖Z ω‖∂ad<=1:=by
   rw[<-gz (f:=fun z:gf=>‖z‖) p.aemeasurable jF.aestronglyMeasurable]
   exact (bw E.2.2.1 E.2.1 fun _=>gG _).trans (by rw[E.2.2.2]; exact kk (by norm_num))
  refine gQ.trans ((gH (eM fun _=>go _) (u1.const_mul ‖fW (e0 h)‖) (eM fun ω => ?_)).trans
    (by rw[gh]
        exact f9 (gG _) u2))
  have hb:=aY S η δ (Z ω);dsimp only; rw[gK,f6 hb.1];exact (gu (go _) hb.2).trans (iD _ _)
 rw[J]; unfold ik ibpfBoundary;rw[gz p.aemeasurable u5.aestronglyMeasurable,
  gz (f:=fun z=>gD S η δ z * eY (fW (e0 h)) z) p.aemeasurable
   (X.1.continuous.mul (fN.inner fO)).aestronglyMeasurable]
 have u6:=abs_sub_le (∫ ω,eZ (gD S η δ) (Z ω) (fW h)∂ad) (∫ ω,eZ (gD S η δ) (Z ω) (fW h)∂ad +
   ∫ ω,gD S η δ (Z ω)*eY (fW (e0 h)) (Z ω)∂ad)
  0
 set A:=∫ ω,eZ (gD S η δ) (Z ω) (fW h)∂ad;set B:=∫ ω,gD S η δ (Z ω) * eY (fW (e0 h)) (Z ω)∂ad
 have ha:=jQ (A+B) (-B);rw[add_neg_cancel_right,lw] at ha;linarith
private lemma ec {a : eC} (J : a ∈ eF) {n : eC × gf -> eC}
 (e : fk n) {C : eC} (p : ∀ q, |n q| ≤ C) :
 ∫ b,n (ab b a,fW (ac ab a b))∂ad = ∫ y:eC,fJ (a*(1-a)).toNNReal y *
   (∫ b,n (y,fW (ac ab a b))∂ad):=by
 have E:=ak;have o:0<a*(1-a):=g5 J.1 (eN J.2);have v:(a*(1-a)).toNNReal≠0:=(js o).ne'
 have w:fe (fun b=>fW (ac ab a b)) := ah (fun b=>(aj b).continuousOn.sub ((aO a).mul gd))
   (fun t _=>(ag t).sub (fM.mul (ag a)))
 have h1:∫ b,n (ab b a,fW (ac ab a b))∂ad = ∫ q,n q∂((fy (a*(1-a)).toNNReal).prod
   (ad.map fun b=>fW (ac ab a b))):=by
  rw[<-cC E J, gz ((ag a).prodMk w).aemeasurable e.aestronglyMeasurable]
 rw[h1,jV n ((f7 C).mono' e.aestronglyMeasurable (eM fun q=>(fZ _).trans_le (p q))), iU v]
 refine gb (eM fun y => ?_)
 dsimp only; rw[gC,gz (f:=fun z=>n (y,z)) w.aemeasurable
  (e.comp (fN.prodMk fO)).aestronglyMeasurable]
private lemma ez {a u₀ r₀ η pdf_lb m : eC} (R : a ∈ eF) (n : 0 < r₀) (N : 0 < η) (Q : 0 ≤ m)
 {o : eC × gf -> eC} (p : fk o) (b : ∀ q, 0 ≤ o q)
 {C : eC} (v : ∀ q, o q ≤ C)
 (E : ∀ y ∈ Icc ((u₀ - r₀) * η) ((u₀ + r₀) * η), pdf_lb ≤ fJ (a * (1 - a)).toNNReal y)
 (K : ∀ y ∈ Icc ((u₀ - r₀) * η) ((u₀ + r₀) * η), m ≤ ∫ e, o (y, fW (ac ab a e)) ∂ad) :
 (2*r₀*η)*(pdf_lb*m) <= ∫ y:eC,fJ (a*(1-a)).toNNReal y * (∫ e,o (y,fW (ac ab a e))∂ad):=by
 have _:=R;have O:fe (fun e=>fW (ac ab a e)) := ah (fun e=>(aj e).continuousOn.sub ((aO a).mul gd))
   (fun t _=>(ag t).sub (fM.mul (ag a)))
 let J:Set eC:=Icc ((u₀-r₀)*η) ((u₀+r₀)*η);have w:fb (fun y:eC=>fJ (a*(1-a)).toNNReal y *
  (∫ e,o (y,fW (ac ab a e))∂ad)) volume :=
  ((kK 0 (a*(1-a)).toNNReal).mul_const C).mono' (((by unfold fJ gaussianPDFReal; fun_prop :
          fk (fJ (a*(1-a)).toNNReal)).measurable).mul
          (StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_left
           (f:=fun e y=>o (y,fW (ac ab a e)))
           ((p.comp (iW.prodMk ig)).measurable.comp
            (O.prodMap fP)).stronglyMeasurable))).aestronglyMeasurable
   (eM fun y=>by
    rw[fZ,gK,f6 (gL _ _ _), f6 (iq fun _=>b _)];refine f2 ?_ (gL _ _ _)
    exact (gH (eM fun _=>b _) (f7 C) (eM fun _=>v _)).trans_eq (by simp))
 calc (2*r₀*η)*(pdf_lb*m)
   _ = ∫ y:eC,J.indicator (fun _=>pdf_lb*m) y:=by
      rw[k7 _ ja,gC,Measure.real,
       nH,ix (by linarith[g5 n N])]; ring
   _<=_:=ly
      ((ln (hs:=l1.ne)).integrable_indicator ja)
      w fun y=>by
       by_cases hy:y∈J
       · rw[iu hy]
         exact g8 (E y hy) (K y hy) Q (gL _ _ _)
       · rw[ho hy]
         exact gk (gL _ _ _) (iq fun _=>b _)
private lemma dL {a u₀ r₀ η pdf_lb m₀ : eC} (K : a ∈ eF) (v : 0 < r₀) (E : 0 < η) (w : 0 < m₀)
 {J : eC × gf -> eC} (n : fk J) (p : ∀ q, 0 ≤ J q)
 {C : eC} (o : ∀ q, |J q| ≤ C)
 (b : ∀ y ∈ Icc ((u₀ - r₀) * η) ((u₀ + r₀) * η), pdf_lb ≤ fJ (a * (1 - a)).toNNReal y)
 (e : ∀ y ∈ Icc ((u₀ - r₀) * η) ((u₀ + r₀) * η), m₀ / 2 ≤ ∫ ω, J (y, fW (ac ab a ω)) ∂ad) :
 r₀*pdf_lb*m₀ <= η⁻¹*∫ ω,J (ab ω a,fW (ac ab a ω))∂ad:=by
 rw[ec K n o];have h1:=ez K v E (i0 w).le n p (fun q=>(jX _).trans (o q)) b e
 calc r₀*pdf_lb*m₀=η⁻¹*((2*r₀*η)*(pdf_lb*(m₀/2))):=by
       field_simp[E.ne']
   _<=_:=f2 h1 (eR E.le)
private lemma dC {a b δ : eC} (J : a ∈ eF) (p : 0 < δ) : fe (fun e:af=>∫ x,f8 b δ x *
  |ac ab a e x-ac ab a e b|∂e5):=by
 have v:ff (ae a) (eE):=by
  unfold ae gg bridgeCov;exact ContinuousOn.div (by fun_prop) gd fun _ _=>(g5 J.1 (eN J.2)).ne'
 have n:=ag a;let o:af->eC->eC:=fun e x =>
  ac ab a e x-ac ab a e b
 have h2:fe (fun q:af × eC =>
  if q.2∈eF then o q.1 q.2 else 0) :=
  aX (X:=o) (fun e=>((aj e).continuousOn.sub (v.mul gd)).sub gd)
   (fun x _=>((ag x).sub (fM.mul n)).sub ((ag b).sub (fM.mul n)))
 have E:fk (f8 b δ):=by
  have:f8 b δ=fun x=>(δ*g0)⁻¹*j2 ((x-b)/δ):=by ext x; simp[mollifier,p]
  rw[this]; exact fN.mul (bm.continuous.comp (by fun_prop))
 have N:=(StronglyMeasurable.integral_prod_right' (ν:=e5)
  ((E.measurable.comp i8).mul (mAbs h2)).stronglyMeasurable).measurable
 have w:(fun e=>∫ x,f8 b δ x *
  |ac ab a e x-ac ab a e b|∂e5) =
  fun e=>∫ x,f8 b δ x * |if x∈eF then o e x else 0|∂e5 :=
  funext fun e=>gb ((gq f5).mono fun x K=>by dsimp only[o]; rw[jN K])
 rw[w]; exact N
private lemma dY {c d : eC} (hc : 0 < c) (Q : c < d) (hd : d < 1)
 {N k : ℕ} (hN : 0 < N) (hk : k < N) :
 let m_end:=min c (1-d);let n:=√(m_end*(d-c))/100;let K:=n/(N:eC)
 let b:ℕ->eC:=fun j=>c+((j:eC)+1/2)/(N:eC)*(d-c)
 ad.real (⋃ j∈(e8 N).erase k, {R:af | |ac ab (b k) R (b j)| < 3*K})<=1/4:=by
 intro m_end n K b;have o:0<m_end:=lu hc (eN hd);have J:(0:eC)<N:=by exact_mod_cast hN
 have u1:0<n:=by dsimp only[n]; positivity
 have v1:0<K:=by dsimp only[K]; positivity
 have q:∀j<N,b j∈Icc c d:=fun j Y=>by
  have hj1:(j:eC)+1<=N:=by exact_mod_cast h9 Y
  have v2:0<=((j:eC)+1/2)/(N:eC)*(d-c) := gk (div_nonneg (by positivity) J.le) (eN Q).le
  exact⟨by dsimp only[b]; linarith,
            by dsimp only[b]
               have:((j:eC)+1/2)/(N:eC)<=1:=(jd J).mpr (by linarith);nlinarith[eN Q]⟩
 have w:∀j<N,b j∈eF:=fun j Y =>
  ⟨gj hc (q j Y).1,gI (q j Y).2 hd⟩
 have X:=w k hk;refine (measureReal_biUnion_finset_le _ _).trans ?_
 have T:∀j∈(e8 N).erase k, ad.real {R | |ac ab (b k) R (b j)| < 3*K} <= (6*n/√(2*π*m_end*(d-c))) *
    ((√(N:eC))⁻¹*(√|(j:eC)-(k:eC)|)⁻¹):=fun j Y=>by
  have u8:j≠k:=jU Y;have U:j<N:=eV (iY Y);have e:0 < |(j:eC)-(k:eC)| :=
   l9 (mM (by exact_mod_cast u8))
  have p:|b j-b k| = (d-c) * |(j:eC)-(k:eC)| / (N:eC):=by
   have:b j-b k=((j:eC)-(k:eC))*((d-c)/(N:eC)):=by dsimp only[b]; ring
   rw[this,gK,gF (lv (eN Q) J)]; ring
  have u0:=q j U;have O:m_end*(d-c) * |(j:eC)-(k:eC)| / (N:eC) <= bd (b k) (b j) (b j):=by
   have h1:m_end * |b j-b k|<=bd (b k) (b j) (b j):=by
    unfold bd gg bridgeCov;have Z:=X.1; have W:=eN X.2;rcases ke (show b j≠b k by
     intro he; apply (gW e); have:=p; rw[he,ko,l8] at this
     nlinarith[lv (g5 (eN Q) e) J]) with hlt | hgt
    · rw[n4,ij hlt.le,kC (sub_neg.mpr hlt),neg_sub];have E:b j-b j*b j-(b j-b j*b k)^2 /
       (b k*(1-b k))=(b j/b k)*(b k-b j):=by
       field_simp[Z.ne',W.ne']; ring
      rw[sq] at E; rw[E];have h8:m_end<=b j:=(iP _ _).trans u0.1;exact f4
       (h8.trans ((le_div_iff₀ Z).mpr (f9 (o.le.trans h8) X.2.le))) (iw hlt.le)
    · rw[n4,iR hgt.le,gF (eN hgt)];have E:b j-b j*b j-(b k-b j*b k)^2 /
       (b k*(1-b k))=((1-b j)/(1-b k))*(b j-b k):=by
       field_simp[Z.ne',W.ne']; ring
      rw[sq] at E; rw[E];have h7:m_end<=1-b j:=(ia _ _).trans (by linarith[u0.2]);exact f4
       (h7.trans ((le_div_iff₀ W).mpr (f9 (o.le.trans h7) (by linarith[X.1])))) (iw hgt.le)
   exact (kP (by rw[p]; ring)).trans h1
  have v:0<bd (b k) (b j) (b j) := gj (lv (g5 (g5 o (eN Q)) e) J) O;have h6:=cm ak X (fY (w j U))
  have u7:fe (fun R=>ac ab (b k) R (b j)) := (ag (b j)).sub (fM.mul (ag (b k)))
  have h0:{R:af | |ac ab (b k) R (b j)| < 3*K} =
   (fun R=>ac ab (b k) R (b j)) ⁻¹' Ioo (-(3*K)) (3*K):=by
   ext R; simp only[Set.mem_ofPred_eq,ot,mem_Ioo]; exact mU
  rw[h0,<-map_measureReal_apply u7 f5,h6,j3,fy,jJ 0 (js v).ne', lB _ f5]
  have u6:∫⁻ z in Ioo (-(3*K)) (3*K), gaussianPDF 0 (bd (b k) (b j) (b j)).toNNReal z <=
   ofReal (6*K/√(2*π*bd (b k) (b j) (b j))):=by
   calc ∫⁻ z in Ioo (-(3*K)) (3*K),
         gaussianPDF 0 (bd (b k) (b j) (b j)).toNNReal z
     _ <= ∫⁻ _ in Ioo (-(3*K)) (3*K),ofReal
        ((√(2*π*bd (b k) (b j) (b j)))⁻¹) :=
        md fM fun z _=>by
         rw[gaussianPDF]; refine iz ?_
         simp only[i6,g9 _ v.le,jr]
         exact f9 (by positivity)
          (np (by rw[nO]; exact m7 (by positivity)))
     _ = _:=by
        rw[oa,Real.volume_Ioo,<-m5 (by positivity)]
        congr 1; ring
  refine (jt (by positivity) u6).trans ?_
  refine (kT (by positivity) (by positivity) (ir (f2 O (by positivity)))).trans_eq ?_
  dsimp only[K];rw[show 2*π*(m_end*(d-c) * |(j:eC)-(k:eC)| / (N:eC)) =
   (2*π*m_end*(d-c)) * |(j:eC)-(k:eC)| / (N:eC) by ring,
   lz (by positivity),i3 (by positivity)]
  have u2:0<√(N:eC):=eS J;field_simp[u2.ne',(eS e).ne',
   (eS (show 0<2*π*m_end*(d-c) by positivity)).ne']
  rw[hH J.le]
 calc ∑ j∈(e8 N).erase k,
       ad.real {R | |ac ab (b k) R (b j)| < 3*K}
   _ <= (6*n/√(2*π*m_end*(d-c)))*(√(N:eC))⁻¹ *
      ∑ j∈(e8 N).erase k,(√|(j:eC)-(k:eC)|)⁻¹:=by
      rw[gN]
      exact Finset.sum_le_sum fun j Y=>by simpa[mul_assoc] using T j Y
   _<=(6*n/√(2*π*m_end*(d-c)))*(√(N:eC))⁻¹ *
      (4*√(N:eC)) :=
      f2 (dK N k) (by positivity)
   _ = 24/(100*√(2*π)):=by
      dsimp only[n]
      have u5:(√(N:eC))≠0:=(eS J).ne'
      have u4:(√(m_end*(d-c)))≠0 :=
       (eS (g5 o (eN Q))).ne'
      have u3:(√(2*π))≠0 :=
       (eS jc).ne'
      rw[show 2*π*m_end*(d-c)=(2*π)*(m_end*(d-c)) by ring,
       i3 jc.le]
      field_simp[u5,u4,u3]; ring
   _<=1/4:=by
      have h1:(1:eC)<=√(2*π) :=
       nR (by linarith[m9])
      rw[div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
private lemma er {γ θ c d m_end δ₀ Bh1 r₀ c₀ Kp c_star C_A d2 M : eC} {p : ℕ}
 (u6 : 0 < γ) (R : 0 < θ) (u7 : c < d) (o : 0 < m_end) (O : 0 < δ₀)
 (u5 : 0 < Bh1) (Q : 0 < r₀) (w : 0 < c_star)
 (u8 : 0 < C_A) (u4 : 2 ≤ (p : eC) * γ) :
 ∃N:ℕ,4<=N /\ (N:eC)^(-(2+γ))<=min ((d-c)/(4*(N:eC))) (min (m_end/2) (δ₀/(4*Bh1))) /\
  (N:eC)^(-(2+γ))/m_end^2<=min (r₀/2) (1/2) /\
  c₀/(N:eC)<=m_end /\
  Kp*((2/(r₀*c₀))^2)^p*((N:eC)^(-γ))^p<=1/8 /\
  (N:eC)*(Kp*((2/c₀)^2)^p*((N:eC)^(-γ))^p)<=1/8 /\
  d2<=c_star/2*(N:eC) /\
  max M 0+1<(c_star/(2*C_A))*(N:eC)^θ:=by
 have b:Tendsto (fun N:ℕ=>(N:eC)) fi fi:=tendsto_natCast_atTop_atTop;have u1:∀ᶠ N:ℕ in fi,4<=N:=mQ 4
 have K:∀ᶠ N:ℕ in fi,(N:eC)^(-(2+γ))<=(d-c)/(4*(N:eC)):=by
  have h0:Tendsto (fun N:ℕ=>(N:eC)^(-(1+γ))) fi (fE 0) := (mb (by linarith:0<1+γ)).comp b
  filter_upwards[mQ 1,
   h0.eventually (k9 (show 0<(d-c)/4 by positivity))] with N hN1 hlt
  have e:0<(N:eC):=by exact_mod_cast hN1
  rw[show (d-c)/(4*(N:eC))=((d-c)/4)*(N:eC)^(-(1:eC)) by
   rw[Real.rpow_neg_one]; ring,
   show (-(2+γ)) = -(1+γ)+(-(1:eC)) by ring,lc e]
  exact f4 hlt.le (by positivity)
 have n:Tendsto (fun N:ℕ=>(N:eC)^(-(2+γ))) fi (fE 0) := (mb (by linarith:0<2+γ)).comp b
 have J:=n.eventually (k9 (show 0<min (m_end/2) (δ₀/(4*Bh1)) by positivity))
 have u0:=(n.div_const (m_end^2)).eventually
  (k9 (by rw[zero_div]; exact show 0<min (r₀/2) (1/2) by positivity))
 have Z:=(Tendsto.div_atTop (a:=c₀) gA b).eventually (k9 o)
 have v:Tendsto (fun N:ℕ=>(N:eC)^(-((p:eC)*γ))) fi (fE 0) := (mb (by linarith)).comp b
 have q:Tendsto (fun N:ℕ=>(N:eC)^(1-(p:eC)*γ)) fi (fE 0):=by
  have T:(1:eC)-(p:eC)*γ = -((p:eC)*γ-1):=by ring
  rw[T]; exact (mb (by linarith:0<(p:eC)*γ-1)).comp b
 have Y:∀ᶠ N:ℕ in fi, Kp*((2/(r₀*c₀))^2)^p*((N:eC)^(-γ))^p<=1/8:=by
  filter_upwards[mQ 1,(v.const_mul
   (Kp*((2/(r₀*c₀))^2)^p)).eventually
   (k9 (by rw[jh]; norm_num:_ < (1/8:eC)))]
   with N hN1 hlt
  have e:0<(N:eC):=by exact_mod_cast hN1
  rw[<-lD ((N:eC)^(-γ)),<-lA e.le, show -γ*(p:eC) = -((p:eC)*γ) by ring];exact hlt.le
 have X:∀ᶠ N:ℕ in fi, (N:eC)*(Kp*((2/c₀)^2)^p*((N:eC)^(-γ))^p)<=1/8:=by
  filter_upwards[mQ 1,(q.const_mul
   (Kp*((2/c₀)^2)^p)).eventually
   (k9 (by rw[jh]; norm_num:_ < (1/8:eC)))]
   with N hN1 hlt
  have e:0<(N:eC):=by exact_mod_cast hN1
  have E:(N:eC)*((N:eC)^(-γ))^p=(N:eC)^(1-(p:eC)*γ):=by
   rw[<-lD ((N:eC)^(-γ)),<-lA e.le];conv_lhs=>rw[<-mD (N:eC)]
   rw[<-lA e.le,iH,<-lc e]; congr 1; ring
  calc (N:eC)*(Kp*((2/c₀)^2)^p*((N:eC)^(-γ))^p)
    _ = Kp*((2/c₀)^2)^p*((N:eC)*((N:eC)^(-γ))^p):=by ring
    _ = Kp*((2/c₀)^2)^p*(N:eC)^(1-(p:eC)*γ):=by rw[E]
    _<=1/8:=hlt.le
 have W:∀ᶠ N:ℕ in fi,d2<=c_star/2*(N:eC) :=
  (b.const_mul_atTop (show 0<c_star/2 by positivity)).eventually_ge_atTop _
 have U:∀ᶠ N:ℕ in fi,max M 0+1<(c_star/(2*C_A))*(N:eC)^θ :=
  (((tendsto_rpow_atTop R).comp b).const_mul_atTop (by positivity)).eventually_gt_atTop _
 obtain⟨N,h1,⟨u3,u2⟩,h3,h4,h5,h6,h7,h8⟩ :=
  (u1.and ((K.and J).and (u0.and (Z.and (Y.and (X.and (W.and U))))))).exists
 exact⟨N,h1,le_min u3 u2.le,h3.le,h4.le,h5,h6,h7,h8⟩
private lemma ew {a b δ y η m_end : eC} (n : 0 < δ)
 (O : 0 < b - δ) (N : b + δ < 1) (J : 0 < y) (q : y ≤ η) (e : 0 < m_end)
 {p : eC -> eC} (K : ff p (eE)) (w : ff (ae a) (eE))
 (E : ∀ x ∈ eE, |ae a x - ae a b| ≤ |x - b| / m_end ^ 2) :
 |(∫ x,f8 b δ x * |p x+ae a x*y|∂e5) - (|p b+ae a b*y|)| <=
  (∫ x,f8 b δ x * |p x-p b|∂e5)+(δ/m_end^2)*η:=by
 have o:ff (fun x=>|p x+ae a x*y|) (eE) := (K.add (w.mul gd)).abs
 have Q:|(∫ x,f8 b δ x * |p x+ae a x*y|∂e5) - (|p b+ae a b*y|)| <=
  ∫ x,f8 b δ x * |(|p x+ae a x*y|)-(|p b+ae a b*y|)|∂e5:=by
  rw[<-aq (aD b δ) (aa o)];exact bV (f:=fun x=>|p x+ae a x*y|) n O N o
 refine Q.trans ?_
 have h1:fb (fun x=>f8 b δ x * |p x-p b|) e5 := (aD b δ).integrable_mul (aa (K.sub gd).abs)
 have h2:fb (fun x=>f8 b δ x*((δ/m_end^2)*η)) e5 := ((aD b δ).integrable kb).mul_const _
 have v:(∫ x,f8 b δ x * |p x-p b|∂e5)+(δ/m_end^2)*η =
  ∫ x,f8 b δ x*(|p x-p b| + (δ/m_end^2)*η)∂e5:=by
  simp_rw[n8];rw[i9 h1 h2,iF,aW n O N,iH]
 rw[v];refine j9 ((aD b δ).integrable_mul (aa (o.sub gd).abs)) (by simp_rw[n8]; exact h1.add h2) ?_
 filter_upwards[gq f5] with x hx
 by_cases hxj:|x-b| < δ
 · refine f2 ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_)
    (a6 b δ x)
   rw[show p x+ae a x*y-(p b+ae a b*y) = (p x-p b)+(ae a x-ae a b)*y by ring]
   refine (jQ _ _).trans (kh kj ?_)
   rw[gK,gF J];exact g8 ((E x (fY hx)).trans (kL hxj.le (iQ _))) q J.le (div_nonneg n.le (iQ m_end))
 · have:=e;rw[aV n (kD hxj),ka,ka]
private lemma dM {N k : ℕ} {δ y η m_end u₀ r₀ m₀ : eC}
 {pt : ℕ -> eC} {p : eC -> eC} {q : ℕ -> eC} {val : eC -> eC}
 (hk : k < N) (u2 : pt k ∈ eF) (v : ∀ j < N, pt j ∈ eF)
 (J : 0 < η) (K : 0 < y) (O : y ≤ η)
 (hy : y ∈ Icc ((u₀ - r₀) * η) ((u₀ + r₀) * η))
 (n : δ / m_end ^ 2 ≤ min (r₀ / 2) (1 / 2))
 (o : ∀ u ∈ Icc (u₀ - 2 * r₀) (u₀ + 2 * r₀), m₀ ≤ eX u)
 (h0 : q k ≤ r₀ / 2 * η)
 (E : ∀ j ∈ (e8 N).erase k, 3 * η ≤ |p (pt j)|)
 (w : ∀ j ∈ (e8 N).erase k, q j ≤ η / 2)
 (h7 : p (pt k) = 0) (R : ae (pt k) (pt k) = 1)
 (e : ∀ j < N,
  |val (pt j) - (|p (pt j) + ae (pt k) (pt j) * y|)| ≤ q j + (δ / m_end ^ 2) * η) :
 m₀<=eX (val (pt k)/η) * ∏ b∈((e8 N).image pt).erase (pt k),e4 (val b/η):=by
 have u1:=e k hk;rw[h7,R,lU,iH,gF K] at u1;have hek':|val (pt k)-y|<=r₀*η:=by
  have u3:(δ/m_end^2)*η<=(r₀/2)*η := f4 (gO n (iP _ _)) J.le;linarith
 have h8:val (pt k)/η∈Icc (u₀-2*r₀) (u₀+2*r₀):=by
  rw[nP,le_div_iff₀ J,div_le_iff₀ J];have U:=kR hek'
  exact⟨by linarith[hy.1,U.1],by linarith[hy.2,U.2]⟩
 have h6:∏ b∈((e8 N).image pt).erase (pt k), e4 (val b/η)=1:=by
  refine m4 fun b hb=>hQ ?_
  rw[lf J];obtain⟨j,W,rfl⟩:=kv (iY hb);have u0:j≠k:=fun he=>(jU hb) (he ▸ rfl)
  have Y:j∈(e8 N).erase k:=Finset.mem_erase.mpr ⟨u0,W⟩;have X:j<N:=eV W;have u6:=(kR (e j X)).1
  have h1:=E j Y; have h2:=w j Y;have h3:(δ/m_end^2)*η<=(1/2)*η := f4 (gO n (ia _ _)) J.le
  have T:=ch u2 (fY (v j X));have Z:|ae (pt k) (pt j)*y|<=η:=by
   rw[gK,f6 T.1,gF K];exact (gu K.le T.2).trans O
  have Q:=nB (p (pt j)) (-(ae (pt k) (pt j)*y));rw[sub_neg_eq_add,lw] at Q;linarith
 rw[h6,jE]; exact o _ h8
private lemma es {N k p : ℕ} {c d m_end u₀ r₀ m₀ η δ C₁ Kp : eC}
 {pt : ℕ -> eC} {e : eC -> gf -> gf} {Φ : eC × gf -> eC}
 (hk : k < N) (q0 : 1 ≤ p) (Y : pt k ∈ eF) (v2 : pt k ∈ Icc c d)
 (E : ∀ j < N, pt j ∈ eF)
 (n : ∀ j < N, 0 < pt j - δ ∧ pt j + δ < 1)
 (p4 : 0 < η) (v4 : 0 < δ) (v1 : 0 < m_end) (p1 : 0 < m₀) (p0 : 0 < r₀)
 (u8 : 0 < u₀ - r₀) (u9 : u₀ + r₀ < 1)
 (p5 : 0 ≤ Kp ∧ ∀ (v : eC), 0 ≤ v → fb (fun y : eC => y ^ (2 * p)) (fy v.toNNReal) ∧
   ∫ y : eC, y ^ (2 * p) ∂fy v.toNNReal ≤ Kp * v ^ p)
 (Q : ∀ u ∈ Icc (u₀ - 2 * r₀) (u₀ + 2 * r₀), m₀ ≤ eX u)
 (h8 : δ / m_end ^ 2 ≤ min (r₀ / 2) (1 / 2))
 (h7 : Kp * (δ / (r₀ / 2 * η) ^ 2) ^ p ≤ 1 / 8)
 (T : (N : eC) * (Kp * (δ / (η / 2) ^ 2) ^ p) ≤ 1 / 8)
 (u5 : ad.real (⋃ j ∈ (e8 N).erase k, {o : af | |ac ab (pt k) o (pt j)| < 3 * η}) ≤ 1 / 4)
 (U : ff (ae (pt k)) (eE))
 (u1 : ∀ a ∈ Icc c d, ∀ x ∈ eE, ∀ b ∈ eE,
  |ae a x - ae a b| ≤ |x - b| / m_end ^ 2)
 (q4 : fe (fun o : af => ab o (pt k)))
 (q3 : fe (fun o : af => fW (ac ab (pt k) o)))
 (R : ∀ (y : eC) (p : eC -> eC), ff p (eE) → e y (fW p) = fW (fun x => |p x + ae (pt k) x * y|))
 (O : ∀ q : eC × gf, Φ q = eX (eY (fW (f8 (pt k) δ)) (e q.1 q.2) / η) *
  ∏ b ∈ ((e8 N).image pt).erase (pt k), e4 (eY (fW (f8 b δ)) (e q.1 q.2) / η))
 (p8 : fk Φ) (u6 : ∀ q, 0 ≤ Φ q)
 (p3 : ∀ x, |eX x| ≤ C₁) :
 ∀y∈Icc ((u₀-r₀)*η) ((u₀+r₀)*η), m₀/2<=∫ o,Φ (y,fW (ac ab (pt k) o))∂ad:=by
 have _:=p0;intro y hy;have v9:0<pt k*(1-pt k):=g5 Y.1 (eN Y.2);have p9:0<y:=gj (g5 u8 p4) hy.1
 have v6:y<=η:=gO hy.2 (gu p4.le u9.le);let w:ℕ->af->eC:=fun j o =>
  ∫ x,f8 (pt j) δ x *
   |ac ab (pt k) o x-ac ab (pt k) o (pt j)|∂e5
 let Bk:Set af:={o | r₀/2*η<w k o};let q5:ℕ->Set af:=fun j =>
  {o | |ac ab (pt k) o (pt j)| < 3*η}
 let p6:ℕ->Set af:=fun j=>{o | η/2<w j o}
 let Bad:Set af:=Bk ∪ (⋃ j∈(e8 N).erase k,q5 j)∪(⋃ j∈(e8 N).erase k,p6 j)
 have Z:∀j,fe (w j):=fun _=>dC Y v4
 have J:fd Bad := ((lN fM (Z k)).union (Finset.measurableSet_biUnion _ fun j _=>lN
    (mAbs ((ag (pt j)).sub (fM.mul q4)))
    fM)).union
   (Finset.measurableSet_biUnion _ fun j _=>lN fM (Z j))
 have h6:∀o∈Badᶜ,m₀<=Φ (y,fW (ac ab (pt k) o)):=by
  intro o X;have v0:w k o<=r₀/2*η:=kD fun h=>X (Or.inl (Or.inl h))
  have u3:∀j∈(e8 N).erase k, 3*η<=|ac ab (pt k) o (pt j)| :=
   fun j hj=>kD fun h=>X (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j,hj,h⟩)))
  have u2:∀j∈(e8 N).erase k,w j o<=η/2 := fun j hj=>kD fun h=>X (Or.inr (mem_iUnion₂.mpr ⟨j,hj,h⟩))
  have u7:ff (ac ab (pt k) o) (eE) := (aj o).continuousOn.sub (U.mul gd);have h0:∀j<N,
   |(eY (fW (f8 (pt j) δ)) (e y (fW (ac ab (pt k) o))) -
    |ac ab (pt k) o (pt j)+ae (pt k) (pt j)*y|)| <=
    w j o+(δ/m_end^2)*η:=fun j hj=>by
   have p2:ff (fun x=>|ac ab (pt k) o x+ae (pt k) x*y|) (eE) := (u7.add (U.mul (gd (c:=y)))).abs
   rw[R y _ u7,aq (aD (pt j) δ) (aa p2)];exact ew v4 (n j hj).1 (n j hj).2 p9 v6 v1 u7 U fun x hx =>
     u1 (pt k) v2 x hx (pt j) (fY (E j hj))
  have v7:ae (pt k) (pt k)=1:=by
   unfold ae gg bridgeCov; rw[min_self];exact (kF (· / (pt k*(1-pt k))) (by ring:pt k-pt k*pt k =
                                        pt k*(1-pt k))).trans (n6 v9.ne')
  have q1:ac ab (pt k) o (pt k)=0:=by unfold ac; rw[v7,one_mul,sub_self]
  rw[O];exact dM (val:=fun b=>eY (fW (f8 b δ)) (e y (fW (ac ab (pt k) o))))
   hk Y E p4 p9 v6 hy h8 Q v0 u3 u2 q1 v7 h0
 have v3:ad.real Bk<=1/8 := (co q0 p5.2 Y Y v4 (n k hk).1 (n k hk).2 (by positivity)).trans h7
 have u4:ad.real (⋃ j∈(e8 N).erase k,p6 j)<=1/8:=by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have q2:0<=Kp*(δ/(η/2)^2)^p:=gk p5.1 (by positivity)
  calc ∑ j∈(e8 N).erase k,ad.real (p6 j)
    _ <= ∑ _j∈(e8 N).erase k,(Kp*(δ/(η/2)^2)^p) :=
       gR fun j hj=>by
        have W:j<N:=eV (iY hj)
        exact co q0 p5.2 Y (E j W) v4
         (n j W).1 (n j W).2 (by positivity)
    _<=(N:eC)*(Kp*(δ/(η/2)^2)^p):=by
       rw[jI,km]
       exact f4
        (Nat.cast_le.mpr ((Finset.card_erase_le (s:=e8 N) (a:=k)).trans
         (by rw[k6]))) q2
    _<=1/8:=T
 have v8:ad.real Bad<=1/2 :=
  ((measureReal_union_le _ _).trans (kh (measureReal_union_le _ _) kj)).trans
   ((kh (kh v3 u5) u4).trans_eq (by norm_num))
 have K:(1/2:eC)<=ad.real Badᶜ:=by rw[probReal_compl_eq_one_sub J]; linarith
 have u0:fb (fun o=>Φ (y,fW (ac ab (pt k) o))) ad := (f7 C₁).mono'
   ((p8.comp (fN.prodMk fO)).measurable.comp q3).aestronglyMeasurable
   (eM fun o=>by
    rw[fZ,f6 (u6 _),O];exact (f9 (av _) (ii (fun _ _=>f1 _) (fun _ _=>gi _))).trans
     ((jX _).trans (p3 _)))
 calc m₀/2=(1/2)*m₀:=by ring
   _<=ad.real Badᶜ * m₀:=f4 K p1.le
   _ = ∫ o,Badᶜ.indicator (fun _=>m₀) o∂ad:=by rw[k7 _ J.compl,gC]
   _<=∫ o,Φ (y,fW (ac ab (pt k) o))∂ad :=
      ly ((f7 m₀).indicator J.compl) u0 fun o=>by
       by_cases X:o∈Badᶜ
       · rw[iu X]; exact h6 o X
       · rw[ho X]; exact u6 _
private lemma dZ {a δ δ₀ Bh1 : eC} {h : eC -> eC} (hh : gs h) (w : a ∈ eF)
 (b : 0 < δ) (o : 0 < a - δ) (n : a + δ < 1) (p : 0 < Bh1)
 (v : ∀ t ∈ eE, ‖deriv h t‖ ≤ Bh1) (q : δ ≤ δ₀ / (4 * Bh1)) :
 |eY (fW (f8 a δ)) (fW h)-h a|<=δ₀/2:=by
 refine (bV b o n hh.1.continuous.continuousOn).trans ?_
 calc ∫ x,f8 a δ x * |h x-h a|∂e5
   _ <= ∫ x,f8 a δ x*(Bh1*δ)∂e5:=by
      refine j9 ((aD a δ).integrable_mul
       (aa (hh.1.continuous.continuousOn.sub gd).abs))
       (((aD a δ).integrable kb).mul_const _) ?_
      filter_upwards[gq f5] with x hx
      by_cases hxk:|x-a| < δ
      · refine f2 ?_ (a6 a δ x)
        have e:=Convex.norm_image_sub_le_of_norm_deriv_le (s:=eE)
         (fun t _=>(hh.1.differentiable (by norm_num)).differentiableAt)
         v (convex_Icc 0 1) (fY w) (fY hx)
        rw[fZ,fZ] at e
        exact e.trans (f2 hxk.le p.le)
      · rw[aV b (kD hxk),ka,ka]
   _ = Bh1*δ:=by rw[iF,aW b o n,iH]
   _<=δ₀/2:=by
      have:Bh1*δ<=δ₀/4:=(f2 q p.le).trans_eq
       (by field_simp[p.ne'])
      linarith[g5 p b]
private lemma eA {a c d m_end u₀ r₀ η : eC} (o : a ∈ eF) (e : a ∈ Icc c d)
 (b : m_end = min c (1 - d)) (v : 0 < m_end) (E : 0 < η)
 (p : 0 < u₀ - r₀) (q : u₀ + r₀ < 1) (n : η ≤ m_end) :
 ∀y∈Icc ((u₀-r₀)*η) ((u₀+r₀)*η), (√(2*π))⁻¹*fQ (-(1/(2*m_end^2))) <=
   fJ (a*(1-a)).toNNReal y:=fun y Q=>by
 have w:0<a*(1-a):=g5 o.1 (eN o.2);have O:0<=y:=gO (g5 p E).le Q.1
 have N:y<=m_end:=gO (gO Q.2 (gu E.le q.le)) n;have K:m_end^2<=a*(1-a):=by
  rw[sq,b]; exact g8 (gO (iP _ _) e.1) (gO (ia _ _) (by linarith[e.2])) (b ▸ v.le) o.1.le
 have J:a*(1-a)<=1:=by nlinarith[o.1,o.2]
 simp only[i6,g9 _ w.le,jr];refine g8 (inv_anti₀ (by positivity) (ir (by nlinarith[io])))
  (kc ?_) (i4 _).le (by positivity)
 rw[nO,neg_le_neg_iff];have R:m_end<=1 := (b ▸ iP c (1-d)).trans (e.1.trans o.2.le)
 calc y^2/(2*(a*(1-a)))
   _ <= m_end^2/(2*m_end^2):=div_le_div₀ (by positivity)
      (pow_le_pow_left₀ O N 2) (by positivity) (by linarith)
   _<=1/(2*m_end^2):=kL (by nlinarith) (by positivity)
private lemma d0 {N k p : ℕ} {c d m_end u₀ r₀ m₀ η δ C₁ Kp : eC}
 {pt : ℕ -> eC} (hc : 0 < c) (hd : d < 1)
 (hk : k < N) (v2 : 1 ≤ p) (u8 : pt k ∈ eF) (U : pt k ∈ Icc c d)
 (Y : ∀ j < N, pt j ∈ eF)
 (Z : ∀ j < N, 0 < pt j - δ ∧ pt j + δ < 1)
 (u7 : 0 < η) (v1 : 0 < δ) (T : m_end = min c (1 - d)) (R : 0 < m_end)
 (h8 : 0 < m₀) (h7 : 0 < r₀) (O : 0 < u₀ - r₀) (Q : u₀ + r₀ < 1)
 (E : η ≤ m_end) (h6 : 0 < Kp)
 (v6 : ∀ (v : eC), 0 ≤ v → fb (fun y : eC => y ^ (2 * p)) (fy v.toNNReal) ∧
   ∫ y : eC, y ^ (2 * p) ∂fy v.toNNReal ≤ Kp * v ^ p)
 (u1 : fk (eX))
 (u0 : ∀ x, |eX x| ≤ C₁)
 (J : ∀ u ∈ Icc (u₀ - 2 * r₀) (u₀ + 2 * r₀), m₀ ≤ eX u)
 (X : δ / m_end ^ 2 ≤ min (r₀ / 2) (1 / 2))
 (u6 : Kp * (δ / (r₀ / 2 * η) ^ 2) ^ p ≤ 1 / 8)
 (u2 : (N : eC) * (Kp * (δ / (η / 2) ^ 2) ^ p) ≤ 1 / 8)
 (u9 : ad.real (⋃ j ∈ (e8 N).erase k, {w : af | |ac ab (pt k) w (pt j)| < 3 * η}) ≤ 1 / 4) :
 m₀*r₀*((√(2*π))⁻¹*fQ (-(1/(2*m_end^2)))) <= η⁻¹*∫ w,eX
   (eY (fW (f8 (pt k) δ)) (fW (fun x=>|ab w x|))/η) *
   ∏ b∈((e8 N).image pt).erase (pt k),e4 (eY (fW (f8 b δ)) (fW (fun x=>|ab w x|))/η) ∂ad:=by
 have n:ff (ae (pt k)) (eE) := Continuous.continuousOn (by unfold ae gg bridgeCov; fun_prop)
 have v0:fe (fun w:af=>ab w (pt k)):=ag (pt k);have v3:fe (fun w:af=>fW (ac ab (pt k) w)) := ah
   (fun w=>(aj w).continuousOn.sub (n.mul gd))
   (fun t _=>(ag t).sub (fM.mul v0))
 let e:eC->gf->L2Unit:=fun y z=>bh (z+y•fW (ae (pt k)))
 have W:fk (fun q:eC × gf=>e q.1 q.2) := bb.comp (iW.add (ig.smul fN))
 have o:∀(y:eC) (p:eC->eC),ff p (eE) -> e y (fW p)=fW (fun x=>|p x+ae (pt k) x*y|) := fun y p hp=>by
   dsimp only[e];have v4:ff (fun x=>p x+y*ae (pt k) x) (eE) := hp.add (gd.mul n);rw[<-ay y (aa n),
    <-bv (aa hp) ((aa n).const_mul y),
    aQ (aa v4)]
   exact aC fun x _=>by congr 1; ring
 let Φ:eC × gf->eC:=fun q =>
  eX (eY (fW (f8 (pt k) δ)) (e q.1 q.2)/η) *
  ∏ b∈((e8 N).image pt).erase (pt k),e4 (eY (fW (f8 b δ)) (e q.1 q.2)/η)
 have u3:fk Φ := (u1.comp ((fN.inner W).div_const η)).mul (continuous_finsetProd _ fun _ _ =>
    fL.comp ((fN.inner W).div_const η))
 have K:∀q,0<=Φ q:=fun _=>gk (av _) (g7 fun _ _=>f1 _)
 have u5:∫ w,eX (eY (fW (f8 (pt k) δ)) (fW (fun x=>|ab w x|))/η) *
  ∏ b∈((e8 N).image pt).erase (pt k),e4 (eY (fW (f8 b δ)) (fW (fun x=>|ab w x|))/η)∂ad =
  ∫ w,Φ (ab w (pt k),fW (ac ab (pt k) w))∂ad :=
  gb (eM fun w=>by
   have u4:fW (fun x=>|ab w x|) = e (ab w (pt k)) (fW (ac ab (pt k) w)):=by
    rw[o (ab w (pt k)) (ac ab (pt k) w) ((aj w).continuousOn.sub (n.mul gd))]
    exact aC fun x _=>by dsimp only[ac]; congr 1; ring
   dsimp only[Φ]; rw[<-u4])
 rw[u5];have h0:∀a∈Icc c d,∀x∈eE,∀b∈eE,
  |ae a x-ae a b|<=|x-b| / m_end^2 :=
  fun a ha x hx b hb=>T ▸ ep hc hd ha hx hb
 have v5:r₀*((√(2*π))⁻¹*fQ (-(1/(2*m_end^2))))*m₀<=_ := dL u8 h7 u7 h8 u3 K (fun q=>by
   rw[f6 (K q)];exact (f9 (av _) (ii (fun _ _=>f1 _) fun _ _=>gi _)).trans ((jX _).trans (u0 _)))
  (eA u8 U T R u7 O Q E)
  (es hk v2 u8 U Y Z u7 v1 R h8 h7 O Q ⟨h6.le,v6⟩ J X u6 u2 u9 n h0 v0 v3 o (fun _=>rfl) u3 K u0)
 exact (kP (by ring)).trans v5
private lemma dQ {N b : ℕ} {α γ c₀ C₁ : eC}
 (J : 1 ≤ N) (p : b = N) (w : 0 ≤ α) (Q : 0 < γ) (o : 0 < c₀) (v : 0 ≤ C₁) :
 let C_lip:eC:=(C₁+1)*(√2/g0)*√2/c₀;let L:eC:=(C₁+1)*(√2/g0)*√((b:eC)+1) /
  ((c₀/(N:eC))*√((N:eC)^(-(2+γ))))
 max 1 (L^α)<=max 1 (C_lip^α)*(N:eC)^((5/2+γ/2)*α):=by
 intro C_lip L;have e:(0:eC)<(N:eC):=by exact_mod_cast (show 0<N by omega)
 have q:(1:eC)<=(N:eC):=by exact_mod_cast J
 refine max_le ((gv _ _).trans (le_mul_of_one_le_right ((zero_le_one:(0:eC)<=1).trans (gv _ _))
  (Real.one_le_rpow q (by positivity)))) ?_
 have R:=bG;have T:L<=C_lip*(N:eC)^(5/2+γ/2):=by
  have O:√((b:eC)+1)<=√2*√(N:eC):=by rw[p,<-i3 ks]; exact ir (by linarith)
  have n:√((N:eC)^(-(2+γ)))=(N:eC)^(-(1+γ/2)):=by rw[mf,<-lA e.le]; congr 1; ring
  have E:√(N:eC)*(N:eC)*((N:eC)^(-(1+γ/2)))⁻¹ = (N:eC)^(5/2+γ/2):=by
   rw[mf,<-lZ e.le];conv_lhs=>enter[1,2]; rw[<-mD (N:eC)]
   rw[<-lc e,<-lc e]; congr 1; ring
  dsimp only[L,C_lip]; rw[n]
  calc (C₁+1)*(√2/g0)*√((b:eC)+1) /
        (c₀/(N:eC)*(N:eC)^(-(1+γ/2)))
    _ <= (C₁+1)*(√2/g0)*(√2*√(N:eC)) /
       (c₀/(N:eC)*(N:eC)^(-(1+γ/2))):=by gcongr
    _ = ((C₁+1)*(√2/g0)*√2/c₀) *
       (√(N:eC)*(N:eC)*((N:eC)^(-(1+γ/2)))⁻¹):=by
       field_simp[o.ne',e.ne',(lI e _).ne']
    _ = _:=by rw[E]
 have K:0<=L:=by dsimp only[L]; positivity
 calc L^α<=(C_lip*(N:eC)^(5/2+γ/2))^α:=Real.rpow_le_rpow K T w
   _ = C_lip^α*(N:eC)^((5/2+γ/2)*α):=by
      rw[Real.mul_rpow (by dsimp only[C_lip]; positivity) (by positivity),
       <-lA e.le]
   _<=max 1 (C_lip^α)*(N:eC)^((5/2+γ/2)*α) :=
      f4 (gB _ _) (by positivity)
private lemma di {N : ℕ} {c d δ : eC} (Y : 0 < c) (T : c < d) (X : d < 1) (hN : 1 ≤ N)
 (J : δ ≤ (d - c) / (4 * (N : eC))) (U : δ ≤ min c (1 - d) / 2) :
 let pt:ℕ->eC:=fun j=>c+((j:eC)+1/2)/(N:eC)*(d-c)
 (∀k<N,pt k∈Icc c d) /\
 (∀k<N,pt k∈eF) /\
 (∀k<N,0<pt k-δ/\pt k+δ<1) /\
 fV pt /\
 ((e8 N).image pt).card=N /\
 (∀a∈(e8 N).image pt,∀b∈(e8 N).image pt,a≠b -> 2*δ<=|a-b|):=by
 intro pt;have n:(0:eC)<(N:eC):=by exact_mod_cast (show 0<N by omega)
 have o:0<d-c:=eN T;have e:∀k<N,pt k∈Icc c d:=fun k E=>by
  have W:(k:eC)+1<=(N:eC):=by exact_mod_cast h9 E
  have K:((k:eC)+1/2)/(N:eC)<=1:=(jd n).mpr (by linarith)
  exact⟨le_add_of_nonneg_right (by positivity), (ns (gu o.le K) c).trans_eq (by ring)⟩
 have p:∀k<N,pt k∈eF:=fun k E =>
  ⟨gj Y (e k E).1,gI (e k E).2 X⟩
 have q:∀k<N,0<pt k-δ/\pt k+δ<1:=fun k E =>
  ⟨by linarith[(e k E).1,iP c (1-d)],
       by linarith[(e k E).2,ia c (1-d)]⟩
 have v:fV pt:=fun i j R=>by
  have h1:((i:eC)+1/2)/(N:eC)*(d-c) = ((j:eC)+1/2)/(N:eC)*(d-c):=by dsimp only[pt] at R; linarith
  have h2:(i:eC)+1/2=(j:eC)+1/2 := (div_left_inj' n.ne').mp (mul_right_cancel₀ o.ne' h1)
  exact Nat.cast_injective (by linarith:(i:eC)=(j:eC))
 refine⟨e,p,q,v, by rw[mw _ v,k6],fun a ha b Z O => ?_⟩
 obtain⟨j,_,rfl⟩:=kv ha;obtain⟨k,_,rfl⟩:=kv Z;have Q:j≠k:=fun h=>O (h ▸ rfl)
 have h1:(1:eC)<=|(j:eC)-(k:eC)|:=by
  rcases ke Q with hlt | hgt
  · have:(j:eC)+1<=(k:eC):=by exact_mod_cast h9 hlt
    rw[kC (by linarith)]; linarith
  · have:(k:eC)+1<=(j:eC):=by exact_mod_cast h9 hgt
    rw[gF (by linarith)]; linarith
 have w:|pt j-pt k| = |(j:eC)-(k:eC)| * ((d-c)/(N:eC)):=by
  rw[show pt j-pt k=((j:eC)-(k:eC))*((d-c)/(N:eC)) by
   dsimp only[pt]; field_simp[n.ne']; ring,gK,gF (lv o n)]
 calc 2*δ<=2*((d-c)/(4*(N:eC))):=f2 J ks
   _<=(d-c)/(N:eC):=by
      rw[show 2*((d-c)/(4*(N:eC)))=((d-c)/(N:eC))/2 by ring]
      exact half_le_self (lv o n).le
   _<=|pt j-pt k|:=by rw[w]; exact le_mul_of_one_le_left (lv o n).le h1
private lemma cA (a : eC) {F : gf -> eC} (hF : iK F) : iK (fun z=>a*F z):=by
 rcases hF with ⟨k,g,ℓ,⟨b,e⟩,hFg⟩
 refine⟨k,fun y=>a*g y,ℓ,⟨iX.mul b,fun m => ?_⟩,
  fun z=>by simp only[hFg z]⟩
 obtain⟨Mm,n⟩:=e m;refine⟨|a| * Mm,fun y => ?_⟩
 change ‖iteratedFDeriv ℝ m (a•g) y‖<=_
 rw[iteratedFDeriv_const_smul_apply (b.contDiffAt.of_le (jA oj)), kE,fZ];exact f2 (n y) (go a)
private lemma dj {μ : fI gf} {h : eC -> eC} (a : eC) {F : gf -> eC} (hF : iK F) :
 ik μ h (fun z=>a*F z)=a*ik μ h F:=by
 have e:=ao (zZ hF);unfold ik ibpfBoundary;have b:∀z,eZ (fun w=>a*F w) z (fW h)=a*eZ F z (fW h) :=
  fun z=>by unfold eZ; rw[((e.1 z).hasFDerivAt.const_mul a).fderiv]; rfl
 simp_rw[b,ip,gh,<-n8]
private lemma c0 {μ : fI gf} (q3 : jD μ) {h : eC -> eC} (hh : gs h)
 (w3 : ¬ EqOn h 0 (eE)) {α : eC} (p5 : 0 ≤ α) (x2 : α < 2 / 5) (M : eC) :
 ∃F:gf->eC,iK F/\HasHolderBoundL2 α 1 F /\ M < |ik μ h F|:=by
 classical
 rcases jG p5 with rfl | hαpos
 · obtain⟨Fp,_,w4,_,u4,_,y2,_⟩ := ibpfBoundary_two_sided_unbounded q3 hh w3 (2*max M 0+1)
   have x8:=cA (1/2) w4;have x9:=dj (μ:=μ) (h:=h) (1/2) w4
   refine⟨fun z=>(1/2:eC)*Fp z,x8,⟨fun z => ?_,fun v4 v3 => ?_⟩,?_⟩
   · rw[gK,f6 (by norm_num),f6 (u4 z).1];linarith[(u4 z).2]
   · simp only[Real.rpow_zero,jE,<-mul_sub,gK, f6 (by norm_num:(0:eC)<=1/2)]
     have:|Fp v4-Fp v3|<=1:=eU ⟨by linarith[(u4 v4).1,(u4 v3).2],
                                    by linarith[(u4 v4).2,(u4 v3).1]⟩
     linarith
   · rw[x9]; refine gj ?_ (jX _); linarith[gv M 0]
 have w7:μ=ad.map (fun ω=>fW (fun x=>|ab ω x|)) :=
  reflectedBrownianBridgeLaw_exists_unique.unique q3 ⟨af,inferInstance,ad,ab,ak,rfl⟩
 have y1:=ak;let Z:af->L2Unit:=fun ω=>fW (fun x=>|ab ω x|)
 have y3:fe Z:=ah (fun ω=>(aj ω).continuousOn.abs) fun t _=>mAbs (ag t)
 obtain⟨c,d,J,hc,p2,hd,h6,p9⟩ := bn hh.1.continuous.continuousOn hh.2.1 hh.2.2 w3;have h8:fk (eX) :=
  (gl (n:=2)).continuous_deriv (by norm_num)
 have u3:∃u₀∈eF,0<eX u₀:=by
  by_contra hall; push Not at hall;have h0:∫ u in (0:eC)..1,eX u=0:=by
   rw[gr zero_le_one,gZ];exact setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
    ni (hall u hu) (av u)
  linarith[bI]
 obtain⟨u₀,K,p0⟩:=u3;let m₀:eC:=eX u₀/2;have v1:0<m₀:=i0 p0
 obtain⟨r₁,x3,v9⟩:=m0 (h8.continuousAt (x:=u₀)) m₀ v1;let r₀:eC:=min (r₁/3) (min (u₀/4) ((1-u₀)/4))
 have W:0<r₀:=lu (by positivity) (lu (by linarith[K.1]) (by linarith[K.2]))
 have U:∀u∈Icc (u₀-2*r₀) (u₀+2*r₀),m₀<=eX u:=by
  intro u hu;have q0:dist u u₀<r₁:=by
   have:r₀<=r₁/3:=iP _ _;rw[gJ,mU]; constructor<;>linarith[hu.1,hu.2]
  have:=v9 q0; rw[gJ,mU] at this; dsimp only[m₀] at *; linarith
 have v7:0<u₀-r₀:=by have:r₀<=u₀/4:=gO (ia _ _) (iP _ _); linarith[K.1]
 have v8:u₀+r₀<1:=by have:r₀<=(1-u₀)/4:=gO (ia _ _) (ia _ _); linarith[K.2]
 let γ:eC:=1/α-5/2;have q6:0<γ:=by
  have:5/2<1/α:=by rw[div_lt_div_iff₀ (by norm_num) hαpos]; linarith
  dsimp only[γ]; linarith
 let p:ℕ:=max 1 (Nat.ceil (2/γ));have x6:1<=p:=gv _ _;have q8:2<=(p:eC)*γ:=by
  have:2/γ<=(p:eC):=gO (Nat.le_ceil _) (by exact_mod_cast gB 1 _);exact (div_le_iff₀ q6).mp this
 obtain⟨Kp,v0,x7⟩:=cV p;let m_end:eC:=min c (1-d);have h7:0<m_end:=lu hc (eN hd)
 let c₀:eC:=√(m_end*(d-c))/100;have X:0<c₀:=by positivity
 obtain⟨p7,w8,O⟩:=ax;obtain⟨Ch1,w0⟩:=iJ.exists_bound_of_continuousOn
  (s:=eE) (hh.1.continuous_deriv (by norm_num)).continuousOn
 let Bh1:eC:=max Ch1 1;let pdf_min:eC:=(√(2*π))⁻¹*fQ (-(1/(2*(m_end*(1-d)))))
 let pdf_lb:eC:=(√(2*π))⁻¹*fQ (-(1/(2*m_end^2)));have v6:0<pdf_lb:=by positivity
 let c_star:eC:=(J/2)*m₀*r₀*pdf_lb;have u9:0<c_star:=by positivity
 let θ:eC:=1-(5/2+γ/2)*α;have x4:0<θ:=by
  have:θ=(1-5/2*α)/2:=by dsimp only[θ,γ]; field_simp[gW hαpos]; ring
  rw[this]; linarith
 let C_lip:eC:=(p7+1)*(√2/g0)*√2/c₀;have w9:0<C_lip:=by have:=bG; positivity
 let C_A:eC:=max 1 (C_lip^α);have w5:0<C_A:=gj jW (gv _ _);have w1:0<Bh1:=gj jW (gB Ch1 1)
 have u6:=er (c₀:=c₀) (Kp:=Kp) (d2:=‖fW (e0 h)‖) (M:=M) q6 x4 p2 h7 h6 w1 W u9 w5 q8
 obtain⟨N,y4,e,u5,R,u7,u8,T,y0⟩:=u6;have v5:(0:eC)<(N:eC):=by positivity
 let η:eC:=c₀/(N:eC);let δ:eC:=(N:eC)^(-(2+γ));have q4:0<η:=by positivity
 have q5:0<δ:=lI v5 _;let pt:ℕ->eC:=fun k=>c+((k:eC)+1/2)/(N:eC)*(d-c)
 have v:fV pt:=fun p4 p3 he=>by
  have h1:=mul_right_cancel₀ (gW (eN p2)) (add_left_cancel he)
  have h2:(p4:eC)+1/2=(p3:eC)+1/2:=(div_left_inj' v5.ne').mp h1
  exact_mod_cast (by linarith:(p4:eC)=(p3:eC))
 let S:Finset eC:=(e8 N).image pt;have u0:S.card=N:=by rw[mw _ v,k6]
 obtain⟨E,q,w,v,u0,q7⟩ := di hc p2 hd (by omega) (e.trans (iP _ _))
   (e.trans ((ia _ _).trans (iP _ _)))
 have v2:(N:eC)^(-(2+γ))*(N:eC)^2=(N:eC)^(-γ):=by
  rw[<-lD (N:eC) 2,<-lc v5]; congr 1; push_cast; ring
 have q1:Kp*(δ/(r₀/2*η)^2)^p<=1/8:=by
  have h1:(r₀/2*(c₀/(N:eC)))^2=(r₀*c₀/2)^2/(N:eC)^2:=by rw[nd]; ring
  have he:δ/(r₀/2*η)^2=(2/(r₀*c₀))^2*(N:eC)^(-γ):=by
   dsimp only[δ,η]; rw[h1,div_div_eq_mul_div,v2,kf,
    show ((r₀*c₀/2)^2)⁻¹=(2/(r₀*c₀))^2 by field_simp[W.ne',X.ne'],
    iy]
  rw[he,la,<-ip]; exact u7
 have p1:(N:eC)*(Kp*(δ/(η/2)^2)^p)<=1/8:=by
  have h1:(c₀/(N:eC)/2)^2=(c₀/2)^2/(N:eC)^2:=by rw[nd]; ring
  have he:δ/(η/2)^2=(2/c₀)^2*(N:eC)^(-γ):=by
   dsimp only[δ,η]; rw[h1,div_div_eq_mul_div,v2,kf,
    show ((c₀/2)^2)⁻¹=(2/c₀)^2 by field_simp[X.ne'],iy]
  rw[he,la]; simpa only[ip] using u8
 have u1:∀k<N,m₀*r₀*pdf_lb <= η⁻¹*∫ ω,eX (eY (fW (f8 (pt k) δ)) (Z ω)/η) * ∏ b∈S.erase (pt k),e4
    (eY (fW (f8 b δ)) (Z ω)/η)∂ad:=fun k Q =>
  d0 hc hd Q x6 (q k Q) (E k Q) q w q4 q5 rfl h7 v1 W v7 v8 R v0 x7
   h8 O U u5 q1 p1 (dY hc p2 hd (by omega) Q)
 have o:∀k<N,
  |eY (fW (f8 (pt k) δ)) (fW h)-h (pt k)|<=J/2:=fun k Q =>
  dZ hh (q k Q) q5 (w k Q).1 (w k Q).2 (gj jW (gB _ _)) (fun t ht=>gO (w0 t ht) (gv _ _))
   (e.trans ((ia _ _).trans (ia _ _)))
 have u2:c_star/2*(N:eC)<=|ik μ h (gD S η δ)|:=by
  have x5:(∀k<N,J/2<=eY (fW (f8 (pt k) δ)) (fW h)) \/ (∀k<N,J/2<=-eY (fW (f8 (pt k) δ)) (fW h)) :=
   p9.imp (fun hp k Q=>by linarith[(kR (o k Q)).1,hp (pt k) (E k Q)])
    (fun hn k Q=>by linarith[(kR (o k Q)).2,hn (pt k) (E k Q)])
  simpa only[c_star,ip] using dP (q_lb:=m₀*(r₀*pdf_lb)) q3 hh v q4 h6 (by positivity) x5
    (fun k Q=>by simpa only[ip] using u1 k Q)
    (by simpa only[c_star,ip] using T)
 let L:eC:=(p7+1)*(√2/g0)*√((S.card:eC)+1) / (η*√δ);let A:eC:=max 1 (L^α);have Y:0<A:=gj jW (gv _ _)
 have q2:A<=C_A*(N:eC)^((5/2+γ/2)*α) := dQ (by omega) u0 p5 q6 X ((go _).trans (O 0))
 have p6:=aF S η δ;refine⟨fun z=>A⁻¹*gD S η δ z,cA A⁻¹ p6, da q4 q5 ((go _).trans (O 0)) O q7 hαpos
   (by linarith),?_⟩
 rw[dj A⁻¹ p6,gK,gF (eQ Y)];have h1:(c_star/(2*C_A))*(N:eC)^θ <= A⁻¹ * |ik μ h (gD S η δ)|:=by
  have q9:(N:eC)/(N:eC)^((5/2+γ/2)*α)=(N:eC)^θ:=by
   conv_lhs=>enter[1]; rw[<-mD (N:eC)]
   rw[<-Real.rpow_sub v5]
  calc (c_star/(2*C_A))*(N:eC)^θ
    _ = (c_star/2*(N:eC))/(C_A*(N:eC)^((5/2+γ/2)*α)):=by rw[<-q9]; field_simp[w5.ne',(lI v5 _).ne']
    _<=(c_star/2*(N:eC))/A :=
       kT (by positivity) Y q2
    _<=A⁻¹ * |ik μ h (gD S η δ)|:=by rw[ml]; exact f2 u2 (eR Y.le)
 linarith[gv M 0]

/-- Order-1 Structure, Exact Boundary Localization, Local Infinite Variation, and Fractional-Holder
Blow-Up of the Grothaus-Vosshall Boundary Functional (Theorem 5):
(1) exact second moment `∫ ‖z‖^2 dμ^{|β|} = 1 / 6` and sharp order-1 bound on `C_b^1(L^2(0, 1))`;
(2) exact localization on the zero-hitting boundary `{∃ x ∈ [c, d], |f(x)| = 0}` for all
    `h ∈ C_c^2(0, 1)` with `tsupport h ⊆ [c, d] ⊂ (0, 1)`;
(3) local infinite variation on every open ball `Metric.ball 0 r` (`r > 0`); and
(4) quantitative unboundedness on the unit ball of `C_b^α(L^2(0, 1))` for all `0 ≤ α < 2 / 5`. -/
theorem ibpfBoundary_order_one_localization_and_holder_blowup {μ : Measure L2Unit}
    (hμ : IsReflectedBrownianBridgeLaw μ) :
    (∫ z : L2Unit, ‖z‖ ^ 2 ∂μ = 1 / 6) ∧
    (∀ (h : ℝ → ℝ) (F : L2Unit → ℝ) (M₀ M₁ : ℝ),
      IsCb1Functional F → 0 ≤ M₀ → 0 ≤ M₁ →
      (∀ z, |F z| ≤ M₀) → (∀ z, ‖fderiv ℝ F z‖ ≤ M₁) →
      |ibpfBoundary μ h F| ≤
        ‖toL2Unit h‖ * M₁ + ‖toL2Unit (iteratedDeriv 2 h)‖ / Real.sqrt 6 * M₀) ∧
    (∀ (h : ℝ → ℝ) (c d ε : ℝ) (F : L2Unit → ℝ),
      IsCompactlySupportedC2 h → 0 < c → c ≤ d → d < 1 → tsupport h ⊆ Icc c d →
      0 < ε → IsCb1Functional F →
      (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → f 0 = 0 → f 1 = 0 →
        (∃ x ∈ Icc c d, |f x| ≤ ε) → F (toL2Unit f) = 0) →
      ibpfBoundary μ h F = 0) ∧
    (∀ (h : ℝ → ℝ) (r M : ℝ),
      IsDirichletDomainC2 h → ¬ EqOn h 0 (Icc 0 1) → 0 < r →
      ∃ F : L2Unit → ℝ, IsCb1Functional F ∧ (∀ z, 0 ≤ F z ∧ F z ≤ 1) ∧
        (∀ z, z ∉ Metric.ball (0 : L2Unit) r → F z = 0) ∧ M < |ibpfBoundary μ h F|) ∧
    (∀ (h : ℝ → ℝ) (α M : ℝ),
      IsDirichletDomainC2 h → ¬ EqOn h 0 (Icc 0 1) → 0 ≤ α → α < 2 / 5 →
      ∃ F : L2Unit → ℝ, IsCylinderFCbSmooth F ∧ HasHolderBoundL2 α 1 F ∧
        M < |ibpfBoundary μ h F|) :=
 ⟨(aU hμ).2.2.2, fun h _ _ _ hF n h1 e b=>c7 hμ h hF n h1 e b,
  fun _ _ _ _ _ hh hc hcd hd hs hε hF hv =>
   cG hμ hh hc hcd hd hs hε hF hv,
  fun _ _ M hh hne hr=>cM hμ hh hne hr M,
  fun _ _ M hh hne hα0 hα25=>c0 hμ hh hne hα0 hα25 M⟩
private lemma cO {f₁ f₂ : eC -> eC} (h₁ : ff f₁ (eE))
 (h₂ : ff f₂ (eE)) (U : f₁ 0 = f₂ 0) (h1 : f₁ 1 = f₂ 1)
 (v : fW f₁ = fW f₂) : EqOn f₁ f₂ (eE):=by
 have E:f₁ =ᵐ[e5] f₂:=by have O:=bF (aa h₁);have W:=bF (aa h₂);rw[v] at O; exact O.symm.trans W
 intro x K;rcases jG K.1 with rfl | hx0; · exact U
 rcases jG K.2 with rfl | hx1; · exact h1
 by_contra hne
 have T:0 < |f₁ x-f₂ x|:=l9 (mM hne);obtain⟨δ,Q,n⟩:=mZ (h₁.sub h₂).abs x K (|f₁ x-f₂ x| / 2) (i0 T)
 let a:=max 0 (x-δ/2); let b:=min 1 (x+δ/2)
 have J:a<b:=max_lt (lu jW (by linarith)) (lu (by linarith) (by linarith));have p:0<e5 (Ioo a b):=by
  rw[e5,unitMeasure,kA f5, ji (show Ioo a b⊆eF from fun y o =>
    ⟨gI (gv _ _) o.1,gj o.2 (iP _ _)⟩),
   Real.volume_Ioo]
  exact jk (eN J)
 have e:e5 (Ioo a b)=0:=lC (fun y o=>by
  have q:y∈eE := ⟨(gv _ _).trans o.1.le,o.2.le.trans (iP _ _)⟩;have w:dist y x<δ:=by
   rw[gJ,mU];exact⟨by linarith[(gB 0 (x-δ/2)).trans_lt o.1],
             by linarith[o.2.trans_le (ia 1 (x+δ/2))]⟩
  have N:=n y q w;rw[gJ] at N;intro R; simp only[Pi.sub_apply,R,ko,l8] at N
  linarith[(mG N).1]) (ae_iff.mp E)
 exact p.ne' e
private noncomputable def aJ {A : Type*} [MeasurableSpace A] (lam : fI A)
 (g : A -> eC) (κ : A -> fI gf)
 (e : fe g) (b : ∀ B, fd B -> fe (fun a => κ a B)) :
 fI L2Unit :=
 Measure.ofMeasurable (fun B _=>∫⁻ a,ofReal (g a)*κ a B∂lam) (by simp) (fun f hf o=>by
   simp_rw[measure_iUnion o hf,ENNReal.tsum_mul_left.symm];exact lintegral_tsum fun n =>
    (e.ennreal_ofReal.mul (b (f n) (hf n))).aemeasurable)
private lemma bs {A : Type*} [MeasurableSpace A] {lam : fI A}
 {g : A -> eC} {κ : A -> fI gf} (o : fe g) (w : fb g lam)
 (n : ∀ a, 0 ≤ g a) (e : ∀ a, fF (κ a))
 (b : ∀ B, fd B -> fe (fun a => κ a B)) :
 fG (aJ lam g κ o b) /\
 (∀B,fd B->(aJ lam g κ o b) B = ∫⁻ a,ofReal (g a)*κ a B∂lam) /\
 (∀B,fd B->(aJ lam g κ o b).real B = ∫ a,g a*(κ a).real B∂lam):=by
 have q:∀B,fd B->(aJ lam g κ o b) B = ∫⁻ a,ofReal (g a)*κ a B∂lam :=
  fun B hB=>Measure.ofMeasurable_apply B hB
 have p:(aJ lam g κ o b) univ=ofReal (∫ a,g a∂lam):=by
  rw[q univ MeasurableSet.univ];simp_rw[have:=e; fun a=>@measure_univ _ _ (κ a) (e a),jE]
  exact (gY w (eM n)).symm
 refine⟨⟨by rw[p]; exact kO⟩,q,fun B hB => ?_⟩
 have v:fb (fun a=>g a*(κ a).real B) lam :=
  w.mono' (o.mul (b B hB).ennreal_toReal).aestronglyMeasurable (eM fun a=>by
    have:=e a;change ‖g a*(κ a).real B‖<=_; rw[fZ, f6 (gk (n a) gV)];exact f9 (n a) jB)
 have E:∫⁻ a,ofReal (g a)*κ a B∂lam = ofReal (∫ a,g a*(κ a).real B∂lam):=by
  rw[gY v (eM fun a=>gk (n a) gV)];refine lintegral_congr fun a => ?_
  have:=e a;rw[m5 (n a),j3,ENNReal.ofReal_toReal (jo _ _)]
 rw[j3,q B hB,E, ix (iq fun a=>gk (n a) gV)]
private noncomputable def bT {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace eC H]
 [MeasurableSpace A] (lam : fI A) (w : A -> H →L[ℝ] eC) (g : A -> eC)
 (κ : A -> fI gf) (J : ∀ u, fe (fun a => w a u)) (K : fe g)
 (v : fb g lam) (q : ∀ a, 0 ≤ g a) (p : ∀ a u, |w a u| ≤ g a * ‖u‖)
 (b : ∀ a, fF (κ a))
 (e : ∀ B, fd B -> fe (fun a => κ a B))
 (B : Set gf) (N : fd B) : fS H :=
 LinearMap.mkContinuous {
    toFun:=fun u=>∫ a,w a u*(κ a).real B∂lam
    map_add':=fun o n=>by
     have E:∀u,fb (fun a=>w a u*(κ a).real B) lam:=fun u =>
      (v.mul_const ‖u‖).mono' ((J u).mul (e B N).ennreal_toReal).aestronglyMeasurable (eM fun a=>by
        have:=b a;rw[fZ,gK,f6 gV];exact (f9 (go _) jB).trans (p a u))
     simp_rw[map_add,add_mul]; exact i9 (E o) (E n)
    map_smul':=fun c u=>by dsimp only[RingHom.id_apply];simp_rw[nf,gC,ip]; exact gh c _ }
  (∫ a,g a*(κ a).real B∂lam)
  fun u=>by
   refine (gQ).trans ?_
   have E:fb (fun a=>g a*(κ a).real B*‖u‖) lam :=
    (v.mono' (K.mul (e B N).ennreal_toReal).aestronglyMeasurable (eM fun a=>by
      have:=b a;change ‖g a*(κ a).real B‖<=_; rw[fZ, f6 (gk (q a) gV)]
      exact f9 (q a) jB)).mul_const ‖u‖
   refine (gH (eM fun _=>go _) E (eM fun a => ?_)).trans_eq (iF _ _)
   change |_ * _|<=_; rw[gK,f6 gV];exact (f4 (p a u) gV).trans_eq (by ring)
private noncomputable def cn {H A : Type*} [NormedAddCommGroup H]
 [InnerProductSpace eC H] [MeasurableSpace A] (lam : fI A) (w : A -> H →L[ℝ] eC)
 (g : A -> eC) (κ : A -> fI gf) (q : ∀ u, fe (fun a => w a u))
 (E : fe g) (p : fb g lam) (e : ∀ a, 0 ≤ g a)
 (v : ∀ a u, |w a u| ≤ g a * ‖u‖) (b : ∀ a, fF (κ a))
 (o : ∀ B, fd B -> fe (fun a => κ a B)) :
 fT gf (fS H) where
 measureOf' B:=@dite (fS H) (fd B) (Classical.propDecidable _)
  (fun hB=>bT lam w g κ q E p e v b o B hB) (fun _=>0)
 empty':=by rw[lb MeasurableSet.empty]; ext u;change ∫ a,w a u*(κ a).real ∅∂lam=0; simp
 not_measurable' B hB:=dif_neg hB
 m_iUnion' f hf hd:=by
  have K:∀B (hB:fd B), ‖bT lam w g κ q E p e v b o B hB‖ <= ∫ a,g a*(κ a).real B∂lam:=fun B hB =>
   LinearMap.mkContinuous_norm_le _ (iq fun a=>gk (e a) gV) _
  have u4:∀B,fd B->fb (fun a=>g a*(κ a).real B) lam :=
   fun B hB=>p.mono' (E.mul (o B hB).ennreal_toReal).aestronglyMeasurable (eM fun a=>by
     have:=b a;change ‖g a*(κ a).real B‖<=_; rw[fZ, f6 (gk (e a) gV)];exact f9 (e a) jB)
  rw[hasSum_iff_tendsto_nat_of_summable_norm]
  · classical
    rw[lb (MeasurableSet.iUnion hf)];have u9:∀n,(if h:fd (f n) then
     bT lam w g κ q E p e v b o (f n) h else 0) =
     bT lam w g κ q E p e v b o (f n) (hf n) :=
     fun n=>lb (hf n)
    simp_rw[u9];rw[k2];intro ε u6;let R:ℕ->Set L2Unit:=fun N=>⋃ n,⋃ (_:N<=n),f n
    have O:∀N,fd (R N):=fun N =>
     MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun _=>hf n
    have u1:∀N,bT lam w g κ q E p e v b o (⋃ n,f n) (MeasurableSet.iUnion hf) -
     ∑ n∈e8 N,bT lam w g κ q E p e v b o (f n) (hf n) =
     bT lam w g κ q E p e v b o (R N) (O N):=fun N=>by
     ext u;simp only[sub_apply,sum_apply,bT,
      LinearMap.mkContinuous_apply,LinearMap.coe_mk,AddHom.coe_mk]
     have Z:∀B,fd B->fb (fun a=>w a u*(κ a).real B) lam := fun B hB=>(p.mul_const ‖u‖).mono'
       ((q u).mul (o B hB).ennreal_toReal).aestronglyMeasurable
       (eM fun a=>by have:=b a;rw[fZ,gK,f6 gV];exact (f9 (go _) jB).trans (v a u))
     rw[<-iZ _ fun n _=>Z (f n) (hf n), <-j0 (Z _ (MeasurableSet.iUnion hf))
       (mC _ fun n _=>Z (f n) (hf n))]
     refine gb (eM fun a => ?_)
     have:=b a;have X:(⋃ n,f n)=(⋃ n∈e8 N,f n)∪R N:=by
      ext z; simp only[R,mE,mem_union,iv];exact⟨fun⟨n,Q⟩=>if h:n<N then Or.inl ⟨n,h,Q⟩
       else Or.inr ⟨n,le_of_not_gt h,Q⟩,
       fun h=>h.elim (fun⟨n,_,Q⟩=>⟨n,Q⟩) (fun⟨n,_,Q⟩=>⟨n,Q⟩)⟩
     have v0:Disjoint (⋃ n∈e8 N,f n) (R N) := Set.disjoint_left.mpr fun z h1 h2=>by
       simp only[R,mE,iv] at h1 h2;rcases h1 with ⟨h8,hl,J⟩; rcases h2 with ⟨v2,hg,T⟩
       exact Set.disjoint_left.mp (hd (by omega)) J T
     dsimp only;rw[X,measureReal_union (h₁:=jo _ _) (h₂:=jo _ _) v0 (O N),
      measureReal_biUnion_finset (fun i _ j _ h6=>hd h6) (fun i _=>hf i),
      <-gN]; ring
    have W:Tendsto (fun N=>∫ a,g a*(κ a).real (R N)∂lam) fi (fE 0):=by
     rw[show (0:eC)=∫ _a:A,(0:eC)∂lam by simp];exact gw g
      (fun N=>(u4 (R N) (O N)).aestronglyMeasurable) p
      (fun N=>eM fun a=>by
       have:=b a;change ‖g a*(κ a).real (R N)‖<=_; rw[fZ, f6 (gk (e a) gV)];exact f9 (e a) jB)
      (eM fun a=>by
       have:=b a;have h0:Tendsto (fun N=>κ a (R N)) fi (fE 0):=by
        have u8:(⋂ N,R N) = ∅:=Set.eq_empty_iff_forall_notMem.mpr fun z hz=>by
         simp only[R,nc,mE] at hz;obtain⟨u0,_,U⟩:=hz 0;obtain⟨h8,u5,J⟩:=hz (u0+1)
         exact Set.disjoint_left.mp (hd (by omega)) U J
        have u3:=mH (μ:=κ a) (s:=R) (fun N=>(O N).nullMeasurableSet) (fun N₁ N₂ hle z hz=>by
          simp only[R,mE] at hz ⊢;rcases hz with ⟨n,Q,u7⟩; exact⟨n,hle.trans Q,u7⟩)
         ⟨0,jo _ _⟩
        rw[u8,measure_empty] at u3; exact u3
       have v1:Tendsto (fun N=>(κ a).real (R N)) fi (fE 0):=by
        have ht:=(ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0;simp only[n2] at ht; exact ht
       simpa only[jh] using v1.const_mul (g a))
    obtain⟨u2,Y⟩:=(Metric.tendsto_atTop.mp W) ε u6;refine⟨u2,fun N hN => ?_⟩
    rw[jg,nC,u1 N];exact (K (R N) (O N)).trans_lt (by
     have:=Y N hN;rwa[gJ,jr,f6 (iq fun a=>gk (e a) gV)] at this)
  · refine Summable.of_nonneg_of_le (fun _=>gG _)
     (fun n=>by classical rw[lb (hf n)]; exact K (f n) (hf n))
     (summable_of_sum_le (c:=∫ a,g a∂lam) (fun _=>iq fun a =>
      gk (e a) gV) fun s => ?_)
    rw[<-iZ s fun n _=>u4 (f n) (hf n)];refine gH (eM fun a=>ku fun n _ =>
     gk (e a) gV) p (eM fun a => ?_)
    have:=b a;dsimp only; rw[<-gN,<-measureReal_biUnion_finset (fun i _ j _ h6=>hd h6)
     (fun i _=>hf i)]
    exact f9 (e a) jB
private lemma bY {A : Type*} [MeasurableSpace A] {κ : A -> fI gf} (e : ∀ a, fF (κ a))
 (q : ∀ B, fd B -> fe (fun a => κ a B))
 {F : gf -> eC} (o : fe F) {C : eC} (E : 0 ≤ C) (w : ∀ z, |F z| ≤ C) :
 fe (fun a=>∫ z,F z ∂κ a):=by
 have p:(0:eC)∈Icc (-C) C:=⟨m7 E,E⟩;let b:=SimpleFunc.approxOn F o (Icc (-C) C) 0 p
 have v:∀n z,|b n z|<=C:=fun n z=>eU (SimpleFunc.approxOn_mem o p n z)
 refine kW (f:=fun n a=>∫ z,b n z ∂κ a) (fun n=>by
   have J:(fun a=>∫ z,b n z ∂κ a) =
    fun a=>∑ y∈(b n).range,(κ a (b n ⁻¹' {y})).toReal*y:=funext fun a=>by
    have:=e a;simpa only[j3,gC] using SimpleFunc.integral_eq_sum (b n)
     (au (b n).measurable.aestronglyMeasurable C (eM (v n)))
   rw[J]; exact hJ _ fun y _ =>
    (q _ ((b n).measurableSet_preimage {y})).ennreal_toReal.mul_const y)
  (tendsto_pi_nhds.mpr fun a=>by
   have:=e a;exact gw (fun _=>C) (fun n=>(b n).measurable.aestronglyMeasurable) (f7 C)
    (fun n=>eM fun z=>(fZ _).trans_le (v n z))
    (eM fun z=>SimpleFunc.tendsto_approxOn o p (by rw[closure_Icc]; exact kR (w z))))
private lemma cp {H A : Type*} [NormedAddCommGroup H]
 [InnerProductSpace eC H] [MeasurableSpace A] {lam : fI A} {w : A -> H →L[ℝ] eC}
 {g : A -> eC} {κ : A -> fI gf} (Z : ∀ u, fe (fun a => w a u))
 (E : fe g) (O : fb g lam) (N : ∀ a, 0 ≤ g a)
 (h0 : ∀ a u, |w a u| ≤ g a * ‖u‖) (e : ∀ a, fF (κ a))
 (hκm : ∀ B, fd B -> fe (fun a => κ a B)) :
 let V:=cn lam w g κ Z E O N h0 e hκm
 (∀B,fd B->∀u,(V B) u=∫ a,w a u*(κ a).real B∂lam) /\
 V.variation<=aJ lam g κ E hκm /\
 V.variation univ<=ofReal (∫ a,g a∂lam) /\
 fG V.variation /\
 (∀(u:H) (F:gf->eC) (C:eC),fe F->0<=C->(∀z,|F z|<=C) ->
  (∫ᵛ z,F z ∂•V) u=∫ a,w a u*(∫ z,F z ∂κ a)∂lam):=by
 intro V;obtain⟨u5,u8,h8⟩:=bs E O N e hκm;have v3:∀B,fd B->∀u,(V B) u=∫ a,w a u*(κ a).real B∂lam :=
  fun B hB u=>by
   classical
   change (if h:fd B then
    bT lam w g κ Z E O N h0 e hκm B h else 0) u = _
   rw[lb hB]; rfl
 have J:V.variation<=aJ lam g κ E hκm:=by
  refine V.variation_le_of_forall_enorm_le fun B hB => ?_
  have hn:‖V B‖<=(aJ lam g κ E hκm).real B:=by
   rw[h8 B hB]
   classical
   change ‖if h:fd B then
    bT lam w g κ Z E O N h0 e hκm B h else 0‖<=_
   rw[lb hB];exact LinearMap.mkContinuous_norm_le _ (iq fun a=>gk (N a) gV) _
  have:=u5
  calc ‖V B‖ₑ = ofReal ‖V B‖:=(nV (V B)).symm
    _<=ofReal ((aJ lam g κ E hκm).real B):=iz hn
    _ = (aJ lam g κ E hκm) B :=
       ENNReal.ofReal_toReal (jo _ B)
 have U:V.variation univ<=ofReal (∫ a,g a∂lam):=by
  refine (J univ).trans_eq ?_
  rw[u8 univ MeasurableSet.univ];simp_rw[fun a=>@measure_univ _ _ (κ a) (e a),jE]
  exact (gY O (eM N)).symm
 have W:fG V.variation:=⟨gI U kO⟩;refine⟨v3,J,U,W,fun u F C h7 hC u1 => ?_⟩
 let gp:A->eC:=fun a=>max (w a u) 0
 let gn:A->eC:=fun a=>max (-w a u) 0
 have p:fe gp:=(Z u).max fM;have v:fe gn:=(Z u).neg.max fM
 have Q:fb gp lam:=(O.mul_const ‖u‖).mono' p.aestronglyMeasurable (eM fun a=>by
   rw[fZ,f6 (gB _ _)];exact max_le ((jX _).trans (h0 a u)) (gk (N a) (gG u)))
 have R:fb gn lam:=(O.mul_const ‖u‖).mono' v.aestronglyMeasurable (eM fun a=>by
   rw[fZ,f6 (gB _ _)];exact max_le ((nM _).trans (h0 a u)) (gk (N a) (gG u)))
 obtain⟨p0,_,v7⟩:=bs p Q (fun _=>gB _ _) e hκm;obtain⟨p1,_,v8⟩:=bs v R (fun _=>gB _ _) e hκm
 let u9:=aJ lam gp κ p hκm;let v0:=aJ lam gn κ v hκm
 have u6:∀B,fd B->(V B) u=u9.real B-v0.real B:=fun B hB=>by
  rw[v3 B hB,v7 B hB,v8 B hB, <-j0 (f:=fun a=>gp a*(κ a).real B) (g:=fun a=>gn a*(κ a).real B)
   (Q.mono' (p.mul (hκm B hB).ennreal_toReal).aestronglyMeasurable (eM fun a=>by
     have:=e a; rw[fZ,f6 (gk (gB _ _) gV)]; exact f9 (gB _ _) jB))
   (R.mono' (v.mul (hκm B hB).ennreal_toReal).aestronglyMeasurable (eM fun a=>by
     have:=e a; rw[fZ,f6 (gk (gB _ _) gV)]; exact f9 (gB _ _) jB))]
  exact gb (eM fun a=>by
   have:gp a-gn a=w a u:=by
    dsimp only[gp,gn]; rcases ky 0 (w a u) with h | h
    · rw[jM h,iA (by linarith),jr]
    · rw[iA h,jM (by linarith),mx,neg_neg]
   dsimp only; rw[<-sub_mul,this])
 rw[@a8 H _ _ V W u u9 v0 p0 p1 u6 F h7 C hC u1];have o:∀(q:A->eC) (K:fe q) (u0:fb q lam)
  (T:∀a,0<=q a),
  ∫ z,F z∂(aJ lam q κ K hκm) = ∫ a,q a*(∫ z,F z ∂κ a)∂lam:=fun q K u0 T=>by
  obtain⟨v9,_,v6⟩:=bs K u0 T e hκm;have:=v9
  let b:=SimpleFunc.approxOn F h7 (Icc (-C) C) 0 ⟨by linarith,hC⟩
  have h6:∀n z,|b n z|<=C:=fun n z =>
   eU (SimpleFunc.approxOn_mem h7 (show (0:eC)∈Icc (-C) C from ⟨by linarith,
                                                                    hC⟩) n z)
  have v1:∀z,Tendsto (fun n=>b n z) fi (fE (F z)):=fun z =>
   SimpleFunc.tendsto_approxOn h7 (show (0:eC)∈Icc (-C) C from ⟨by linarith,
                                                                    hC⟩) (by simp[abs_le.mp (u1 z)])
  have u2:∀n,∫ z,b n z∂(aJ lam q κ K hκm) = ∫ a,q a*(∫ z,b n z ∂κ a)∂lam:=fun n=>by
   have v2:∀ μ:fI gf,[IsFiniteMeasure μ] ->
    ∫ z,b n z ∂μ=∑ y∈(b n).range,μ.real (b n ⁻¹' {y})*y:=fun μ _=>by
    rw[SimpleFunc.integral_eq_sum (b n) (au (b n).measurable.aestronglyMeasurable C (eM (h6 n)))]
    exact ga rfl fun y _=>gC _ _
   rw[v2];have u4:∀y∈(b n).range, (aJ lam q κ K hκm).real (b n ⁻¹' {y})*y =
     ∫ a,q a*(κ a).real (b n ⁻¹' {y})*y∂lam:=fun y _=>by
    rw[v6 _ ((b n).measurableSet_preimage {y}),<-iF]
   rw[ga rfl u4];have u7:∀y∈(b n).range, fb (fun a=>q a*(κ a).real (b n ⁻¹' {y})*y) lam:=fun y _ =>
    (u0.mono' (K.mul (hκm _ ((b n).measurableSet_preimage {y})).ennreal_toReal).aestronglyMeasurable
     (eM fun a=>by
      have:=e a;change ‖q a*(κ a).real (b n ⁻¹' {y})‖<=q a;rw[fZ,f6 (gk (T a) gV)]
      exact f9 (T a) jB)).mul_const y
   rw[<-iZ _ u7];exact gb (eM fun a=>by
    have:=e a; dsimp only; rw[v2 (κ a),gN];exact ga rfl fun y _=>by ring)
  have v5:∀n,fe (fun a=>∫ z,b n z ∂κ a):=fun n=>by
   have he:(fun a=>∫ z,b n z ∂κ a)=fun a =>
    ∑ y∈(b n).range,(κ a).real (b n ⁻¹' {y})*y:=funext fun a=>by
    have:=e a;rw[SimpleFunc.integral_eq_sum (b n) (au
     (b n).measurable.aestronglyMeasurable C (eM (h6 n)))]
    exact ga rfl fun y _=>gC _ _
   rw[he]; exact hJ _ fun y _ =>
    (hκm _ ((b n).measurableSet_preimage {y})).ennreal_toReal.mul_const y
  have u3:∀a,Tendsto (fun n=>∫ z,b n z ∂κ a) fi (fE (∫ z,F z ∂κ a)):=fun a=>by
   have:=e a;exact gw (fun _=>C) (fun n=>(b n).measurable.aestronglyMeasurable) (f7 C)
    (fun n=>Eventually.of_forall fun z=>by simpa[Real.norm_eq_abs] using h6 n z)
    (eM v1)
  have hl:=gw (μ:=aJ lam q κ K hκm) (fun _=>C) (fun n=>(b n).measurable.aestronglyMeasurable) (f7 C)
   (fun n=>Eventually.of_forall fun z=>by simpa[Real.norm_eq_abs] using h6 n z)
   (eM v1)
  have hr:=gw (fun a=>q a*C) (fun n=>(K.mul (v5 n)).aestronglyMeasurable) (u0.mul_const C)
   (fun n=>eM fun a=>by
    have:=e a;dsimp only[Pi.mul_apply]; rw[fZ,gK,f6 (T a)];refine f2 ((gQ).trans ?_) (T a)
    exact (gH (eM fun _=>go _) (f7 C) (eM (h6 n))).trans (by simp[probReal_univ]))
   (eM fun a=>(u3 a).const_mul (q a))
  exact ie hl (hr.congr fun n=>(u2 n).symm)
 have X:fa (fun a=>∫ z,F z ∂κ a) lam := (bY e hκm h7 hC u1).aestronglyMeasurable
 have Y:∀a,|∫ z,F z ∂κ a|<=C:=fun a=>by
  have:=e a;exact (gQ).trans ((gH (eM fun _=>go _) (f7 C) (eM u1)).trans (by simp[probReal_univ]))
 rw[o gp p Q fun _=>gB _ _, o gn v R fun _=>gB _ _, <-j0 (f:=fun a=>gp a*∫ z,F z ∂κ a)
   (g:=fun a=>gn a*∫ z, F z ∂κ a) ((Q.mul_const C).mono' (p.aestronglyMeasurable.mul X)
   (eM fun a=>by rw[fZ,gK,f6 (gB _ _)];exact f2 (Y a) (gB _ _)))
  ((R.mul_const C).mono' (v.aestronglyMeasurable.mul X) (eM fun a=>by
    rw[fZ,gK,f6 (gB _ _)];exact f2 (Y a) (gB _ _)))]
 refine gb (eM fun a => ?_)
 dsimp only; rw[<-sub_mul]; congr 1; dsimp only[gp,gn];rcases ky 0 (w a u) with h | h
 · rw[jM h,iA (by linarith),jr]
 · rw[iA h,jM (by linarith),mx,neg_neg]
/-! ### Part 5.2: Critical Planar Dimension `d=2` (Theorem 6) -/
private lemma cB {v s r : eC} (p : 0 < v) (hr : 0 ≤ r) : (fy v.toNNReal).real {y:eC | |y+s|<=r} <=
  2*r/√(2*π*v):=by
 have e:v.toNNReal≠0:=(js p).ne';have b:((v.toNNReal:ℝ≥0):eC)=v:=g9 v p.le
 have n:{y:eC | |y+s|<=r} = Icc (-s-r) (-s+r):=by
  ext y; simp only[nP,abs_le]; constructor<;>intro⟨h1,h2⟩<;>constructor<;>linarith
 rw[n,j3,fy,jJ 0 e, lB _ ja];have o:∫⁻ y in Icc (-s-r) (-s+r),gaussianPDF 0 v.toNNReal y <=
  ∫⁻ _ in Icc (-s-r) (-s+r),ofReal ((√(2*π*v))⁻¹) :=
  md fM fun y _=>by
   rw[gaussianPDF,i6,b];exact iz (f9 (by positivity) (np (by rw[jr,nO,neg_nonpos]; positivity)))
 refine (mR (by simp[ENNReal.mul_eq_top]) o)
  |>.trans_eq ?_
 rw[oa,nH,ENNReal.toReal_mul, ix (by positivity),ix (by linarith)];ring
private lemma dR (N : ℕ) : ∑ m∈e8 N,((m:eC)+1)⁻¹<=4*log ((N:eC)+2):=by
 have hsum':∀n:ℕ,1<=n -> ∑ m∈e8 n,((m:eC)+1)⁻¹<=1+log (n:eC):=by
  intro n hn; induction n with
  | zero=>omega
  | succ k e =>
   rcases k with _ | j
   · simp
   · rw[g6];have ih':=e (Nat.succ_pos j);have h:=mu
      (show (0:eC)<((j+2:ℕ):eC)/((j+1:ℕ):eC) by positivity)
     rw[Real.log_div (by positivity) (by positivity),inv_div] at h
     have he:1-((j+1:ℕ):eC)/((j+2:ℕ):eC)=(((j+1:ℕ):eC)+1)⁻¹:=by field_simp; push_cast; ring
     have hc:((j+2:ℕ):eC)=((j+1+1:ℕ):eC):=rfl;linarith
 have b:(1/2:eC)<=log ((N:eC)+2) := (show (1/2:eC)<=log 2 by
   linarith[mu (two_pos:(0:eC)<2)]).trans
   (nI two_pos (by linarith[jl (α:=eC) N]))
 rcases oe N with rfl | hNp
 · simp; linarith
 · have hm:log (N:eC)<=log ((N:eC)+2) := nI (by exact_mod_cast hNp) (by linarith)
   linarith[hsum' N hNp]
private lemma bZ {d : ℕ} {μ : fI gf} (K : IsBesselBridgeLaw d μ) : fF μ/\fb (fun z:gf=>‖z‖^2) μ /\
 fb (fun z:gf=>‖z‖) μ/\∫ z:gf,‖z‖^2 ∂μ=(d:eC)/6:=by
 have O:μ=(ba d).map (fun b=>fW (radialPath (aS d) b)) :=
  (besselBridgeLaw_exists_unique d).1.choose_spec.2 μ K |>.trans
   ((besselBridgeLaw_exists_unique d).1.choose_spec.2 _ ⟨cd d,inferInstance,ba d,aS d,
     aK d,rfl⟩).symm
 rw[O];have p:=aK d;have:fF (ba d):=p.1;have J:∀b,ff (radialPath (aS d) b) (eE):=fun b =>
  (continuousOn_finsetSum _ fun r _=>((p.2.1 r b).1).pow 2).sqrt
 have w:fe (fun b=>fW (radialPath (aS d) b)) := ah J fun t ht =>
   (hJ _ fun r _=>(p.2.2.1 r t ht).pow_const 2).sqrt
 have v:fF ((ba d).map fun b=>fW (radialPath (aS d) b)) := gx w.aemeasurable
 have n:∀b,‖fW (radialPath (aS d) b)‖^2 = ∑ r:Fin d,‖fW (aS d r b)‖^2:=fun b=>by
  rw[aR (aa (J b))];have N:∀x,(radialPath (aS d) b x)^2 = ∑ r:Fin d,(aS d r b x)^2:=fun x =>
   hH (ku fun r _=>iQ _)
  simp_rw[N];rw[iZ _ fun r _=>(aa (p.2.1 r b).1).integrable_sq];exact ga rfl fun r _ =>
   (aR (aa (p.2.1 r b).1)).symm
 have e:∀r:Fin d, fb (fun b=>‖fW (aS d r b)‖^2) (ba d) /\
  ∫ b,‖fW (aS d r b)‖^2∂(ba d)=1/6:=fun r=>by
  have Q:gX (ba d) (aS d r) := ⟨p.1,p.2.1 r,p.2.2.1 r,fun m a t ht=>by
    simpa[Pi.single_apply] using p.2.2.2 m (fun s j=>if s=r then a j else 0) t ht⟩
  exact a7 Q
 have q:fb (fun b=>‖fW (radialPath (aS d) b)‖^2) (ba d) := (mC _ fun r _=>(e r).1).congr
   (eM fun b=>(n b).symm)
 have o:fb (fun z:gf=>‖z‖^2) ((ba d).map fun b=>fW (radialPath (aS d) b)) :=
  (hD (jF.pow 2).aestronglyMeasurable w.aemeasurable).mpr q
 have E:fb (fun z:gf=>‖z‖) ((ba d).map fun b=>fW (radialPath (aS d) b)) :=
  (o.add (f7 (1:eC))).mono' jF.aestronglyMeasurable (eM fun z=>by
    dsimp only[Pi.add_apply]; rw[fZ,abs_norm];nlinarith[iQ (‖z‖-1)])
 refine⟨v,o,E,?_⟩
 rw[gz (f:=fun z:gf=>‖z‖^2) w.aemeasurable (jF.pow 2).aestronglyMeasurable, gb (eM n),
  iZ _ fun r _=>(e r).1]
 simp_rw[fun r=>(e r).2]; simp[div_eq_mul_inv]
private lemma ex {a t m : eC} (q : a ∈ eF) (v : t ≠ a) (p : 0 < m) (o : m ≤ t) (n : m ≤ 1 - t) :
 m * |t-a|<=bd a t t:=by
 have e:0<a:=q.1;have b:0<1-a:=eN q.2;unfold bd gg bridgeCov;rcases ke v with hlt | hgt
 · rw[n4,ij hlt.le,kC (sub_neg.mpr hlt),neg_sub];have h1:t-t*t-(t-t*a)^2/(a*(1-a)) =
    (t/a)*(a-t):=by field_simp[e.ne',b.ne']; ring
   rw[sq] at h1;exact (f4 (o.trans ((le_div_iff₀ e).mpr (f9 (p.le.trans o) q.2.le)))
    (iw hlt.le)).trans_eq h1.symm
 · rw[n4,iR hgt.le,gF (eN hgt)];have h1:t-t*t-(a-t*a)^2/(a*(1-a)) =
    ((1-t)/(1-a))*(t-a):=by field_simp[e.ne',b.ne']; ring
   rw[sq] at h1;exact (f4 (n.trans ((le_div_iff₀ b).mpr (f9 (p.le.trans n)
     (by linarith[q.1])))) (iw hgt.le)).trans_eq h1.symm
private lemma c3 {N k : ℕ} (hk : k < N) : ∑ j∈(e8 N).erase k,|(j:eC)-(k:eC)|⁻¹ <=
  2*∑ n∈e8 N,((n:eC)+1)⁻¹:=by
 let J:=(e8 N).erase k;have R:∑ j∈J.filter (· < k),|(j:eC)-k|⁻¹ <= ∑ n∈e8 N,((n:eC)+1)⁻¹:=by
  let g:ℕ->ℕ:=fun j=>k-1-j
  have e:Set.InjOn g ↑(J.filter (· < k)) :=
   fun j₁ h₁ j₂ h₂ (T:k-1-j₁=k-1-j₂)=>by have:=(jS h₁).2; have:=(jS h₂).2; omega
  have b:(J.filter (· < k)).image g⊆e8 N:=fun n K=>by
   obtain⟨j,p,rfl⟩:=kv K;rcases jS p with ⟨_,q⟩
   have O:k<=N:=by
    by_contra hnk
    have:j<N:=eV (iY (jS p).1);omega
   dsimp only[g]; exact Finset.mem_range.mpr (by omega)
  calc ∑ j∈J.filter (· < k),|(j:eC)-k|⁻¹
    _ = ∑ j∈J.filter (· < k),((g j:eC)+1)⁻¹:=ga rfl fun j p=>by
       have q:=(jS p).2
       rw[kC (sub_neg.mpr (by exact_mod_cast q))]; congr 1
       dsimp only[g]; rw[mV (by omega),mV (by omega)]; push_cast; ring
    _ = ∑ n∈(J.filter (· < k)).image g,((n:eC)+1)⁻¹ :=
       (nt (f:=fun n:ℕ=>((n:eC)+1)⁻¹) e).symm
    _<=_:=kn b fun _ _ _=>by positivity
 have Q:∑ j∈J.filter (fun j=>¬j<k),|(j:eC)-k|⁻¹ <= ∑ n∈e8 N,((n:eC)+1)⁻¹:=by
  let g:ℕ->ℕ:=fun j=>j-k-1
  have e:Set.InjOn g ↑(J.filter (fun j=>¬j<k)) := fun j₁ h₁ j₂ h₂ (T:j₁-k-1=j₂-k-1)=>by
    rcases jS h₁ with ⟨E,_⟩; rcases jS h₂ with ⟨w,_⟩
    have:=jU E; have:=jU w; omega
  have b:(J.filter (fun j=>¬j<k)).image g⊆e8 N:=fun n K=>by
   obtain⟨j,p,rfl⟩:=kv K;rcases jS p with ⟨o,_⟩
   have:=jU o;have:=eV (iY o);dsimp only[g]; exact Finset.mem_range.mpr (by omega)
  calc ∑ j∈J.filter (fun j=>¬j<k),|(j:eC)-k|⁻¹
    _ = ∑ j∈J.filter (fun j=>¬j<k),((g j:eC)+1)⁻¹:=ga rfl fun j p=>by
       rcases jS p with ⟨o,_⟩
       have v:k<j:=by have:=jU o; omega
       rw[gF (eN (by exact_mod_cast v))]; congr 1
       dsimp only[g]; rw[mV (by omega),mV (by omega)]; push_cast; ring
    _ = ∑ n∈(J.filter (fun j=>¬j<k)).image g,((n:eC)+1)⁻¹ :=
       (nt (f:=fun n:ℕ=>((n:eC)+1)⁻¹) e).symm
    _<=_:=kn b fun _ _ _=>by positivity
 rw[<-Finset.sum_filter_add_sum_filter_not J (· < k),two_mul];exact kh R Q
private lemma d7 {v a b c₀ p₁ B : eC} (X : 0 < v) (J : a ≤ b)
 (n : 0 ≤ c₀) (q : 0 ≤ p₁) (_hB : 0 ≤ B) {g : eC -> eC -> eC}
 (w : fe (Function.uncurry g)) (o : ∀ x y, 0 ≤ g x y) (E : ∀ x y, g x y ≤ B)
 (R : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, c₀ ≤ g x y)
 (K : ∀ x ∈ Icc a b, p₁ ≤ fJ v.toNNReal x) :
 c₀*p₁^2*(b-a)^2 <= ∫ x,(∫ y,g x y∂fy v.toNNReal)∂fy v.toNNReal:=by
 let O:=fy v.toNNReal;have p:v.toNNReal≠0:=(js X).ne';have T:∀x,fb (fun y=>g x y) O:=fun x =>
  au (w.comp (fM.prodMk fP)).aestronglyMeasurable B (eM fun y=>by rw[f6 (o x y)]; exact E x y)
 have h1:∀x∈Icc a b,c₀*p₁*(b-a)<=∫ y,g x y∂O:=fun x Q=>by
  rw[iU p]; simp_rw[gC];have W:fb (fun y=>fJ v.toNNReal y*g x y) volume :=
   ((kK 0 v.toNNReal).mul_const B).mono' ((measurable_gaussianPDFReal _ _).mul
     (w.comp (fM.prodMk fP))).aestronglyMeasurable
    (eM fun y=>by rw[fZ,f6 (gk (gL _ _ _) (o x y))];exact f2 (E x y) (gL _ _ _))
  calc c₀*p₁*(b-a)=∫ _ in Icc a b,p₁*c₀:=by
        rw[me,gC,Real.volume_real_Icc_of_le J]; ring
    _<=∫ y in Icc a b,fJ v.toNNReal y*g x y :=
       setIntegral_mono_on (ln (hs:=l1.ne)) W.integrableOn
        ja fun y U =>
         g8 (K y U) (R x Q y U) n (gL _ _ _)
    _<=_:=nl W (eM fun y =>
       gk (gL _ _ _) (o x y))
 rw[iU p]; simp_rw[gC];have e:fa (fun x=>∫ y,g x y∂O) volume :=
  (StronglyMeasurable.integral_prod_right' w.stronglyMeasurable).aestronglyMeasurable
 have N:fb (fun x=>fJ v.toNNReal x*∫ y,g x y∂O) volume := ((kK 0 v.toNNReal).mul_const B).mono'
   ((measurable_gaussianPDFReal _ _).aestronglyMeasurable.mul e)
   (eM fun x=>by
    rw[fZ,f6 (gk (gL _ _ _) (iq fun y=>o x y))];exact f2
     ((ly (T x) (f7 B) fun y=>E x y).trans (by simp))
     (gL _ _ _))
 calc c₀*p₁^2*(b-a)^2=∫ _ in Icc a b,p₁*(c₀*p₁*(b-a)):=by
       rw[me,gC,Real.volume_real_Icc_of_le J]; ring
   _<=∫ x in Icc a b,fJ v.toNNReal x*∫ y,g x y∂O :=
      setIntegral_mono_on (ln (hs:=l1.ne)) N.integrableOn
       ja fun x Q =>
        g8 (K x Q) (h1 x Q) (gk (gk n q) (iw J))
         (gL _ _ _)
   _<=_:=nl N (eM fun x =>
      gk (gL _ _ _) (iq fun y=>o x y))
private lemma et {c d m_end c₀ L_N η a : eC} {N k m : ℕ}
 (u9 : c < d) (K : 0 < m_end) (v8 : m_end = min c (1 - d))
 (u7 : c₀ = √(m_end * (d - c)) / 8)
 (v0 : 0 < (N : eC)) (p2 : 0 < L_N) (q7 : L_N = log ((N : eC) + 2))
 (u8 : 0 < η) (v1 : η = c₀ / √((N : eC) * L_N))
 (hk : k < N) (ha : a ∈ eF)
 (pt : ℕ -> eC) (u4 : ∀ j, pt j = c + ((j : eC) + 1 / 2) / (N : eC) * (d - c))
 (Y : fV pt) (p1 : a = pt k)
 (u2 : ∀ j < N, pt j ∈ Icc c d) (X : ∀ j < N, pt j ∈ eF)
 (eJ : Fin m ≃ ↥((e8 N).erase k)) :
 let o:Fin m->eC:=fun i=>pt (eJ i).1
 let r2:eC->eC->eC:=fun u v=>√(u^2+v^2)
 let νp:fI (Fin m->eC) := ad.map (fun ω i=>ac ab a ω (o i))
 let E:eC->eC->(Fin m->eC)->(Fin m->eC)->eC:=fun b e w v₁ =>
  ∏ i:Fin m,e4 (r2 (w i+ae a (o i)*b) (v₁ i+ae a (o i)*e)/η)
 ∀b e:eC,(1/2:eC)<=∫ w,(∫ v₁,E b e w v₁ ∂νp) ∂νp:=by
 intro o r2 νp E b e;let J:=(e8 N).erase k;have h8:∀i,o i∈eE:=fun i =>
  fY (X (eJ i).1 (eV (iY (eJ i).2)))
 have v7:fe (fun ω i=>ac ab a ω (o i)) := measurable_pi_iff.mpr fun i =>
   (ag (o i)).sub (fM.mul (ag a))
 have:fF νp:=gx v7.aemeasurable;have u1:∀w v₁:Fin m->eC,
  1-(∑ i:Fin m,({p:eC × eC | |p.1+ae a (o i)*b|<=η /\
   |p.2+ae a (o i)*e|<=η}).indicator (fun _=>(1:eC)) (w i,v₁ i)) <=
  E b e w v₁:=fun w v₁=>by
  by_cases hex:∃i:Fin m,|w i+ae a (o i)*b|<=η /\
   |v₁ i+ae a (o i)*e|<=η
  · obtain⟨Q,u6⟩:=hex;have p6:(1:eC)<=∑ i:Fin m, ({p:eC × eC | |p.1+ae a (o i)*b|<=η /\
      |p.2+ae a (o i)*e|<=η}).indicator (fun _=>(1:eC)) (w i,v₁ i) :=
     calc (1:eC)=({p:eC × eC | |p.1+ae a (o Q)*b|<=η /\
           |p.2+ae a (o Q)*e|<=η}).indicator (fun _=>(1:eC))
           (w Q,v₁ Q):=(iu u6 (fun _=>(1:eC))).symm
       _<=_:=Finset.single_le_sum
          (f:=fun i:Fin m=>{p:eC × eC | |p.1+ae a (o i)*b|<=η /\
           |p.2+ae a (o i)*e|<=η}.indicator (fun _=>(1:eC)) (w i,v₁ i))
          (fun i _=>indicator_nonneg (fun _ _=>zero_le_one) _) (Finset.mem_univ Q)
    have q9:0<=E b e w v₁ := g7 fun _ _=>f1 _
    linarith
  · push Not at hex;have p9:(∑ i:Fin m,({p:eC × eC | |p.1+ae a (o i)*b|<=η /\
     |p.2+ae a (o i)*e|<=η}).indicator (fun _=>(1:eC))
     (w i,v₁ i))=0 :=
     jT fun i _=>ho (fun h=>not_lt.mpr h.2 (hex i h.1)) _
    have q1:E b e w v₁=1:=m4 fun i _ =>
     hQ<|(lf u8).mpr<|by
      by_cases h1:|w i+ae a (o i)*b|<=η
      · have h2:=hex i h1;exact h2.le.trans (Real.abs_le_sqrt (by
         have p7:=iQ (w i+ae a (o i)*b); linarith))
      · push Not at h1;exact h1.le.trans (Real.abs_le_sqrt (by
         have p7:=iQ (v₁ i+ae a (o i)*e); linarith))
    rw[p9,jr,q1]
 have u3:∀i:Fin m, ∫ p:(Fin m->eC) × (Fin m->eC), ({q:eC × eC | |q.1+ae a (o i)*b|<=η /\
    |q.2+ae a (o i)*e|<=η}).indicator (fun _=>(1:eC)) (p.1 i,p.2 i)
   ∂(νp.prod νp)<=(32*π*L_N)⁻¹ * |(eJ i:ℕ)-(k:eC)|⁻¹:=fun i=>by
  let A₀:Set eC:={x | |x+ae a (o i)*b|<=η};let A₁:Set eC:={x | |x+ae a (o i)*e|<=η};have p5:fd A₀ :=
   iM (kQ.measurable.comp (fP.add fM)) fM
  have p4:fd A₁ := iM (kQ.measurable.comp (fP.add fM)) fM;have v4:∫ p:(Fin m->eC) × (Fin m->eC),
   ({q:eC × eC | |q.1+ae a (o i)*b|<=η /\
    |q.2+ae a (o i)*e|<=η}).indicator (fun _=>(1:eC)) (p.1 i,p.2 i)
   ∂(νp.prod νp) =
   (νp.map (fun v=>v i)).real A₀*(νp.map (fun v=>v i)).real A₁:=by
   have q0:(fun p:(Fin m->eC) × (Fin m->eC) =>
    ({q:eC × eC | |q.1+ae a (o i)*b|<=η /\
     |q.2+ae a (o i)*e|<=η}).indicator (fun _=>(1:eC)) (p.1 i,p.2 i)) =
    fun p=>A₀.indicator (fun _=>(1:eC)) (p.1 i) *
     A₁.indicator (fun _=>(1:eC)) (p.2 i):=funext fun p=>by
    by_cases h0:p.1 i∈A₀
    · by_cases h1:p.2 i∈A₁
      · have v2:(p.1 i,p.2 i) ∈ {q:eC × eC |
         |q.1+ae a (o i)*b|<=η /\
         |q.2+ae a (o i)*e|<=η}:=⟨h0,h1⟩
        rw[iu v2, iu h0,iu h1,jE]
      · rw[ho (fun h=>h1 h.2),ho h1,jh]
    · rw[ho (fun h=>h0 h.1),ho h0,ka]
   rw[q0,oo (f:=fun v:Fin m->eC=>A₀.indicator (fun _=>(1:eC)) (v i))
    (g:=fun v:Fin m->eC=>A₁.indicator (fun _=>(1:eC)) (v i))]
   have h6:∀(A:Set eC),fd A -> ∫ v:Fin m->eC,A.indicator (fun _=>(1:eC)) (v i) ∂νp =
     (νp.map (fun v=>v i)).real A:=fun A hAm=>by
    change ∫ v:Fin m->eC,((fun v:Fin m->eC=>v i) ⁻¹' A).indicator (fun _=>(1:eC)) v ∂νp = _
    rw[iG ((g4 i) hAm),mr, map_measureReal_apply (g4 i) hAm]
   rw[h6 A₀ (iM (by fun_prop) fM), h6 A₁ (iM (by fun_prop) fM)]
  have v3:νp.map (fun v=>v i)=fy (bd a (o i) (o i)).toNNReal:=by
   rw[jv (g4 i) v7];exact cm ak ha (h8 i)
  have R:(eJ i).1≠k:=jU (eJ i).2;have Z:m_end*(d-c) * |(eJ i:ℕ)-(k:eC)| / N<=bd a (o i) (o i):=by
   have v9:=u2 (eJ i).1 (eV (iY (eJ i).2));have v5:|o i-a| = (d-c) * |(eJ i:ℕ)-(k:eC)| / N:=by
    dsimp only[o]; rw[p1,u4,u4];have:c+((eJ i:eC)+1/2)/N*(d-c)-(c+((k:eC)+1/2)/N*(d-c)) =
     ((d-c)/N)*((eJ i:eC)-k):=by ring
    rw[this,gK,gF (lv (eN u9) v0)]; ring
   have O:m_end * |o i-a|<=bd a (o i) (o i) := ex ha (fun he=>R (Y (he.trans p1))) K
     (v8 ▸ (iP c (1-d)).trans v9.1)
     (v8 ▸ (ia c (1-d)).trans (by linarith[v9.2]))
   rw[v5] at O;exact (kP (by ring)).trans O
  have W:(0:eC) < |((eJ i).1:eC)-k| := l9 (mM (by exact_mod_cast R));have T:0<bd a (o i) (o i) :=
   gj (lv (g5 (g5 K (eN u9)) (l9 (mM (by exact_mod_cast R)))) v0) Z
  rw[v4,v3];have q4:=cB T u8.le (s:=ae a (o i)*b);have q3:=cB T u8.le (s:=ae a (o i)*e)
  calc (fy (bd a (o i) (o i)).toNNReal).real A₀ *
        (fy (bd a (o i) (o i)).toNNReal).real A₁
    _ <= (2*η/√(2*π*bd a (o i) (o i)))^2:=by rw[sq]; exact g8 q4 q3 gV (by positivity)
    _ = 2*η^2/(π*bd a (o i) (o i)):=by rw[nd,hH (by positivity)]; ring
    _<=2*η^2/(π*(m_end*(d-c) * |((eJ i).1:eC)-k| / N)) :=
       kT (by positivity) (by positivity)
        (f2 Z io.le)
    _ = (32*π*L_N)⁻¹ * |((eJ i).1:eC)-k|⁻¹:=by
       rw[v1,u7]
       rw[nd,nd,hH (by positivity),hH (by positivity)]
       field_simp[io.ne',p2.ne',v0.ne',W.ne',K.ne',
        (eN u9).ne']; ring
 have U:∑ i:Fin m,(32*π*L_N)⁻¹ * |((eJ i).1:eC)-k|⁻¹<=1/2:=by
  rw[<-gN];have u0:∑ i:Fin m,|((eJ i).1:eC)-k|⁻¹ = ∑ j∈J,|(j:eC)-k|⁻¹:=by
   rw[<-Finset.sum_coe_sort J]; exact Equiv.sum_comp eJ fun j:↥J=>|(j.1:eC)-k|⁻¹
  have p3:∑ j∈J,|(j:eC)-k|⁻¹<=2*∑ n∈e8 N,((n:eC)+1)⁻¹:=c3 hk
  calc (32*π*L_N)⁻¹*∑ i:Fin m,|((eJ i).1:eC)-k|⁻¹
    _ <= (32*π*L_N)⁻¹*(8*L_N):=by
       refine f2 ?_ (by positivity)
       rw[u0]; linarith[dR N]
    _ = (4*π)⁻¹:=by field_simp[io.ne',p2.ne']; ring
    _<=1/2:=by rw[mT]; exact inv_anti₀ two_pos (by linarith[m9])
 have p8:fe (fun p:(Fin m->eC) × (Fin m->eC)=>E b e p.1 p.2) := iE _ fun i _=>fL.measurable.comp
   (by dsimp only[r2]; fun_prop)
 have v6:fb (fun p:(Fin m->eC) × (Fin m->eC)=>E b e p.1 p.2)
  (νp.prod νp):=au p8.aestronglyMeasurable 1
  (eM fun p=>by rw[f6 (g7 fun _ _=>f1 _)];exact ii (fun _ _=>f1 _) fun _ _=>gi _)
 have p0:∀i:Fin m,fb (fun p:(Fin m->eC) × (Fin m->eC) =>
  ({q:eC × eC | |q.1+ae a (o i)*b|<=η /\
   |q.2+ae a (o i)*e|<=η}).indicator (fun _=>(1:eC)) (p.1 i,p.2 i))
  (νp.prod νp):=fun i =>
  (f7 (1:eC)).indicator <| ((iM (kQ.measurable.comp (((g4 i).comp je).add fM)) fM).inter
   (iM (kQ.measurable.comp (((g4 i).comp i8).add fM)) fM))
 rw[<-jV _ v6];let h7:(Fin m->eC) × (Fin m->eC)->eC:=fun p=>∑ i:Fin m,
  ({q:eC × eC | |q.1+ae a (o i)*b|<=η /\
   |q.2+ae a (o i)*e|<=η}).indicator (fun _=>(1:eC)) (p.1 i,p.2 i)
 have u5:fb h7 (νp.prod νp):=mC _ fun i _=>p0 i
 have q2:∫ p,((1:eC)-h7 p)∂(νp.prod νp)<=∫ p,E b e p.1 p.2∂(νp.prod νp) :=
  ly ((f7 (1:eC)).sub u5) v6 fun p=>u1 p.1 p.2
 rw[j0 (f7 (1:eC)) u5,kp,i2,my, show ∫ p,h7 p∂(νp.prod νp)=∑ i:Fin m,_ from
   iZ _ fun i _=>p0 i] at q2
 linarith[(gR fun i _=>u3 i).trans U]
private lemma ed {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
 (e : fI α) (ν : fI β) [IsProbabilityMeasure e] [IsProbabilityMeasure ν]
 {g : α -> α -> eC} {s : α -> α -> β -> β -> eC} {C : eC}
 (U : fe (Function.uncurry g)) (W : ∀ x y, |g x y| ≤ C)
 (Q : fe (fun q : (α × β) × (α × β) => s q.1.1 q.2.1 q.1.2 q.2.2))
 (T : ∀ x y u v, 0 ≤ s x y u v) (R : ∀ x y u v, s x y u v ≤ 1) :
 ∫ q,g q.1.1 q.2.1*s q.1.1 q.2.1 q.1.2 q.2.2∂((e.prod ν).prod (e.prod ν)) =
  ∫ x,(∫ y,g x y*(∫ u,(∫ v,s x y u v ∂ν) ∂ν)∂e)∂e:=by
 let f:(α × β) × (α × β)->eC:=fun q=>g q.1.1 q.2.1*s q.1.1 q.2.1 q.1.2 q.2.2
 have J:fe f := (U.comp ((je.comp je).prodMk (je.comp i8))).mul Q;have K:∀q,|f q|<=C:=fun q=>by
  dsimp only[f]; rw[gK,f6 (T _ _ _ _)];exact (f9 (go _) (R _ _ _ _)).trans (W _ _)
 have O:fb f ((e.prod ν).prod (e.prod ν)) := au J.aestronglyMeasurable C (eM K)
 have N:∀b:α × β,∫ o,f (b,o)∂(e.prod ν) = ∫ y,(∫ v,f (b,(y,v)) ∂ν)∂e:=fun b =>
  jV _ (au (J.comp (fM.prodMk fP)).aestronglyMeasurable C (eM fun o=>K (b,o)))
 have E:fb (fun b=>∫ y,(∫ v,f (b,(y,v)) ∂ν)∂e) (e.prod ν):=by
  simpa only[<-N] using O.integral_prod_left
 change ∫ q,f q∂((e.prod ν).prod (e.prod ν)) = _;rw[jV _ O]; simp_rw[N]; rw[jV _ E]
 refine gb (eM fun x => ?_)
 have w:StronglyMeasurable (fun p:β × α=>∫ v,f ((x,p.1),(p.2,v)) ∂ν) :=
  StronglyMeasurable.integral_prod_right' (ν:=ν) (f:=fun r:(β × α) × β=>f ((x,r.1.1),(r.1.2,r.2)))
   (J.comp ((fM.prodMk (je.comp je)).prodMk ((i8.comp je).prodMk i8))).stronglyMeasurable
 have n:fb (fun p:β × α=>∫ v,f ((x,p.1),(p.2,v)) ∂ν) (ν.prod e) := au w.aestronglyMeasurable C
   (eM fun p=>gQ.trans ((gH (eM fun _=>go _) (f7 C) (eM fun v=>K ((x,p.1),(p.2,v)))).trans
     (by simp[probReal_univ])))
 dsimp only; rw[<-jV _ n,ob _ n];refine gb (eM fun y => ?_)
 dsimp only[f]; simp_rw[gh]
private lemma d1 {m : ℕ} {a η q₀ r₀ m₀ c₀ m_end C₁ : eC}
 {W : Fin m -> eC} {w : fI (Fin m -> eC)} [IsProbabilityMeasure w]
 (hv : 0 < a * (1 - a)) (Y : m_end ^ 2 ≤ a * (1 - a)) (T : 0 < m_end)
 (E : 0 < η) (Q : η ≤ c₀) (Z : 0 < r₀) (u1 : 0 < m₀)
 (K : 0 ≤ q₀) (u5 : q₀ + r₀ ≤ 1 / √2)
 (U : fk (eX))
 (h0 : ∀ x, |eX x| ≤ C₁)
 (N : ∀ p : eC × eC, p.1 ∈ Icc q₀ (q₀ + r₀) -> p.2 ∈ Icc q₀ (q₀ + r₀) →
  m₀ ≤ eX (√(p.1 ^ 2 + p.2 ^ 2)))
 (J : ∀ v o : eC, (1 / 2 : eC) ≤ ∫ n, (∫ e, (∏ i : Fin m, e4 (√((n i + ae a (W i) * v) ^ 2 +
    (e i + ae a (W i) * o) ^ 2) / η)) ∂w) ∂w) :
 (1/2)*m₀*((2*π*(a*(1-a)))⁻¹ * fQ (-(c₀^2/(2*m_end^2))))*(η*r₀)^2 <= ∫ v,(∫ o,eX (√(v^2+o^2)/η) *
   (∫ n,(∫ e,(∏ i:Fin m,e4 (√((n i+ae a (W i)*v)^2 + (e i+ae a (W i)*o)^2)/η))
     ∂w)∂w)∂fy (a*(1-a)).toNNReal)
   ∂fy (a*(1-a)).toNNReal:=by
 let r2:eC->eC->eC:=fun x y=>√(x^2+y^2)
 have _:=T;have X:(((a*(1-a)).toNNReal:ℝ≥0):eC)=a*(1-a):=g9 _ hv.le
 let p_lb:eC:=(2*π*(a*(1-a)))⁻¹*fQ (-(c₀^2/(2*m_end^2)))
 let O:eC->eC->(Fin m->eC)->(Fin m->eC)->eC:=fun v o n e =>
  ∏ i:Fin m,e4 (r2 (n i+ae a (W i)*v) (e i+ae a (W i)*o)/η)
 let p₁:eC:=(√(2*π*(a*(1-a))))⁻¹ * fQ (-(c₀^2/(4*m_end^2)));have R:p₁^2=p_lb:=by
  dsimp only[p₁,p_lb]; rw[la,inv_pow,hH (by positivity),
   <-Real.exp_nat_mul]; congr 2; push_cast; ring
 have u8:fe (fun p:eC × eC=>eX (r2 p.1 p.2/η) * ∫ n,(∫ e,O p.1 p.2 n e∂w)∂w):=by
  have h6:fe (fun q:((eC × eC) × (Fin m->eC)) × (Fin m->eC) =>
   O q.1.1.1 q.1.1.2 q.1.2 q.2) :=
   iE _ fun i _ =>
    fL.measurable.comp (Continuous.measurable (by
     have h1:fk fun q:((eC × eC) × (Fin m->eC)) × (Fin m->eC) =>
      q.1.2 i+ae a (W i)*q.1.1.1 :=
      ((jY i).comp (iW.comp ig)).add (fN.mul (ig.comp (ig.comp ig)))
     have h2:fk fun q:((eC × eC) × (Fin m->eC)) × (Fin m->eC) =>
      q.2 i+ae a (W i)*q.1.1.2 :=
      ((jY i).comp iW).add (fN.mul (iW.comp (ig.comp ig)))
     exact (k0.comp ((h1.pow 2).add (h2.pow 2))).div_const η))
  exact (U.measurable.comp ((k0.comp ((ig.pow 2).add (iW.pow 2))).div_const η).measurable).mul
   (StronglyMeasurable.integral_prod_right'
    (StronglyMeasurable.integral_prod_right' h6.stronglyMeasurable)).measurable
 have h:=d7 (g:=fun x y=>eX (r2 x y/η) * ∫ n,(∫ e,O x y n e∂w)∂w) hv (a:=η*q₀) (b:=η*(q₀+r₀))
  (c₀:=(1/2)*m₀) (p₁:=p₁) (B:=max C₁ 0)
  (by nlinarith[E,Z]) (by positivity) (by positivity) (gB _ _) u8
  (fun x y=>gk (av _) (iq fun _=>iq fun _ =>
    g7 fun _ _=>f1 _))
  (fun x y=>(f9 (av _) ((gH (eM fun _=>iq fun _ =>
    g7 fun _ _=>f1 _) (f7 1)
    (eM fun _=>(gH (eM fun _ =>
     g7 fun _ _=>f1 _) (f7 1)
     (eM fun _=>ii (fun _ _=>f1 _) fun _ _=>gi _)).trans (by rw[kp,i2,my]))).trans
    (by rw[kp,i2,my]))).trans
    ((jX _).trans ((h0 _).trans (gv _ _))))
  (fun x hx y hy=>by
   have u7:x/η∈Icc q₀ (q₀+r₀) :=
    ⟨(le_div_iff₀ E).mpr (by linarith[hx.1]),(div_le_iff₀ E).mpr (by linarith[hx.2])⟩
   have u6:y/η∈Icc q₀ (q₀+r₀) :=
    ⟨(le_div_iff₀ E).mpr (by linarith[hy.1]),(div_le_iff₀ E).mpr (by linarith[hy.2])⟩
   have u9:=N (x/η,y/η) u7 u6;have h7:r2 x y/η=√((x/η)^2+(y/η)^2):=by
    dsimp only[r2]; rw[nd,nd,<-add_div,lz (by positivity), jP E.le]
   rw[h7,iy (1/2) m₀];exact g8 u9 (J x y) (by norm_num) (av _))
  (fun x hx=>by
   simp only[i6,X,jr,p₁];rw[nO];refine f2 (kc (neg_le_neg ?_)) (by positivity)
   have u4:0<=x:=gO (gk E.le K) hx.1;have u3:x<=c₀/√2 := hx.2.trans ((f2 u5 E.le).trans
     ((f4 Q (by positivity)).trans_eq (by ring)))
   have u2:x^2<=c₀^2/2 := (pow_le_pow_left₀ u4 u3 2).trans_eq (by rw[nd,hH ks])
   calc x^2/(2*(a*(1-a)))<=(c₀^2/2)/(2*m_end^2) :=
         div_le_div₀ (by positivity) u2 (by positivity) (by nlinarith[Y])
     _ = c₀^2/(4*m_end^2):=by ring)
 rwa[R,show η*(q₀+r₀)-η*q₀=η*r₀ by ring] at h
private lemma dD {N k m : ℕ} {a η C₁ : eC} {pt : ℕ -> eC} {eJ : Fin m ≃ ↥((e8 N).erase k)}
 (_hk : k < N) (ha : a ∈ eF) (X : a = pt k) (_hη : 0 < η)
 (J : ∀ j < N, pt j ∈ eF)
 (o : ∀ {i j : ℕ}, pt i = pt j -> i = j)
 (p : fk (eX))
 (Z : ∀ x, |eX x| ≤ C₁) :
 let n:Fin m->eC:=fun i=>pt (eJ i).1
 let γ:fI eC:=fy (a*(1-a)).toNNReal;let νp:fI (Fin m->eC):=ad.map (fun e i=>ac ab a e (n i))
 ∫ e:af × af, eX (√((ab e.1 a)^2+(ab e.2 a)^2)/η) * ∏ b∈((e8 N).image pt).erase a, e4
    (√((ab e.1 b)^2+(ab e.2 b)^2)/η)
  ∂(ad.prod ad) =
  ∫ E,(∫ w,eX (√(E^2+w^2)/η) * (∫ O,(∫ K,(∏ i:Fin m,e4 (√((O i+ae a (n i)*E)^2 +
     (K i+ae a (n i)*w)^2)/η)) ∂νp) ∂νp) ∂γ) ∂γ:=by
 intro n γ νp;have R:∀i,n i∈eE:=fun i =>
  fY (J _ (eV (iY (eJ i).2)))
 have u0:fe (fun e i=>ac ab a e (n i)) := gT fun i =>
   (ag (n i)).sub (fM.mul (ag a))
 have:fF νp:=gx u0.aemeasurable;have W:=ct ak ha R;let r2:eC->eC->eC:=fun x y=>√(x^2+y^2)
 let Q:eC->eC->(Fin m->eC)->(Fin m->eC)->eC:=fun E w O K =>
  ∏ i:Fin m,e4 (r2 (O i+ae a (n i)*E) (K i+ae a (n i)*w)/η)
 let Φ:(eC × (Fin m->eC)) × (eC × (Fin m->eC))->eC:=fun q =>
  eX (r2 q.1.1 q.2.1/η)*Q q.1.1 q.2.1 q.1.2 q.2.2
 have h7:fe Φ := (p.measurable.comp ((k0.comp (((ig.comp ig).pow 2).add
    ((ig.comp iW).pow 2))).div_const η).measurable).mul
   (iE _ fun i _ =>
    fL.measurable.comp (Continuous.measurable (by
     have h1:fk fun q:(eC × (Fin m->eC)) × (eC × (Fin m->eC)) =>
      q.1.2 i+ae a (n i)*q.1.1 :=
      ((jY i).comp (iW.comp ig)).add (fN.mul (ig.comp ig))
     have h2:fk fun q:(eC × (Fin m->eC)) × (eC × (Fin m->eC)) =>
      q.2.2 i+ae a (n i)*q.2.1 :=
      ((jY i).comp (iW.comp iW)).add (fN.mul (ig.comp iW))
     exact (k0.comp ((h1.pow 2).add (h2.pow 2))).div_const η)))
 let T:af->eC × (Fin m->eC) := fun e=>(ab e a,fun i=>ac ab a e (n i))
 have U:fe T:=(ag a).prodMk u0
 have Y:(ad.prod ad).map (Prod.map T T)=(γ.prod νp).prod (γ.prod νp):=by
  rw[<-Measure.map_prod_map _ _ U U,W]
 have h8:∫ e:af × af, eX (r2 (ab e.1 a) (ab e.2 a)/η) * ∏ b∈((e8 N).image pt).erase a,
   e4 (r2 (ab e.1 b) (ab e.2 b)/η)
  ∂(ad.prod ad) =
  ∫ e,Φ (Prod.map T T e)∂(ad.prod ad):=by
  refine gb (eM fun e => ?_)
  dsimp only[Φ,Prod.map,T,Q]; congr 1
  have u2:((e8 N).image pt).erase a=((e8 N).erase k).image pt:=by
   rw[X]; exact ((Finset.image_erase fun ⦃_ _⦄ h=>o h) (e8 N) k).symm
  rw[u2,Finset.prod_image fun i _ j _ h=>o h,<-Finset.prod_attach]
  refine (Equiv.prod_comp eJ fun x=>e4 (r2 (ab e.1 (pt x.1)) (ab e.2 (pt x.1))/η)).symm.trans
   (oq rfl fun i _ => ?_)
  have u1:∀u:af, ac ab a u (n i)+ae a (n i)*ab u a = ab u (n i):=fun u=>by unfold ac; ring
  simp only[n,u1]
 rw[h8,<-gz (U.prodMap U).aemeasurable h7.aestronglyMeasurable,Y]
 exact ed γ νp (g:=fun u v=>eX (r2 u v/η)) (s:=Q) (C:=C₁)
  (p.measurable.comp (Continuous.measurable ((k0.comp ((ig.pow 2).add (iW.pow 2))).div_const η)))
  (fun _ _=>Z _)
  (iE _ fun i _ =>
   fL.measurable.comp (Continuous.measurable (by
    have h1:fk fun q:(eC × (Fin m->eC)) × (eC × (Fin m->eC)) =>
     q.1.2 i+ae a (n i)*q.1.1 :=
     ((jY i).comp (iW.comp ig)).add (fN.mul (ig.comp ig))
    have h2:fk fun q:(eC × (Fin m->eC)) × (eC × (Fin m->eC)) =>
     q.2.2 i+ae a (n i)*q.2.1 :=
     ((jY i).comp (iW.comp iW)).add (fN.mul (ig.comp iW))
    exact (k0.comp ((h1.pow 2).add (h2.pow 2))).div_const η)))
  (fun _ _ _ _=>g7 fun _ _=>f1 _)
  (fun _ _ _ _=>ii (fun _ _=>f1 _) fun _ _=>gi _)
private lemma d8 : ∃m₀ b r₀:eC,0<m₀/\0<=b/\0<r₀/\b+r₀<=1/√2 /\
  ∀p:eC × eC,p.1∈Icc b (b+r₀)->p.2∈Icc b (b+r₀) -> m₀<=eX (√(p.1^2+p.2^2)):=by
 obtain⟨u₀,e,o⟩:=exists_deriv_eq_slope e4 jW fL.continuousOn
  (fun x _=>((gl (n:=2)).differentiable (by norm_num) x).differentiableWithinAt)
 have w:0<eX u₀:=by
  unfold eX;rw[o,e4,Real.smoothTransition.one,Real.smoothTransition.zero];norm_num
 let m₀:eC:=eX u₀/2;have v:0<m₀:=i0 w;let b:eC:=u₀/√2
 have X:√(b^2+b^2)=u₀:=by dsimp only[b]; rw[nd,hH ks,add_halves,jP e.1.le]
 have T:fk fun p:eC × eC =>
  eX (√(p.1^2+p.2^2)) :=
  ((gl (n:=2)).continuous_deriv (by norm_num)).comp ((ig.pow 2).add (iW.pow 2)).sqrt
 obtain⟨r₁,q,R⟩:=m0 (T.continuousAt (x:=(b,b))) m₀ v;let r₀:eC:=min (r₁/2) ((1-u₀)/4)
 have E:0<r₀:=lu (i0 q) (by linarith[e.2]);have Q:b+r₀<=1/√2:=by
  have N:r₀<=(1-u₀)/4:=ia _ _;have W:√2<=2:=by rw[<-jP ks]; exact ir (by norm_num)
  have O:r₀<=(1-u₀)/(2*√2):=N.trans (kT (by linarith[e.2]) (by positivity) (by linarith))
  dsimp only[b]
  calc u₀/√2+r₀
    _ <= u₀/√2+(1-u₀)/(2*√2):=ns O _
    _ = (u₀+(1-u₀)/2)/√2:=by rw[add_div,div_div,iy (2:eC) (√2)]
    _<=1/√2:=kL (by linarith[e.2]) (eP _)
 refine⟨m₀,b,r₀,v,(lv e.1 (eS two_pos)).le,E,Q,fun p K J => ?_⟩
 have Y:dist p (b,b)<r₁:=by
  rw[nE,gJ,gJ];have h1:r₀<r₁:=(iP _ _).trans_lt (j1 q)
  exact max_lt (eT ⟨by linarith[K.1],by linarith[K.2]⟩)
   (eT ⟨by linarith[J.1],by linarith[J.2]⟩)
 have U:=R Y; simp only[gJ,X] at U;dsimp only[m₀] at U ⊢; linarith[(mG U).1]
private lemma dl (b : eC) (q : 0 < b) : ∃N:ℕ,2<=N/\b<√((N:eC)/log ((N:eC)+2)):=by
 obtain⟨N,p⟩:=kl (max 4 ((4*b^2+2)^2));have E:(4:eC)<N:=gI (gv _ _) p
 have n:(4*b^2+2)^2<(N:eC):=gI (gB _ _) p;have e:0<log ((N:eC)+2):=Real.log_pos (by linarith)
 have o:log ((N:eC)+2)<=2*√((N:eC)+2):=by
  linarith[mY (eS (by linarith:(0:eC)<N+2)),
   Real.log_sqrt (by linarith:(0:eC)<=N+2)]
 have v:4*b^2+2<√N:=Real.lt_sqrt_of_sq_lt n;have w:√((N:eC)+2)<=2*√N:=by
  rw[<-jP (by positivity:(0:eC)<=2*√N)];exact ir (by rw[la,hH (by linarith)]; linarith)
 refine⟨N,by exact_mod_cast (by linarith:(2:eC)<=N),Real.lt_sqrt_of_sq_lt ?_⟩
 rw[lt_div_iff₀ e];have:b^2*log ((N:eC)+2)<=b^2*(4*√N) := f2 (by linarith) (iQ _)
 nlinarith[kN (by linarith:(0:eC)<=N),
  eS (by linarith:(0:eC)<N)]
private lemma bp {μ : fI gf} (v3 : IsBesselBridgeLaw 2 μ) {h : eC -> eC} (hh : gs h)
 (w1 : ¬ EqOn h 0 (eE)) (M : eC) :
 (∃Fpos:gf->eC,iK Fpos/\(∀z,0<=Fpos z/\Fpos z<=1) /\ M < ik μ h Fpos) /\
 (∃Fneg:gf->eC,iK Fneg/\(∀z,0<=Fneg z/\Fneg z<=1) /\ ik μ h Fneg < -M):=by
 obtain⟨p2,_,Y,_⟩:=bZ v3;have:fF μ:=p2;refine cS Y hh w1 ?_ M
 intro h' hh' ⟨c,d,δ₀,hc,hcd,hd,hδ₀,hpos⟩ K;let o:=ba 2;let B:=aS 2;let R:cd 2->eC->eC:=radialPath B
 have hB:=aK 2;have:fF o:=hB.1;have p8:∀e,ff (R e) (eE):=fun e =>
  (continuousOn_finsetSum _ fun r _=>((hB.2.1 r e).1).pow 2).sqrt
 have p5:fe (fun e=>fW (R e)) := ah p8 fun t ht =>
   (hJ _ fun r _=>(hB.2.2.1 r t ht).pow_const 2).sqrt
 have Z:μ=o.map (fun e=>fW (R e)) := (besselBridgeLaw_exists_unique 2).1.choose_spec.2 μ v3 |>.trans
   ((besselBridgeLaw_exists_unique 2).1.choose_spec.2 _ ⟨cd 2,inferInstance,o,B,hB,rfl⟩).symm
 obtain⟨_,v9,Y,v8⟩:=bZ v3;have v2:∫ e,‖fW (R e)‖∂o<=1:=by
  have:fF μ:=(bZ v3).1;have h1:∫ z:gf,‖z‖ ∂μ<=1 := (bw Y v9 fun _=>gG _).trans
    (by rw[v8]; exact kk (by norm_num))
  rwa[Z,gz (f:=fun z:gf=>‖z‖) p5.aemeasurable jF.aestronglyMeasurable] at h1
 let h7:fk (eX) := (gl (n:=2)).continuous_deriv (by norm_num);obtain⟨x2,q1,u8⟩:=ax
 obtain⟨h8,v4,X,p4,u2,p1,q8,u6⟩:=d8;let m_end:eC:=min c (1-d);have Q:0<m_end:=lu hc (eN hd)
 let c₀:eC:=√(m_end*(d-c))/8;have u7:0<c₀:=lv (eS (g5 Q (eN hcd))) (by norm_num)
 let c_site:eC:=π⁻¹*fQ (-(c₀^2/(2*m_end^2)))*h8*X^2
 have p7:0<c_site:=by dsimp only[c_site]; positivity
 let D_max:eC:=‖fW (e0 h')‖;let E:eC:=(max (K+D_max+2) 1)/(δ₀*c_site*c₀)
 obtain⟨N,w7,w6⟩:=dl E (by dsimp only[E]; positivity)
 have hN:1<=N/\E<√((N:eC)/log ((N:eC)+2)) := ⟨by omega,w6⟩
 have h6:(0:eC)<N:=by exact_mod_cast (show 0<N by omega)
 let L_N:eC:=log ((N:eC)+2);have p6:0<L_N:=Real.log_pos (by linarith);let η:eC:=c₀/√((N:eC)*L_N)
 have h0:0<η:=lv u7 (eS (g5 h6 p6));have v1:η<=c₀:=div_le_self u7.le (nR<|by
  have h2:(1/2:eC)<=L_N := (by linarith[mu (two_pos:(0:eC)<2)] :
        (1/2:eC)<=log 2).trans (nI two_pos (by linarith))
  have x1:(2:eC)<=N:=by exact_mod_cast w7
  nlinarith)
 let pt:ℕ->eC:=fun k=>c+((k:eC)+1/2)/(N:eC)*(d-c)
 have T:fV pt:=fun j k he=>by
  have h1:=mul_right_cancel₀ (mM hcd.ne') (add_left_cancel he)
  have h2:(j:eC)+1/2=(k:eC)+1/2:=(div_left_inj' h6.ne').mp h1
  exact_mod_cast (by linarith:(j:eC)=(k:eC))
 let S:Finset eC:=(e8 N).image pt;obtain⟨O,q,_,_,_,_⟩ :=
  di (N:=N) (δ:=0) hc hcd hd hN.1 (by positivity) (by positivity)
 have p0:∀k<N,c_site*η<=η⁻¹*∫ e, eX (R e (pt k)/η) * ∏ b∈S.erase (pt k),e4 (R e b/η)∂o:=fun k hk=>by
  set a:=pt k;have ha:=q k hk; have v5:=O k hk;have hv:0<a*(1-a):=g5 ha.1 (eN ha.2)
  have v7:m_end^2<=a*(1-a):=by
   have h1:m_end<=a:=(iP _ _).trans v5.1;have h2:m_end<=1-a:=(ia _ _).trans (by linarith[v5.2])
   nlinarith[Q]
  have v6:a*(1-a)<=1/4:=by
   have:1/4-a*(1-a)=(a-1/2)^2:=by ring
   linarith[iQ (a-1/2)]
  let J:=(e8 N).erase k;let m:=J.card;let eJ:Fin m ≃ ↥J:=(Fintype.equivFinOfCardEq (oD J)).symm
  let tj:Fin m->eC:=fun i=>pt (eJ i).1
  let γ:fI eC:=fy (a*(1-a)).toNNReal;let νp:fI (Fin m->eC) := ad.map (fun e i=>ac ab a e (tj i))
  have q9:fe (fun e i=>ac ab a e (tj i)) := gT fun i =>
    (ag (tj i)).sub (fM.mul (ag a))
  have:fF νp:=gx q9.aemeasurable;let r2:eC->eC->eC:=fun x y=>√(x^2+y^2)
  let u9:eC->eC->(Fin m->eC)->(Fin m->eC)->eC:=fun w v W U =>
   ∏ i:Fin m,e4 (r2 (W i+ae a (tj i)*w) (U i+ae a (tj i)*v)/η)
  have u0:∀w v:eC,(1/2:eC) <= ∫ W,(∫ U,u9 w v W U ∂νp) ∂νp :=
   et hcd Q rfl rfl h6 p6 rfl h0 rfl hk ha pt (fun _=>rfl) T rfl O q eJ
  have u1:∫ e,eX (R e a/η) * ∏ b∈S.erase a,e4 (R e b/η)∂o = ∫ w,(∫ v,eX (r2 w v/η) *
    (∫ W,(∫ U,u9 w v W U ∂νp) ∂νp) ∂γ) ∂γ:=by
   let e2:cd 2 ≃ᵐ af × af := MeasurableEquiv.piFinTwo (fun _:Fin 2=>af)
   have x4:o.map e2=ad.prod ad := (measurePreserving_piFinTwo (fun _:Fin 2=>ad)).map_eq
   have w5:∀(e:cd 2) (t:eC), R e t=√((ab (e2 e).1 t)^2+(ab (e2 e).2 t)^2):=fun e t=>by
    simp only[R,radialPath,B,aS,oF,e2, MeasurableEquiv.piFinTwo_apply,Fin.isValue]
   simp_rw[w5];have w3:=(measurePreserving_piFinTwo (fun _:Fin 2=>ad)).integral_comp
    e2.measurableEmbedding (fun p:af × af =>
     eX (√((ab p.1 a)^2+(ab p.2 a)^2)/η) *
     ∏ b∈S.erase a,e4 (√((ab p.1 b)^2+(ab p.2 b)^2)/η))
   exact w3.trans (dD (a:=a) (pt:=pt) (eJ:=eJ) hk ha rfl h0 q (fun h=>T h) h7 u8)
  rw[u1];have x0:(a*(1-a)).toNNReal≠0:=(js hv).ne'
  have q6:(((a*(1-a)).toNNReal:ℝ≥0):eC)=a*(1-a):=g9 _ hv.le;let Ib:Set eC:=Icc (η*v4) (η*(v4+X))
  let p_lb:eC:=(2*π*(a*(1-a)))⁻¹*fQ (-(c₀^2/(2*m_end^2)))
  have p3:p_lb >= 2*π⁻¹*fQ (-(c₀^2/(2*m_end^2))):=by
   dsimp only[p_lb];refine f4 ?_ (i4 _).le
   have:2*π*(a*(1-a))<=π/2:=(f2 v6 jc.le).trans_eq (by ring)
   calc 2*π⁻¹=(π/2)⁻¹:=by field_simp[io.ne']
     _<=(2*π*(a*(1-a)))⁻¹:=inv_anti₀ (g5 jc hv) this
  have u3:(1/2)*h8*p_lb*(η*X)^2 <= ∫ w,(∫ v,eX (r2 w v/η) * (∫ W,(∫ U,u9 w v W U ∂νp) ∂νp) ∂γ) ∂γ :=
   d1 hv v7 Q h0 v1 p1 p4 u2 q8 h7 u8 u6 u0
  calc c_site*η=η⁻¹*((1/2)*h8 *
        (2*π⁻¹*fQ (-(c₀^2/(2*m_end^2))))*(η*X)^2):=by
        dsimp only[c_site]; field_simp[h0.ne']
    _<=η⁻¹*((1/2)*h8*p_lb*(η*X)^2) :=
       f2 (f4
        (f2 p3 (by positivity)) (iQ _)) (eR h0.le)
    _<=_:=f2 u3 (eR h0.le)
 have u4:=b0 (S:=S) p8 p5 Z Y hh' (fun a w4=>by obtain⟨k,hk,rfl⟩:=kv w4;exact q k (eV hk)) h0
 have u5:K<(∑ a∈S,η⁻¹*h' a*∫ e,eX (R e a/η) * ∏ b∈S.erase a,e4 (R e b/η)∂o) +
  ∫ e,(∏ a∈S,e4 (R e a/η)) * eY (fW (e0 h')) (fW (R e))∂o:=by
  have h1:(N:eC)*(δ₀*c_site*η)<=∑ a∈S,η⁻¹*h' a * ∫ e,eX (R e a/η) * ∏ b∈S.erase a,e4 (R e b/η)∂o:=by
   rw[nt fun j _ k _ he=>T he]
   calc (N:eC)*(δ₀*c_site*η)
     _ = ∑ _ ∈ e8 N,δ₀*(c_site*η):=by simp[mul_assoc]
     _<=∑ k∈e8 N,h' (pt k)*(η⁻¹*∫ e,
        eX (R e (pt k)/η) *
         ∏ b∈S.erase (pt k),e4 (R e b/η)∂o) :=
        gR fun k hk=>g8 (hpos _ (O k (eV hk)))
         (p0 k (eV hk)) (by positivity)
         (hδ₀.le.trans (hpos _ (O k (eV hk))))
     _ = _:=ga rfl fun k _=>by ring
  have h2:(N:eC)*(δ₀*c_site*η) = δ₀*c_site*c₀*√((N:eC)/L_N):=by
   dsimp only[η];rw[i3 h6.le,lz h6.le];field_simp[(eS h6).ne',(eS p6).ne'];rw[hH h6.le]
  have h3:K+D_max+2<δ₀*c_site*c₀*√((N:eC)/L_N):=by
   have:=nz hN.2 (show 0<δ₀*c_site*c₀ by positivity);have ht:δ₀*c_site*c₀*E=max (K+D_max+2) 1 :=
    mul_div_cancel₀ _ (by positivity)
   linarith[gv (K+D_max+2) 1]
  have h4:|∫ e,(∏ a∈S,e4 (R e a/η)) * eY (fW (e0 h')) (fW (R e))∂o|<=D_max:=by
   have w0:fb (fun e=>D_max*‖fW (R e)‖) o := ((hD jF.aestronglyMeasurable p5.aemeasurable).mp
     (Z ▸ Y)).const_mul D_max
   refine (gQ).trans ((gH (eM fun _=>go _) w0 (eM fun e => ?_)).trans
    (by rw[gh]; exact f9 (gG _) v2))
   dsimp only;rw[gK,f6 (g7 fun _ _=>f1 _)];exact (gu (go _) (ii (fun _ _=>f1 _)
     fun _ _=>gi _)).trans (iD _ _)
  linarith[(kR h4).1]
 obtain⟨δ,q7,_⟩:=((u4.eventually (nh u5)).and i5).exists;exact⟨gD S η δ,aF S η δ, aY S η δ,q7⟩

/-- Critical Planar Dimension `d = 2` Non-Existence of Signed and BV Vector Measure
Representations (Theorem 6): for any `2`-dimensional Bessel bridge law `μ^{(2)}` on `L^2(0, 1)`,
every nonzero `h ∈ D_0^2[0, 1]` yields a boundary functional unbounded both above and below on
`[0, 1]`-valued `F ∈ FC_b^∞(L^2(0, 1))`, so `HasSignedMeasureRep μ^{(2)} h ↔ EqOn h 0 [0, 1]` and
`¬ HasBVVectorMeasureRep μ^{(2)}`. -/
theorem besselBridge_dim2_no_vectorMeasure {μ : Measure L2Unit} (hμ : IsBesselBridgeLaw 2 μ) :
    (∀ h : ℝ → ℝ, IsDirichletDomainC2 h → ¬ EqOn h 0 (Icc 0 1) → ∀ M : ℝ,
      (∃ Fp : L2Unit → ℝ, IsCylinderFCbSmooth Fp ∧ (∀ z, 0 ≤ Fp z ∧ Fp z ≤ 1) ∧
        M < ibpfBoundary μ h Fp) ∧
      (∃ Fn : L2Unit → ℝ, IsCylinderFCbSmooth Fn ∧ (∀ z, 0 ≤ Fn z ∧ Fn z ≤ 1) ∧
        ibpfBoundary μ h Fn < -M)) ∧
    (∀ h : ℝ → ℝ, IsDirichletDomainC2 h → (HasSignedMeasureRep μ h ↔ EqOn h 0 (Icc 0 1))) ∧
    ¬ HasBVVectorMeasureRep μ := by
 refine⟨fun _ hh b M=>bp hμ hh b M, fun h hh=>⟨fun⟨νp,νn,hfp,hfn,hrep⟩ => ?_,fun v => ?_⟩,
  fun⟨H,m1,m2,m3,j,V,_,_,hsub,hfin,hrep⟩ => ?_⟩
 · by_contra b
   have:=hfp; have:=hfn;let M:eC:=νp.real univ+νn.real univ+1;obtain⟨⟨F,n,e,p⟩,_⟩:=bp hμ hh b M
   have R:=ao (zZ n);have o:∀(E:fI gf),[IsFiniteMeasure E]->|∫ z,F z∂E|<=E.real univ :=
    fun E _=>(gQ).trans ((gH (eM fun _=>go _) (f7 1) (eM fun z =>
      by dsimp only; rw[f6 (e z).1]; exact (e z).2)).trans
     (by simp))
   rw[ik,hrep F n] at p;linarith[(jX _).trans (abs_sub (∫ z,F z ∂νp) (∫ z,F z ∂νn)),o νp,o νn]
 · refine⟨0,0,inferInstance,inferInstance,fun F _ => ?_⟩
   have N:fW h=0 := (aC fun x q=>v (fY q)).trans bj;have Q:EqOn (deriv h) 0 (eF):=fun x q =>
    ((kH x (0:eC)).congr_of_eventuallyEq
     (Filter.eventuallyEq_of_mem (Ioo_mem_nhds q.1 q.2) fun y T =>
      v (fY T))).deriv
   have O:EqOn (iteratedDeriv 2 h) 0 (eF):=fun x q=>by
    rw[l2,jb];exact ((kH x (0:eC)).congr_of_eventuallyEq
     (Filter.eventuallyEq_of_mem (Ioo_mem_nhds q.1 q.2) Q)).deriv
   have w:fW (iteratedDeriv 2 h)=0 := (aC O).trans bj;simp[ibpfBoundary,N,w]
 · let _:=m1; let _:=m2; let _:=m3; have:=hfin;obtain⟨h,hh,K,_,b⟩:=bH;obtain⟨u,hu⟩:=hsub h hh
   let M:eC:=V.variation.real univ*‖u‖+1;obtain⟨⟨F,n,e,p⟩,_⟩:=bp hμ K b M
   rw[ik,hrep h u hh hu F (zZ n)] at p;have J:‖∫ᵛ z,F z ∂•V‖<=V.variation.real univ:=by
    have v:=V.norm_integral_le_of_norm_le_const (B:=lM eC eC)
     (C:=1) (f:=F) (eM fun z=>by rw[fZ,f6 (e z).1]; exact (e z).2)
    have h1:‖(lM eC eC : eC →L[ℝ] fS H →L[ℝ] fS H)‖<=1 := lV;exact v.trans (by
     rw[iH];exact (f4 h1 gV).trans_eq (iH _))
   have o:|(∫ᵛ z,F z ∂•V) u|<=V.variation.real univ*‖u‖:=by
    have v:=(∫ᵛ z,F z ∂•V).le_opNorm u;rw[fZ] at v;exact v.trans (f4 J (gG u))
   linarith[jX ((∫ᵛ z,F z ∂•V) u)]
private lemma cK : Tendsto (fun n:ℕ=>(1:eC)/((n:eC)+2)) fi (eO) :=
 tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
  (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=eC)).comp
   (tendsto_add_atTop_nat 1)).congr fun n=>by
    simp only[Function.comp_def,Nat.cast_add,ow,mT]; congr 1; ring)
  (eM fun n=>mem_Ioi.mpr (one_div_pos.mpr (by linarith[jl (α:=eC) n])))
private lemma bA {E : Type*} [TopologicalSpace E]
 [MeasurableSpace E] [BorelSpace E] {s : Set eC} {f : eC -> E}
 (hs : fd s) (hf : ff f s) {U : Set E} (e : fd U) :
 fd (s∩f ⁻¹' U):=by
 have b:s∩f ⁻¹' U=Subtype.val '' ((s.domRestrict f) ⁻¹' U):=by
  ext x; simp[Set.domRestrict_apply,and_comm]
 rw[b];exact MeasurableSet.subtype_image hs
  ((continuousOn_iff_continuous_domRestrict.mp hf).measurable e)
/-! ## Section 6: Grothaus-Renner Vector Measures,Full Support,and `ρ ∉ BV` (Remark 5.28) -/
private noncomputable def aw (a t : eC) : eC := (Ioo (0:eC) a).indicator (fun _=>(1:eC)) t-a
private lemma aL {a : eC} (E : a ∈ eE) : fj (aw a) /\ fW (aw a)∈H01Submodule /\
 ‖fW (aw a)‖=√(a*(1-a)) /\
 ∀g:jw,eY (fW (aw a)) g.1=evalH01 g a:=by
 have q:fj (aw a) := ((jj (1:eC)).indicator f5).sub (jj a)
 have b:∫ _ in Ioo (0:eC) a,(1:eC)∂e5=a:=by
  rw[mr,e5,unitMeasure,j3, kA f5, ji (show Ioo (0:eC) a⊆eF from fun x w =>
    ⟨w.1,gj w.2 E.2⟩),
   Real.volume_Ioo,jr,ix E.1]
 have o:fW (aw a)∈H01Submodule:=by
  change eY (fW fun _=>(1:eC)) (fW (aw a))=0;rw[aq (jj 1) q];simp_rw[iH,aw]
  rw[j0 ((f7 1).indicator f5) (f7 a), iG f5,b,kp,i2,my, ko]
 have J:‖fW (aw a)‖=√(a*(1-a)):=by
  rw[<-jP (gG _),aR q];congr 1;have v:(fun t=>(aw a t)^2)=fun t =>
   (1-2*a)*(Ioo (0:eC) a).indicator (fun _=>(1:eC)) t+a^2:=funext fun t=>by
   by_cases ht:t∈Ioo (0:eC) a
   · simp[aw,ht]; ring
   · simp[aw,ht]
  simp_rw[v];rw[i9 (((f7 1).indicator f5).const_mul _) (f7 _),gh,iG f5,b, kp,i2,my]; ring
 refine⟨q,o,J,fun g => ?_⟩
 have n:eY (fW fun _=>(1:eC)) g.1=0:=g.2
 rw[eY,lx,<-eY,cq g.1 q];rw[eY,lx,<-eY,cq g.1 (jj 1)] at n;simp_rw[jE] at n
 have p:fb (fun t=>(toLp g.1:eC->eC) t) e5 := (Lp.memLp (toLp g.1)).integrable kb
 have e:(fun t=>(toLp g.1:eC->eC) t*aw a t)=fun t =>
  (Ioo (0:eC) a).indicator (fun s=>(toLp g.1:eC->eC) s) t - a*(toLp g.1:eC->eC) t:=funext fun t=>by
  by_cases ht:t∈Ioo (0:eC) a
  · simp[aw,ht]; ring
  · simp[aw,ht]; ring
 simp_rw[e];rw[j0 (p.indicator f5) (p.const_mul a), iG f5,gh,n,jh,jr,evalH01]
private noncomputable def ek (a : eC) (b : a ∈ eE) : fS H01Dirichlet :=
 innerSL eC (⟨fW (aw a),(aL b).2.1⟩:jw)
private lemma bi {a : eC} (b : a ∈ eE) (g : jw) : ek a b g=evalH01 g a := (aL b).2.2.2 g
private lemma dG {a : eC} (b : a ∈ eE) : ‖ek a b‖=√(a*(1-a)) := (oc (𝕜:=eC) _).trans (aL b).2.2.1
private lemma bB (g : jw) : ff (evalH01 g) (eE):=by
 refine Metric.continuousOn_iff.mpr fun x n J b => ?_
 by_cases hg:‖g‖=0
 · refine⟨1,jW,fun y e _ => ?_⟩
   have O:|evalH01 g x|<=0:=by
    have:=(ek x n).le_opNorm g; simp only[bi,hg,jh] at this;simp only[fZ] at *
    linarith[b,go (evalH01 g x),go (evalH01 g y)]
   have K:|evalH01 g y|<=0:=by have:=(ek y e).le_opNorm g;simpa only[bi,hg,jh,fZ] using this
   rw[gJ,abs_nonpos_iff.mp O,abs_nonpos_iff.mp K,ko,l8]; exact b
 · have E:0<‖g‖:=lt_of_le_of_ne (gG g) (Ne.symm hg)
   refine⟨(J/(2*‖g‖))^2,by positivity,fun y e N => ?_⟩
   rw[gJ,<-(aL e).2.2.2 g,<-(aL n).2.2.2 g, <-m8];refine gI (iD _ _) (gI ?_ (j1 b))
   have T:‖fW (aw y)-fW (aw x)‖<=√|y-x|:=by
    rw[<-jP (gG _), <-aM (aL e).1 (aL n).1, aR (f:=fun t=>aw y t-aw x t) ((aL e).1.sub (aL n).1)]
    refine ir ?_
    have o:∀u v:eC,u∈eE->v∈eE->u<=v -> ∫ t,(aw v t-aw u t)^2∂e5<=v-u:=by
     intro u v hu Z Q;have W:∫ t,(aw v t-aw u t)^2∂e5 = (v-u)*(1-(v-u)):=by
      have Y:∀w∈eE,∫ _ in Ioo (0:eC) w,(1:eC)∂e5=w := fun w X=>by
        rw[mr,e5,unitMeasure,j3, kA f5, ji (show Ioo 0 w⊆eF from fun t ht =>
          ⟨ht.1,gj ht.2 X.2⟩),
         Real.volume_Ioo,jr,ix X.1]
      have U:(fun t=>(aw v t-aw u t)^2)=fun t =>
       (1-2*(v-u))*((Ioo (0:eC) v).indicator (fun _=>(1:eC)) t -
        (Ioo (0:eC) u).indicator (fun _=>(1:eC)) t)+(v-u)^2:=funext fun t=>by
       by_cases h1:t∈Ioo (0:eC) u
       · have h2:t∈Ioo (0:eC) v:=⟨h1.1,gj h1.2 Q⟩;simp[aw,h1,h2]; ring
       · by_cases h2:t∈Ioo (0:eC) v<;>simp[aw,h1,h2]<;>ring
      simp_rw[U];have p:fb ((Ioo (0:eC) v).indicator fun _=>(1:eC)) e5 := (f7 1).indicator f5
      have q:fb ((Ioo (0:eC) u).indicator fun _=>(1:eC)) e5 := (f7 1).indicator f5
      change ∫ t,((1-2*(v-u))*(((Ioo (0:eC) v).indicator (fun _=>(1:eC)) -
       (Ioo (0:eC) u).indicator (fun _=>(1:eC))) t)+(v-u)^2)∂e5 = _
      rw[i9 ((p.sub q).const_mul _) (f7 _),gh, show ∫ t,(((Ioo (0:eC) v).indicator (fun _=>(1:eC)) -
        (Ioo (0:eC) u).indicator (fun _=>(1:eC))) t)∂e5 =
        (∫ t,(Ioo (0:eC) v).indicator (fun _=>(1:eC)) t∂e5) -
        (∫ t,(Ioo (0:eC) u).indicator (fun _=>(1:eC)) t∂e5)
        from j0 p q,iG f5,
       iG f5,Y v Z,Y u hu,kp,i2,
       my]; ring
     rw[W]; nlinarith[iQ (v-u)]
    rcases ky x y with h | h
    · rw[f6 (iw h)]; exact o x y n e h
    · rw[kJ (m6 h), show (fun t=>(aw y t-aw x t)^2) =
        fun t=>(aw x t-aw y t)^2 from funext fun _=>by ring]
      simpa using o y x e n h
   have R:√|y-x|<=J/(2*‖g‖) := (Real.sqrt_le_sqrt (by simpa[Real.dist_eq] using N.le)).trans_eq
     (jP (by positivity))
   calc ‖fW (aw y)-fW (aw x)‖*‖g‖
     _ <= (J/(2*‖g‖))*‖g‖:=f4 (T.trans R) E.le
     _ = J/2:=by field_simp[E.ne']
private noncomputable def bf {h : eC -> eC} (hh : gs h) : H01Dirichlet := ⟨fW (deriv h),by
  have b:fk (deriv h):=hh.1.continuous_deriv (by norm_num)
  change eY (fW fun _=>(1:eC)) (fW (deriv h))=0;rw[aq (jj 1) (aa b.continuousOn)];simp_rw[iH]
  rw[e5,unitMeasure,<-gZ,<-gr zero_le_one, gS
    (fun t _=>(hh.1.differentiable (by norm_num) t).hasDerivAt)
    (b.intervalIntegrable 0 1),hh.2.1,hh.2.2,ko]⟩
private lemma bO {h : eC -> eC} (hh : gs h) {x : eC} (o : x ∈ eE) : evalH01 (bf hh) x=h x:=by
 have e:fk (deriv h):=hh.1.continuous_deriv (by norm_num);have n:=aa e.continuousOn
 unfold evalH01 bf;have b:∫ t in Ioo (0:eC) x,(toLp (fW (deriv h)):eC->eC) t∂e5 =
  ∫ t in Ioo (0:eC) x,deriv h t∂e5 :=
  setIntegral_congr_ae f5 ((bF n).mono fun t ht _=>ht)
 rw[b,e5,unitMeasure,jx f5, ji (show Ioo (0:eC) x⊆eF from fun t ht =>
   ⟨ht.1,gj ht.2 o.2⟩),
  <-gZ,<-gr o.1,
  gS (fun t _=>(hh.1.differentiable (by norm_num) t).hasDerivAt)
   (e.intervalIntegrable 0 x),hh.2.1,jr]
private noncomputable def c4 : jw →L[ℝ] L2Unit := LinearMap.mkContinuous
  { toFun:=fun g=>fW (evalH01 g)
    map_add':=fun e b=>by
     have o:EqOn (evalH01 (e+b)) (fun x=>evalH01 e x+evalH01 b x) (eF) := fun x n=>by
       have h:=fY n;rw[<-bi h,map_add,bi h,bi h]
     exact (aC o).trans (bv (aa (bB e)) (aa (bB b)))
    map_smul':=fun c g=>by
     have o:EqOn (evalH01 (c•g)) (fun x=>c*evalH01 g x) (eF):=fun x n=>by
      have h:=fY n;rw[<-bi h,nf,bi h,gC]
     exact (aC o).trans (ay c (aa (bB g))) }
  1
  fun g=>by
   refine (aA (aa (bB g)) (gG g) fun x n => ?_).trans_eq (iH _).symm
   have h:=fY n;rw[<-bi h];refine ((ek x h).le_opNorm g).trans ?_
   rw[dG h];exact gu (gG g) (kk (by nlinarith[n.1,n.2]))
private lemma dS : fV c4/\DenseRange c4 /\ (∀(h:eC->eC) (hh:gs h),c4 (bf hh)=fW h) /\
 Dense {u:jw | ∃(h:eC->eC) (hh:gs h),u=bf hh}:=by
 have J:∀(h:eC->eC) (hh:gs h),c4 (bf hh)=fW h := fun h hh=>aC fun x N=>bO hh (fY N)
 refine⟨fun h6 Z he => ?_,Metric.denseRange_iff.mpr fun z ε Q => ?_,J,
  Metric.dense_iff.mpr fun g ε Q => ?_⟩
 · suffices h0:∀g:jw,c4 g=0->g=0 by
    exact sub_eq_zero.mp (h0 (h6-Z) (by rw[map_sub,he,ko]))
   intro g hg;have u0:∀x∈eE,evalH01 g x=0 := cO (bB g) gd (by simp[evalH01]) (by
         have h1:eY (fW fun _=>(1:eC)) g.1=0:=g.2;rw[eY,lx,<-eY,cq g.1 (jj 1)] at h1
         simp only[evalH01,unitMeasure,jx f5, inter_self]; simpa using h1)
     (hg.trans bj.symm)
   apply Subtype.ext
   have T:∀ φ:eC->eC,kM φ->eY (fW φ) g.1=0:=by
    intro φ w;have R:∀a b:eC,a∈eE->b∈eE->a<=b ->
     eY (fW ((Ico a b).indicator fun _=>(1:eC))) g.1=0:=by
     intro a b ha hb v3;have v7:=(Lp.memLp (toLp g.1)).integrable kb
     have u7:(Ioo (0:eC) b).indicator (fun _=>(1:eC)) -
      (Ioo (0:eC) a).indicator (fun _=>(1:eC)) =ᵐ[e5]
      (Ico a b).indicator (fun _=>(1:eC)):=by
      have u8:∀ᵐ x∂e5,x≠a:=by
       rw[ae_iff]; simp only[Classical.not_not,Set.ofPred_eq_eq_singleton];exact mo
        ((lL _ _).trans_eq Real.volume_singleton)
      filter_upwards[gq f5,u8] with x N hxa
      by_cases h1:x<a
      · have:x<b:=gj h1 v3;simp[N.1,h1,this,not_le.mpr h1]
      · have v2:a<x:=lt_of_le_of_ne (kD h1) (Ne.symm hxa);by_cases h2:x<b<;>simp[N.1,h1,h2,v2.le]
     have O:fW ((Ico a b).indicator fun _=>(1:eC)) = fW (aw b)-fW (aw a) +
       (b-a)•fW (fun _=>(1:eC)):=by
      rw[<-aM (aL hb).1 (aL ha).1, <-ay (b-a) (jj (1:eC)), <-bv (f:=fun t=>aw b t-aw a t)
        (g:=fun t=>(b-a)*(1:eC))
        ((aL hb).1.sub (aL ha).1)
        ((jj (1:eC)).const_mul _)]
      rw[az ((jj 1).indicator iS), az (f:=fun t=>(aw b t-aw a t)+(b-a)*1)
        (((aL hb).1.sub (aL ha).1).add ((jj (1:eC)).const_mul _))]
      exact kF ofLp (MemLp.toLp_congr _ _ (u7.symm.mono fun x N=>by
       dsimp only[aw,Pi.sub_apply] at N ⊢; linarith))
     rw[O,eY,inner_add_left,m8,k4,<-eY,(aL hb).2.2.2 g,<-eY,(aL ha).2.2.2 g,<-eY,u0 b hb,u0 a ha,
      show eY (fW fun _=>(1:eC)) g.1=0 from g.2]; simp
    have u5:∀M:ℕ,eY (fW (bk (M+1) (fun j=>φ ((j:eC)/(M+1:ℕ))))) g.1=0:=fun M=>by
     have U:(0:eC)<((M+1:ℕ):eC):=by positivity
     have X:fW (bk (M+1) (fun j=>φ ((j:eC)/(M+1:ℕ)))) = ∑ j:Fin (M+1),φ ((j:eC)/(M+1:ℕ)) •
       fW ((Ico ((j:eC)/(M+1:ℕ)) (((j:ℕ)+1:eC)/(M+1:ℕ))).indicator fun _=>(1:eC)):=by
      have:∀s:Finset (Fin (M+1)),fW (fun x=>∑ j∈s,
       (Ico ((j:eC)/(M+1:ℕ)) (((j:ℕ)+1:eC)/(M+1:ℕ))).indicator (fun _=>φ ((j:eC)/(M+1:ℕ))) x) =
       ∑ j∈s,φ ((j:eC)/(M+1:ℕ)) • fW ((Ico ((j:eC)/(M+1:ℕ))
         (((j:ℕ)+1:eC)/(M+1:ℕ))).indicator fun _=>(1:eC)):=fun s=>by
       induction s using kw with
       | empty=>simpa using bj
       | @insert j s hj ih =>
        simp_rw[lE hj];have u6:(Ico ((j:eC)/(M+1:ℕ)) (((j:ℕ)+1:eC)/(M+1:ℕ))).indicator
         (fun _=>φ ((j:eC)/(M+1:ℕ)))=fun x =>
         φ ((j:eC)/(M+1:ℕ))*(Ico ((j:eC)/(M+1:ℕ))
          (((j:ℕ)+1:eC)/(M+1:ℕ))).indicator (fun _=>(1:eC)) x:=by
         ext x;by_cases N:x∈Ico ((j:eC)/((M+1:ℕ):eC)) (((j:eC)+1)/((M+1:ℕ):eC))
         · rw[iu N,iu N,jE]
         · rw[ho N,ho N,jh]
        rw[bv ((jj _).indicator iS) (memLp_finsetSum s fun i _=>(jj _).indicator iS),
         u6,ay _ ((jj 1).indicator iS),ih]
      exact this Finset.univ
     rw[X,eY,sum_inner]; refine jT fun j _ => ?_
     rw[k4,<-eY,R _ _ ⟨by positivity,(jd U).mpr
                      (by exact_mod_cast j.2.le)⟩ ⟨by positivity,(jd U).mpr
                      (by exact_mod_cast h9 j.2)⟩
                      ((i7 U).mpr (by linarith)),jh]
    exact ie (((fO.inner fN).tendsto _).comp (a0 w.1.continuous.continuousOn))
     (gA.congr fun M=>(u5 M).symm)
   by_contra hne
   have h8:0<‖g.1‖:=norm_pos_iff.mpr hne;obtain⟨φ,w,hd⟩:=bK g.1 (i0 h8)
   have:‖g.1‖^2=eY (g.1-fW φ) g.1:=by dsimp only[eY] at T;rw[eY,m8,T φ w,jr,ju]
   have v1:=iD (g.1-fW φ) g.1;rw[<-eY,<-this,gF (lY h8),nC,<-jg] at v1;nlinarith
 · obtain⟨φ,w,hd⟩:=bK z Q;have hh:gs φ:=⟨w.1.of_le (jA oj),
    lH fun hm=>(na (0:eC)) (w.2.2 (nG φ hm)).1,
    lH fun hm=>(na (1:eC)) (w.2.2 (nG φ hm)).2⟩
   exact⟨bf hh,by rwa[dist_comm,J φ hh]⟩
 · obtain⟨φ,w,hd⟩:=bK g.1 (i0 Q);let ψ₀:eC->eC:=f8 (1/2) (1/4);have p:fl (⊤:ℕ∞) ψ₀:=by
    have:ψ₀=fun x=>((1/4:eC)*g0)⁻¹*j2 ((x-1/2)/(1/4)):=by ext x; simp[ψ₀,mollifier]
    rw[this];exact iX.mul (bm.comp ((mK.sub iX).div_const (1/4)))
   have v:∫ t,ψ₀ t∂e5=1 := aW (by norm_num) (by norm_num) (by norm_num);let N₀:eC:=‖fW ψ₀‖+1
   obtain⟨e,q,u4⟩:=bK g.1 (show 0<ε/(2*N₀) by dsimp only[N₀]; positivity)
   let o:eC:=∫ t,e t∂e5;have W:|o|<=‖fW e-g.1‖:=by
    have v0:eY (fW fun _=>(1:eC)) g.1=0:=g.2;have:o=eY (fW fun _=>(1:eC)) (fW e-g.1):=by
     dsimp only[eY] at v0;rw[eY,inner_sub_right,v0,jr,<-eY,
      aq (jj 1) (aa q.1.continuous.continuousOn)];simp[o]
    rw[this]; refine (iD _ _).trans ?_
    have u9:‖fW fun _=>(1:eC)‖=1:=by rw[<-jP (gG _),aR (jj 1)]; simp[probReal_univ]
    rw[u9,iH]
   let ψ:eC->eC:=fun t=>e t-o*ψ₀ t
   have E:fl (⊤:ℕ∞) ψ:=q.1.sub (iX.mul p);let h:eC->eC:=fun x=>∫ t in (0:eC)..x,ψ t
   have h7:∀x,fB h (ψ x) x:=fun x =>
    intervalIntegral.integral_hasDerivAt_right (E.continuous.intervalIntegrable 0 x)
     (E.continuous.stronglyMeasurableAtFilter volume (fE x)) E.continuous.continuousAt
   have u1:deriv h=ψ:=funext fun x=>(h7 x).deriv
   have hh:gs h:=by
    refine⟨(contDiff_succ_iff_deriv (n:=(1:ℕ))).mpr ⟨fun x=>(h7 x).differentiableAt,
     by simp,by rw[u1]; exact E.of_le (by norm_num)⟩,by simp[h],?_⟩
    dsimp only[h];rw[gr zero_le_one,gZ];change ∫ t,(e t-o*ψ₀ t)∂e5=0
    rw[j0 ((aa q.1.continuous.continuousOn).integrable kb)
     (((aa p.continuous.continuousOn).integrable kb).const_mul _),
     gh,v,jE]; exact ko o
   refine⟨bf hh,?_,⟨h,hh,rfl⟩⟩
   rw[Metric.mem_ball,dist_comm,jg]; change ‖g.1-fW (deriv h)‖<ε;rw[nC,u1]
   have he:fW ψ-g.1=(fW e-g.1)-o•fW ψ₀:=by
    rw[show fW ψ=fW e-o•fW ψ₀ by
     rw[aM (aa q.1.continuous.continuousOn) ((aa p.continuous.continuousOn).const_mul _),
      ay _ (aa p.continuous.continuousOn)]]; abel
   rw[he];have K:0<N₀:=by dsimp only[N₀]; positivity
   have Y:‖fW e-g.1‖<ε/(2*N₀):=by rwa[<-jg]
   calc ‖(fW e-g.1)-o•fW ψ₀‖
     _ <= ‖fW e-g.1‖ + |o| * ‖fW ψ₀‖ :=
        (norm_sub_le _ _).trans (by rw[kE,fZ])
     _<=‖fW e-g.1‖*N₀:=by dsimp only[N₀]; nlinarith[gG (toL2Unit ψ₀)]
     _ < (ε/(2*N₀))*N₀:=nm Y K
     _ = ε/2:=by field_simp[K.ne']
     _ < ε:=j1 Q
private noncomputable def aP (a : eC) : fI L2Unit := @ite (fI gf) (a∈eF) (Classical.propDecidable _)
  (ad.map (fun b=>fW (ac ab a b))) (Measure.dirac 0)
private lemma aB : (∀a,fF (aP a)) /\ (∀B,fd B->fe (fun a=>aP a B)) /\ (∀a∈eF,∀(q:gf) {r:eC},0<r ->
  0<(aP a).real (fR q r)):=by
 have w:∀a∈eF,ff (ae a) (eE) := fun _ _=>aO _
 have O:∀a∈eF,fe (fun e=>fW (ac ab a e)) := fun a n=>ah
   (fun e=>(aj e).continuousOn.sub ((w a n).mul gd))
   fun t _=>(ag t).sub (fM.mul (ag a))
 have o:ff (fun a:eC=>fW (ae a)) (eF):=by
  refine ContinuousOn.congr (f:=fun a:eC=>(a*(1-a))⁻¹ • fW (fun t=>gg t a)) ?_ fun a n=>by
   have hm:fj (fun t=>gg t a) := aa (by unfold gg bridgeCov; fun_prop)
   dsimp only; rw[<-ay _ hm];exact aC fun t _=>by simp[ae,
    ml]
  refine (ContinuousOn.inv₀ (f:=fun a:eC=>a*(1-a)) (by fun_prop)
                                                        fun a (n:a∈eF)=>(g5 n.1 (eN n.2)).ne').smul
                                                         ?_
  refine Metric.continuousOn_iff.mpr fun a _ Y h6=>⟨Y/3,by positivity,fun b _ U => ?_⟩
  rw[jg,<-aM (aa (by unfold gg bridgeCov; fun_prop)) (aa (by unfold gg bridgeCov; fun_prop))]
  refine gI (aA ((aa (by unfold gg bridgeCov; fun_prop)).sub
             (aa (by unfold gg bridgeCov; fun_prop)))
   (show 0<=2 * |b-a| by positivity) fun t ht => ?_) (by
    have h8:|b-a| < Y/3:=by rwa[gJ] at U
    linarith)
  unfold gg bridgeCov;have X:|min t b-min t a|<=|b-a|:=by
   rcases ky t b with h1 | h1<;>rcases ky t a with h2 | h2
   · simp[min_eq_left h1,min_eq_left h2]
   · rw[ij h1,iR h2,abs_le]; constructor <;>
     linarith[jX (b-a),nM (b-a)]
   · rw[iR h1,ij h2,abs_le]; constructor <;>
     linarith[jX (b-a),nM (b-a)]
   · simp[min_eq_right h1,min_eq_right h2]
  have h7:|t*(b-a)|<=|b-a|:=by rw[gK,gF ht.1]; exact gu (go _) ht.2.le
  calc |min t b-t*b-(min t a-t*a)|
    _ = |(min t b-min t a)-t*(b-a)|:=by congr 1; ring
    _<=2 * |b-a|:=(abs_sub _ _).trans (by linarith)
 refine⟨fun a => ?_,fun B hB => ?_,fun a n q r hr => ?_⟩
 · classical unfold aP; split_ifs with n
   · exact gx (O a n).aemeasurable
   · infer_instance
 · let ev0:eC × af->eC:=fun p =>
    if p.1∈eF then ab p.2 p.1 else 0
   let Φ:eC × af->L2Unit:=fun p =>
    if p.1∈eF then
     fW (ab p.2)-ev0 p•fW (ae p.1)
    else 0
   have W:fe (fun e=>fW (ab e)) := ah (fun e=>(aj e).continuousOn) fun t _=>ag t
   have v:fe ev0 := (aX (fun e=>(aj e).continuousOn) (fun t _=>ag t)).comp (i8.prodMk je)
   have E:fe Φ:=by
    have K:fe (fun a:eC =>
     if a∈eF then fW (ae a) else 0):=by
     intro s Z;have h1:{a:eC | (if a∈eF then fW (ae a) else 0)∈s} =
      ((eF)∩(fun a=>fW (ae a)) ⁻¹' s) ∪
      ((eF)ᶜ ∩ (fun _:eC=>(0:gf)) ⁻¹' s):=by
      ext a; by_cases h:a∈eF
      · simp[h,h.1,h.2]
      · have hn:¬(0<a/\a<1):=h; simp[h,hn]
     change fd {a:eC | (if a∈eF then fW (ae a) else 0)∈s};rw[h1];refine MeasurableSet.union ?_
      (measurableSet_Ioo.compl.inter (fM Z))
     exact bA f5 o Z
    have R:Φ=fun p:eC × af =>
     if p.1∈eF then fW (ab p.2) - ev0 p•(if p.1∈eF then fW (ae p.1) else 0)
     else 0:=funext fun p=>by
     by_cases h:p.1∈eF
     · simp only[Φ,jN h]
     · simp only[Φ,l4 h]
    rw[R];exact Measurable.ite (measurableSet_Ioo.preimage je)
     ((W.comp i8).sub (v.smul (K.comp je))) fM
   have Q:=measurable_measure_prodMk_left (ν:=ad) (E hB)
   suffices heq_m:(fun a=>(aP a) B)=fun a=>ad (Prod.mk a ⁻¹' (Φ ⁻¹' B)) by rwa[heq_m]
   funext a; classical
   unfold aP;by_cases n:a∈eF
   · rw[jN n,jL (O a n) hB]; congr 1; ext e;have T:Φ (a,e)=fW (ac ab a e):=by
      simp only[Φ,ev0,jN n];rw[<-ay _ (aa (w a n)), <-aM (aa (aj e).continuousOn)
        ((aa (w a n)).const_mul _)]
      exact aC fun t _=>by simp[ac,mul_comm]
     simp[T]
   · rw[l4 n,Measure.dirac_apply' 0 hB]
     have J:Prod.mk a ⁻¹' (Φ ⁻¹' B)=if (0:gf)∈B then univ else ∅:=by
      ext e; simp only[ot,Φ,l4 n];by_cases h0:(0:gf)∈B<;>simp[h0]
     rw[J]; by_cases h0:(0:gf)∈B<;>simp[h0]
 · classical
   unfold aP;have N:fe (fun e=>fW (ac ab a e)) := ah (fun e=>(aj e).continuousOn.sub
      ((aO a).mul gd))
     (fun t _=>(ag t).sub (fM.mul (ag a)))
   rw[jN n,j3,jL N og.measurableSet];exact oh (dJ q hr n).ne' (jo _ _)
private lemma dE {f : eC -> eC} (hf : ff f (eE)) (J : f 0 = 0) (h1 : f 1 = 0) :
 (∀a∈eE,kX a (fW f)=if 0<=f a then 1 else 0) /\
 ki (fW f)=∫ a,kX a (fW f)∂e5:=by
 have b:∃g:eC->eC,lg (fW f) g:=⟨f,hf,J,h1,rfl⟩;have n:=Classical.choose_spec b
 have o:EqOn (Classical.choose b) f (eE) :=
  cO n.1 hf (n.2.1.trans J.symm) (n.2.2.1.trans h1.symm) n.2.2.2.symm
 have v:∀a∈eE,kX a (fW f)=if 0<=f a then 1 else 0 :=
  fun a E=>by unfold kX rhoPoint; rw[dif_pos b,o E]
 refine⟨v,?_⟩
 unfold ki rhoOccupation; rw[dif_pos b];have p:eF ∩ {x | 0<=Classical.choose b x} =
  eF ∩ {x | 0<=f x}:=by
  ext x; refine⟨fun⟨hx,h⟩=>⟨hx,?_⟩,fun⟨hx,h⟩=>⟨hx,?_⟩⟩
  · change 0<=f x; rwa[<-o (fY hx)]
  · change 0<=f x at h; change 0<=Classical.choose b x;rwa[o (fY hx)]
 have w:fd (eF ∩ {x | 0<=f x}) := by
   have:eF ∩ {x | 0<=f x} = Subtype.val '' {x:↥(eE) |
    x.1∈eF/\0<=f x.1}:=by
    ext x; constructor
    · rintro⟨hx,h⟩; exact⟨⟨x,fY hx⟩,⟨hx,h⟩,rfl⟩
    · rintro⟨⟨y,_⟩,⟨hy,h⟩,rfl⟩; exact⟨hy,h⟩
   rw[this];exact MeasurableEmbedding.subtype_coe ja |>.measurableSet_image.mpr
    ((measurableSet_Ioo.preimage measurable_subtype_coe).inter (iM fM hf.domRestrict.measurable))
 have q:∫ a,kX a (fW f)∂e5 = ∫ a,({x | 0<=f x}:Set eC).indicator (fun _=>(1:eC)) a∂e5:=by
  refine gb ?_
  filter_upwards[gq f5] with a E
  rw[v a (fY E)]; by_cases h:0<=f a<;>simp[h]
 have e:∫ a,(eF ∩ {x | 0<=f x}).indicator (fun _=>(1:eC)) a∂e5 =
  (volume (eF ∩ {x | 0<=f x})).toReal:=by
  rw[k7 _ w,gC,jE,j3,e5,unitMeasure,
   kA w,inter_assoc,inter_comm {x | 0<=f x},<-inter_assoc,inter_self]
 rw[p,<-e,q];refine gb ?_
 filter_upwards[gq f5] with a E
 by_cases h:0<=f a<;>simp[E,h]
private lemma cT : (∀ᵐ z∂ad.map (fun b=>fW (ab b)),∃f,lg z f) /\
 ∃(Z:Set gf) (Q:(eC->eC)->eC->Set gf), fd Z/\Z⊆ox /\ (∀a∈eF,aP a Zᶜ = 0) /\
  (∀(f:eC->eC) (r:eC),fd (Q f r)) /\
  (∀(f:eC->eC),ff f (eE)->∀{r:eC},0<r -> Q f r⊆c0SupBall f r) /\
  (∀{a r:eC},a∈eF->0<r->∀(f o:eC->eC), ff o (eE)->o 0=0->o 1=0->o a=0 ->
   (∀x∈eE,|o x-f x|<=r/4)->0<(aP a).real (Q f r)) /\
  (∀{a:eC},a∈eF->∀(f:eC->eC),f a≠0 -> ∃E:Set gf,fd E/\c0SupBall f |f a| ⊆ E/\aP a E=0):=by
 let u5:ℕ->ℕ->eC:=fun K i =>
  if n9 2 (i+1)<K then (K:eC)
  else 2*√(((n9 2 (i+1):eC)+1)*log 2)
 let Y:ℕ->Set af:=fun K=>univ.pi fun i=>Icc (-u5 K i) (u5 K i)
 have q6:∀n k,k<2^n->n9 2 (al n k+1)=n:=fun n k hk =>
  (Nat.log_eq_iff (Or.inr (by norm_num))).mpr ⟨by unfold al; have:=Nat.one_le_two_pow (n:=n); omega,
        by unfold al; rw[pow_succ]; have:=Nat.one_le_two_pow (n:=n); omega⟩
 have u0:∀K,Y K⊆aE:=fun K b w=>⟨K,fun n hn k hk=>by
  have:=eU (w (al n k) trivial);simpa[u5,q6 n k hk,not_lt.mpr hn] using this⟩
 have w4:log 2<=1:=(mY two_pos).trans (by norm_num);have q9:∀{n K:ℕ},4<=K->n<K ->
  2*√(((n:eC)+1)*log 2)<=(K:eC):=fun {n K} hK hn=>by
  have hy:(4:eC)<=K:=by exact_mod_cast hK
  have x8:(n:eC)+1<=K:=by exact_mod_cast h9 hn
  have hb:((n:eC)+1)*log 2<=K := (f9 (by positivity) w4).trans x8
  have h4:(2*√(((n:eC)+1)*log 2))^2<=(K:eC)^2:=by rw[la,hH (by positivity)]; nlinarith
  exact lK h4 (by positivity)
 have h8:∀{h6 K₂:ℕ},4<=K₂->h6<=K₂->Y h6⊆Y K₂ :=
  fun {h6 K₂} v6 q3 b w i _=>kR<|(eU (w i trivial)).trans (by
   by_cases h1:n9 2 (i+1)<h6
   · simp only[u5,jN h1,jN (gj h1 q3)]; exact_mod_cast q3
   · by_cases h2:n9 2 (i+1)<K₂
     · simp only[u5,l4 h1,jN h2]; exact q9 v6 h2
     · simp only[u5,l4 h1,l4 h2]; exact kj)
 have h7:aE ⊆ ⋃ K:ℕ,Y K:=fun b ⟨N₀,hN₀⟩=>by
  obtain⟨M,hM⟩:=kl (∑ i∈e8 (2^N₀),|b i|);let K:=max (max N₀ M) 4;refine mh ⟨K,fun i _=>kR ?_⟩
  by_cases v9:n9 2 (i+1)<K
  · simp only[u5,jN v9];by_cases hi:i<2^N₀
    · exact (Finset.single_le_sum (fun _ _=>go _) (eW hi)).trans
       (hM.le.trans (by exact_mod_cast (gB N₀ M).trans (gv _ _)))
    · let n:=n9 2 (i+1);have z1:2^n<=i+1:=Nat.pow_log_le_self 2 (oC i)
      have z3:i+1<2^(n+1):=Nat.lt_pow_succ_log_self (by norm_num:1<2) (i+1)
      have e1:2^(n+1)=2^n*2:=lp 2 n;have hk:i+1-2^n<2^n:=by omega
      have z8:al n (i+1-2^n)=i:=by unfold al; omega
      have y9:N₀<=n:=kD fun h=>hi (by
       have:2^(n+1)<=2^N₀:=k1 (by norm_num) h; omega)
      have u4:=hN₀ n y9 _ hk; rw[z8] at u4;exact u4.trans (q9 (gB _ _) v9)
  · simp only[u5,l4 v9];let n:=n9 2 (i+1);have z1:2^n<=i+1:=Nat.pow_log_le_self 2 (oC i)
    have z3:i+1<2^(n+1):=Nat.lt_pow_succ_log_self (by norm_num:1<2) (i+1)
    have e1:2^(n+1)=2^n*2:=lp 2 n;have u4:=hN₀ n (((gv N₀ M).trans (gv _ _)).trans (kD v9))
     (i+1-2^n) (by omega)
    rwa[show al n (i+1-2^n)=i by unfold al; omega] at u4
 have X:∀(K:ℕ) (b:af),b∈Y K->∀{ε:eC},0<ε -> ∃U:Set af,IsOpen U/\b∈U /\
   ∀v∈U∩Y K,∀t∈eE,|ab v t-ab b t| < ε:=by
  intro K b w ε T;have w3:Tendsto (fun N:ℕ=>∑' m:ℕ,bc (m+N)) fi (fE 0):=by
   simpa only[ko] using (gA.sub a5.hasSum.tendsto_sum_nat).congr' (eM fun N =>
     (eq_sub_of_add_eq' (a5.sum_add_tsum_nat_add N)).symm)
  obtain⟨p5,w7⟩:=Metric.tendsto_atTop.mp w3 (ε/4) (by positivity);let N:=max K p5
  let δ:eC:=ε/(2*((N:eC)+1));have u3:0<δ:=lv T (by positivity)
  let U:Set af:=⋂ i∈e8 (2^N),{u | |u i-b i| < δ};refine⟨U,isOpen_biInter_finset fun i _=>isOpen_lt
   (((jY i).sub fN).abs) fN,
   Set.mem_iInter₂.mpr fun i _=>by simp[u3],fun v ⟨hU',hω'⟩ t _ => ?_⟩
  have x3:∀u∈Y K,|∑' m,aG (m+N) u t|<=∑' m,bc (m+N):=fun u hu=>by
   have x5:=a5.comp_injective (l3 N);have u4:∀m,‖aG (m+N) u t‖<=bc (m+N):=fun m=>by
    rw[fZ];refine cW (m+N) u t (by positivity) fun k hk => ?_
    have z5:¬m+N<K:=not_lt_of_ge ((gv K p5).trans (nJ N m))
    simpa[u5,q6 (m+N) k hk,z5] using eU (hu (al (m+N) k) trivial)
   have x4:=Summable.of_nonneg_of_le (fun _=>gG _) u4 x5
   exact (fZ _ ▸ ny x4).trans (x4.tsum_le_tsum u4 x5)
  have hj:|(∑ n∈e8 N,aG n v t) - ∑ n∈e8 N,aG n b t| <= (N:eC)*δ:=by
   rw[<-hT];refine (iO _ _).trans ((gR fun n hn => ?_).trans (by rw[jI,k6,km]))
   unfold aG; rw[<-Finset.sum_sub_distrib];refine (iO _ _).trans ((gR fun k hk => ?_).trans (by
     rw[<-gN];exact f9 u3.le ((c5 n t).trans ((gu (by positivity) (kk
                (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num:(1:eC)<=2))))).trans
                (by norm_num)))))
   rw[<-sub_mul,gK,f6 (b1 n k t)];exact f4 (Set.mem_iInter₂.mp hU' _ (eW
    ((cN (eV hn) (eV hk)).trans_le (Nat.sub_le _ _)))).le (b1 n k t)
  have hl:∀u∈Y K,ab u t=(∑ n∈e8 N,aG n u t) + ∑' m,aG (m+N) u t:=fun u hu=>by
   simp only[ab,jN (u0 K hu)];exact ((bu (u0 K hu) t).sum_add_tsum_nat_add N).symm
  have he:∑' m,bc (m+N)<ε/4:=by
   have y8:0<=∑' m,bc (m+N) := tsum_nonneg fun m=>by unfold bc; positivity
   simpa[Real.dist_eq,abs_of_nonneg y8] using w7 N (gB K p5)
  have hw:(N:eC)*δ<ε/2:=by
   dsimp only[δ]; rw[mul_div_assoc',div_lt_div_iff₀ (by positivity) two_pos];nlinarith[jl (α:=eC) N]
  rw[hl v hω',hl b w];have h1:=x3 v hω'; have h2:=x3 b w;have h3:=jQ ((∑ n∈e8 N,aG n v t) -
   ∑ n∈e8 N,aG n b t)
   ((∑' m,aG (m+N) v t) - ∑' m,aG (m+N) b t)
  have h4:=abs_sub (∑' m,aG (m+N) v t) (∑' m,aG (m+N) b t)
  rw[show (∑ n∈e8 N,aG n v t+∑' m,aG (m+N) v t) - (∑ n∈e8 N,aG n b t+∑' m,aG (m+N) b t) =
   (∑ n∈e8 N,aG n v t - ∑ n∈e8 N,aG n b t) +
   (∑' m,aG (m+N) v t - ∑' m,aG (m+N) b t) by ring]
  linarith
 let v0:ℕ->Set eC:=fun K=>Icc (((K:eC)+3)⁻¹) (1-((K:eC)+3)⁻¹)
 let p0:ℕ->Set (eC × af):=fun K=>v0 K×ˢY (K+4)
 let q5:eC × af->L2Unit:=fun p=>fW (ac ab p.1 p.2)
 have e:∀K a,a∈v0 K->a∈eF:=fun K a J=>by
  have h3:(0:eC)<((K:eC)+3)⁻¹:=eQ (by positivity)
  have v9:((K:eC)+3)⁻¹<1/2:=by rw[mT]; exact inv_strictAnti₀ two_pos (by linarith[jl (α:=eC) K])
  exact⟨gj h3 J.1,gI J.2 (by linarith)⟩
 have R:∀{a:eC},a∈eF -> ff (ae a) (eE)/\ae a 0=0/\ae a 1=0 /\ ae a a=1:=fun {a} J=>by
  have hv:a*(1-a)≠0:=(g5 J.1 (eN J.2)).ne';exact⟨by unfold ae gg bridgeCov; fun_prop,
            by simp[ae,bridgeCov,J.1.le],
            by simp[ae,bridgeCov,J.2.le],
            by unfold ae gg bridgeCov; rw[min_self,show a-a*a=a*(1-a) by ring,
             n6 hv]⟩
 have v3:∀K,ff q5 (p0 K):=fun K=>by
  have m2:ff (fun p:eC × af=>fW (ab p.2)) (p0 K):=by
   exact ContinuousOn.comp (g:=fun b=>fW (ab b)) (f:=Prod.snd) (s:=p0 K) (t:=Y (K+4)) (fun b w =>
     kG fun ε T=>by
      obtain⟨U,p6,h0,p7⟩:=X (K+4) b w (i0 T);refine mq (mc (p6.mem_nhds h0) fun v u1 u2 => ?_)
      have hω':v∈U∩Y (K+4):=⟨u1,u2⟩;change dist (fW (ab v)) (fW (ab b))<ε;rw[jg,
       <-aM (aa (aj v).continuousOn) (aa (aj b).continuousOn)]
      exact gI (aA ((aa (aj v).continuousOn).sub (aa (aj b).continuousOn)) (i0 T).le
       fun t ht=>(p7 v hω' t (fY ht)).le) (j1 T))
    mA fun _ hp=>hp.2
  have m1:ff (fun p:eC × af=>ab p.2 p.1) (p0 K):=by
   rintro⟨a,b⟩ ⟨_,w⟩;refine kG fun ε T => ?_
   obtain⟨U,p6,h0,p7⟩:=X (K+4) b w (i0 T);obtain⟨δ,u3,u8⟩:=m0 (aj b).continuousAt (ε/2) (i0 T)
   refine mq (mc (prod_mem_nhds (jz a u3) (p6.mem_nhds h0)) fun⟨a',v⟩ ⟨p4,u1⟩ ⟨u9,u2⟩ => ?_)
   have h1:=p7 v ⟨u1,u2⟩ a' (fY (e K a' u9))
   have h2:|ab b a'-ab b a| < ε/2:=by simpa[Real.dist_eq] using u8 p4
   change dist (ab v a') (ab b a)<ε;rw[gJ,show ab v a'-ab b a =
    (ab v a'-ab b a')+(ab b a'-ab b a) by ring]
   linarith[jQ (ab v a'-ab b a') (ab b a'-ab b a)]
  have z9:ff (fun p:eC × af=>fW (ae p.1)) (p0 K):=by
   refine ContinuousOn.comp (g:=fun a=>fW (ae a)) (f:=Prod.fst)
    (s:=p0 K) (t:=v0 K) ?_ lh fun _ hp=>hp.1
   have y3:UniformContinuousOn (fun q:eC × eC=>ae q.1 q.2) (v0 K×ˢeE) :=
    (isCompact_Icc.prod iJ).uniformContinuousOn_of_continuous (by
     unfold ae gg bridgeCov;exact (ContinuousOn.div (s:=v0 K×ˢeE)
      (((continuous_snd.min ig).continuousOn).sub (mA.mul lh))
      (lh.mul (gd.sub lh))
      fun q hq =>
       (g5 (e K q.1 (Set.mem_prod.mp hq).1).1 (eN (e K q.1 (Set.mem_prod.mp hq).1).2)).ne'))
   intro a J;refine kG fun ε T => ?_
   obtain⟨δ,u3,u8⟩:=jC y3 (ε/2) (i0 T);refine mq (mc (jz a u3) fun a' p4 u9 => ?_)
   change dist (fW (ae a')) (fW (ae a))<ε;rw[jg,<-aM (aa (R (e K a' u9)).1) (aa (R (e K a J)).1)]
   refine gI (aA ((aa (R (e K a' u9)).1).sub (aa (R (e K a J)).1)) (i0 T).le fun x hx => ?_)
    (j1 T)
   have hd:dist (a',x) (a,x)<δ:=by rw[nE,dist_self]; exact max_lt p4 u3
   exact (gJ (ae a' x) (ae a x) ▸ u8 (a',x) ⟨u9,fY hx⟩ (a,x) ⟨J,fY hx⟩ hd).le
  refine (m2.sub (m1.smul z9)).congr fun⟨a,b⟩ ⟨J,_⟩ => ?_
  have q2:=(R (e K a J)).1;refine Eq.symm ?_
  change fW (ab b)-ab b a•fW (ae a) = fW (ac ab a b);rw[<-ay (ab b a) (aa q2),
   <-aM (aa (aj b).continuousOn) ((aa q2).const_mul _)]
  exact aC fun x _=>by dsimp only[ac,Pi.sub_apply,Pi.smul_apply,gC]; ring
 let Z:Set L2Unit:=⋃ K:ℕ,q5 '' p0 K;have q4:fd Z:=MeasurableSet.iUnion fun K =>
  ((isCompact_Icc.prod (isCompact_univ_pi fun _=>iJ)).image_of_continuousOn
   (v3 K)).isClosed.measurableSet
 have O:∀{a:eC},a∈eF->∀b:af, lg (fW (ac ab a b)) (ac ab a b) /\ ac ab a b a=0:=fun {a} J b=>by
  obtain⟨q2,y7,y6,y5⟩:=R J;exact⟨⟨(aj b).continuousOn.sub (q2.mul gd),
   by simp[ac,bS,y7],by simp[ac,b3,y6],rfl⟩,
   by simp[ac,y5]⟩
 have p3:Z⊆c0InteriorZeroSet:=by
  rintro _ ⟨_,⟨K,rfl⟩,⟨a,b⟩,⟨J,_⟩,rfl⟩;have ha':=e K a J
  exact⟨ac ab a b,(O ha' b).1,a,ha',(O ha' b).2⟩
 have v5:∀{a:eC},a∈eF->∀b∈aE, fW (ac ab a b)∈Z:=fun {a} J b w=>by
  obtain⟨h6,w8⟩:=mem_iUnion.mp (h7 w);obtain⟨K₂,v6⟩:=exists_nat_ge (min a (1-a))⁻¹;let K:=max h6 K₂
  have hm:0<min a (1-a):=lu J.1 (eN J.2);have q7:((K:eC)+3)⁻¹<=min a (1-a):=by
   have h1:(min a (1-a))⁻¹<=(K:eC)+3 :=
    v6.trans (by linarith[show (K₂:eC)<=K by exact_mod_cast gB h6 K₂])
   exact (inv_le_comm₀ (by positivity) hm).mpr h1
  refine mh ⟨K,(a,b),⟨⟨q7.trans (iP _ _), by linarith[q7.trans (ia a (1-a))]⟩,
   h8 (by omega) ((gv h6 K₂).trans (Nat.le_add_right K 4)) w8⟩,rfl⟩
 have v4:∀{a:eC},a∈eF -> fe (fun b:af=>fW (ac ab a b)):=fun {a} J =>
  ah (fun b=>(O J b).1.1) (fun t _=>(ag t).sub (fM.mul (ag a)))
 have q1:∀a∈eF,aP a Zᶜ = 0:=fun a J=>by
  simp only[aP,jN J,jL (v4 J) q4.compl];exact lC (fun b w hg=>w (v5 J b hg)) cr
 let v7:eC->gf->EReal:=fun x z =>
  limsup (fun i:ℕ=>(eY (fW (f8 x (1/((i:eC)+2)))) z:EReal)) fi
 have p1:∀x,fe (v7 x):=fun x =>
  Measurable.limsup fun i =>
   kS.comp (fN.inner fO).measurable
 have W:∀{x:eC},x∈eF->∀{z:gf} {g:eC->eC},
  lg z g->v7 x z=(g x:EReal):=fun {x} hx {z g} ⟨hgc,_,_,hzg⟩=>by
  subst hzg;exact (continuous_coe_real_ereal.continuousAt.tendsto.comp
   ((aN hx hgc).comp cK)).limsup_eq
 let Q:(eC->eC)->eC->Set L2Unit:=fun f r =>
  Z ∩ ⋂ (q:ℚ) (_:(q:eC)∈eF), {z | v7 (q:eC) z∈Icc (((f q-3*r/4:eC):EReal)) (((f q+3*r/4:eC):EReal))}
 have u7:∀f r,fd (Q f r):=fun f r =>
  q4.inter (MeasurableSet.iInter fun q=>MeasurableSet.iInter fun _ =>
   measurableSet_Icc.preimage (p1 q))
 have v1:∀f,ff f (eE)->∀{r:eC},0<r -> Q f r⊆c0SupBall f r:=fun f hf {r} hr z ⟨hzZ,hzQ⟩=>by
  obtain⟨g,hg,_⟩:=p3 hzZ;have d2:3*r/4<r:=by linarith
  refine⟨g,hg,fun x hx=>gI (le_of_not_gt fun z4 => ?_) d2⟩
  obtain⟨δ,u3,u8⟩:=mZ (hg.1.sub hf).abs x hx (|g x-f x| - 3*r/4) (eN z4)
  have z0:max (0:eC) (x-δ/2)<min 1 (x+δ/2) := max_lt (lu jW (by linarith[hx.1,u3]))
    (lu (by linarith[hx.2,u3]) (by linarith[u3]))
  obtain⟨q,x9,x6⟩:=exists_rat_btwn z0;have v8:(q:eC)∈eF := ⟨gI (gv _ _) x9,gj x6 (iP _ _)⟩
  have y4:dist (q:eC) x<δ:=by
   rw[gJ,mU];exact⟨by linarith[(gB (0:eC) (x-δ/2)).trans_lt x9],
             by linarith[x6.trans_le (ia 1 (x+δ/2))]⟩
  have p2:=u8 (q:eC) (fY v8) y4;rw[gJ] at p2;have e3:|g q-f q|<=3*r/4:=by
   have hm:v7 (q:eC) z∈Icc ((f q-3*r/4:eC):EReal)
    ((f q+3*r/4:eC):EReal):=Set.mem_iInter.mp (Set.mem_iInter.mp hzQ q) v8
   rw[W v8 hg] at hm;exact abs_sub_le_iff.mpr ⟨by linarith[EReal.coe_le_coe_iff.mp hm.2],
                                 by linarith[EReal.coe_le_coe_iff.mp hm.1]⟩
  have x8:-(|g x-f x| - 3*r/4) < |g q-f q| - |g x-f x|:=(mG p2).1;linarith
 have v2:∀{a r:eC},a∈eF->0<r->∀(f o:eC->eC), ff o (eE)->o 0=0->o 1=0->o a=0 ->
  (∀x∈eE,|o x-f x|<=r/4)->0<(aP a).real (Q f r):=by
  intro a r J hr f o w5 q0 p9 p8 z7;let U:Set af:={b | ∀t∈eE,|ab b t-o t| < r/4};have c1:0<ad U :=
   bR w5 q0 p9 (by positivity:0<r/4)
  have w9:U∩aE⊆(fun b=>fW (ac ab a b)) ⁻¹' Q f r:=by
   rintro b ⟨h0,hωG⟩;refine⟨v5 J b hωG,Set.mem_iInter.mpr fun q=>Set.mem_iInter.mpr fun hq => ?_⟩
   change v7 (q:eC) (fW (ac ab a b)) ∈ Icc (((f q-3*r/4:eC):EReal)) (((f q+3*r/4:eC):EReal))
   rw[W hq (O J b).1];have v8:=fY hq;have x7:=ch J v8;have h1:=(h0 (q:eC) v8).le
   have h2:|ae a q*(ab b a-o a)|<=r/4:=by
    rw[gK,f6 x7.1];exact (gu (go _) x7.2).trans (h0 a (fY J)).le
   have h3:=z7 (q:eC) v8;have z2:ac ab a b q-f q =
    (ab b q-o q)+(-(ae a q*(ab b a-o a))+(o q-f q)):=by
    dsimp only[ac]; rw[p8]; ring
   have u4:|ac ab a b q-f q|<=3*r/4:=by
    rw[z2];have hs:=jQ (ab b q-o q) (-(ae a q*(ab b a-o a))+(o q-f q))
    have m3:=jQ (-(ae a q*(ab b a-o a))) (o q-f q);rw[lw] at m3; linarith
   exact⟨EReal.coe_le_coe_iff.mpr (by linarith[(kR u4).1]),
                                       EReal.coe_le_coe_iff.mpr (by linarith[(kR u4).2])⟩
  have q3:ad U<=aP a (Q f r):=by
   have hu:U⊆U∩aE∪aEᶜ:=fun b w =>
    (em (b∈aE)).imp (fun h=>⟨w,h⟩) id
   calc ad U<=ad (U∩aE)+ad aEᶜ :=
         (j7 hu).trans (oz _ _)
     _ = ad (U∩aE):=by rw[cr,lF]
     _<=aP a (Q f r):=by
        simp only[aP,jN J,jL (v4 J) (u7 f r)]
        exact j7 w9
  have:=aB.1 a;exact oh (gj c1 q3).ne' (jo _ _)
 have x2:∀ᵐ z∂ad.map (fun b=>fW (ab b)), ∃f,lg z f:=by
  let S0:Set L2Unit:=⋃ K:ℕ,(fun b=>fW (ab b)) '' Y (K+4)
  have x1:∀K,ff (fun b=>fW (ab b)) (Y (K+4)):=fun K b w =>
   kG fun ε T=>by
    obtain⟨U,p6,h0,p7⟩:=X (K+4) b w (i0 T);refine mq (mc (p6.mem_nhds h0) fun v u1 u2 => ?_)
    change dist (fW (ab v)) (fW (ab b))<ε;rw[jg,<-aM (aa (aj v).continuousOn)
     (aa (aj b).continuousOn)]
    exact gI (aA ((aa (aj v).continuousOn).sub (aa (aj b).continuousOn)) (i0 T).le
     fun t ht=>(p7 v ⟨u1,u2⟩ t (fY ht)).le) (j1 T)
  have x0:fd S0:=MeasurableSet.iUnion fun K =>
   ((isCompact_univ_pi fun _=>iJ).image_of_continuousOn (x1 K)).isClosed.measurableSet
  have c2:fe (fun b=>fW (ab b)) := ah (fun b=>(aj b).continuousOn) fun t _=>ag t
  have w6:∀ᵐ z∂ad.map (fun b=>fW (ab b)),z∈S0 := mem_ae_iff.mpr<|by
   change ad.map (fun b=>fW (ab b)) S0ᶜ = 0;rw[jL c2 x0.compl]
   refine lC (fun b (w:fW (ab b) ∉ S0) =>
    fun (hg:b∈aE)=>w ?_) cr
   obtain⟨K,hK⟩:=mem_iUnion.mp (h7 hg);exact mh ⟨K,b,h8 (by omega) (Nat.le_add_right K 4) hK,rfl⟩
  exact w6.mono fun _ ⟨_,⟨_,rfl⟩,b,_,h⟩ =>
   ⟨ab b,(aj b).continuousOn,bS b,b3 b,h.symm⟩
 refine⟨x2,Z,Q,q4,p3,q1,u7,v1,v2,fun {a} J f hne => ?_⟩
 let Za:Set L2Unit:=Z ∩ {z | v7 a z=(0:EReal)};have q8:fd Za :=
  q4.inter ((jO (0:EReal)).preimage (p1 a))
 refine⟨Zaᶜ,q8.compl,fun z ⟨g,hg,v9⟩ ⟨_,hz0⟩ => ?_,?_⟩
 · have z6:g a=0:=EReal.coe_eq_zero.mp ((W J hg).symm.trans hz0)
   have:=v9 a (fY J); rw[z6,mx,lw] at this;exact na _ this
 · simp only[aP,jN J,jL (v4 J) q8.compl];refine lC (fun b w hg=>w ⟨v5 J b hg,?_⟩) cr
   change v7 a _ = (0:EReal);rw[W J (O J b).1,(O J b).2,EReal.coe_zero]
private lemma cP {μ : fI gf} (b : iL μ) : ∀ᵐ z ∂μ,∃f:eC->eC,lg z f:=by
 have e:μ=ad.map (fun n=>fW (ab n)) := brownianBridgeLaw_exists_unique.unique b
   ⟨af,inferInstance,ad,ab,ak,rfl⟩
 exact e ▸ cT.1
private noncomputable def cx (a : eC) (z : gf) : eC := if (0:EReal)<=limsup (fun n:ℕ =>
  (eY (fW (f8 a (1/((n:eC)+2)))) z:EReal)) fi then 1 else 0
private lemma cy {a : eC} (b : a ∈ eF) {f : eC -> eC} (hf : ff f (eE)) :
 cx a (fW f)=if 0<=f a then 1 else 0:=by
 have ht:limsup (fun n:ℕ =>
  (eY (fW (f8 a (1/((n:eC)+2)))) (fW f):EReal)) fi =
  (f a:EReal):=(continuous_coe_real_ereal.continuousAt.tendsto.comp
  ((aN b hf).comp cK)).limsup_eq
 simp only[cx,ht,EReal.coe_nonneg]
private lemma bL {μ : fI gf} (v : iL μ) : (∀a∈eF,kX a =ᵐ[μ] cx a/\fa (kX a) μ) /\ fa ki μ:=by
 have w:∀a∈eF,kX a =ᵐ[μ] cx a:=fun a e =>
  (cP v).mono fun z ⟨f,hf,h0,h1,hz⟩=>by rw[hz,cy e hf,(dE hf h0 h1).1 a (fY e)]
 have K:∀a,fe (cx a):=fun a=>Measurable.ite (iM fM (Measurable.limsup fun _ =>
   kS.comp (fN.inner fO).measurable))
  fM fM
 have O:∀n:ℕ,fk (fun a:eC=>fW (f8 a (1/((n:eC)+2)))) :=
  fun n=>continuous_iff_continuousAt.mpr fun a=>Metric.tendsto_nhds.mpr fun T o=>by
   let δ:eC:=1/((n:eC)+2);have q:0<δ:=by positivity
   have Q:fk (fun p:eC × eC=>f8 p.1 δ p.2):=by
    rw[show (fun p:eC × eC=>f8 p.1 δ p.2)=fun p =>
     (δ*g0)⁻¹*j2 ((p.2-p.1)/δ) from funext fun _=>by simp[mollifier,q]]
    exact fN.mul (bm.continuous.comp (by fun_prop))
   obtain⟨r,U,J⟩:=jC (((iJ (a:=a-1) (b:=a+1)).prod (iJ (a:=(0:eC)) (b:=1)))
     |>.uniformContinuousOn_of_continuous Q.continuousOn) (T/2) (i0 o)
   filter_upwards[jz a (lu U jW)] with b hb
   have E:|b-a| < min r 1:=by simpa[Real.dist_eq] using hb
   have h1:=E.trans_le (ia _ _);rw[jg,<-aM (aD b δ) (aD a δ)];refine (aA ((aD b δ).sub (aD a δ))
    (i0 o).le fun x R => ?_).trans_lt (j1 o)
   exact (gJ _ _ ▸ J (b,x) ⟨⟨by linarith[(mG h1).1],by linarith[(mG h1).2]⟩,fY R⟩
    (a,x) ⟨⟨by linarith,by linarith⟩,fY R⟩
    (by simpa[Prod.dist_eq,Real.dist_eq] using E.trans_le (iP _ _))).le
 have N:fe (fun p:eC × gf=>cx p.1 p.2):=Measurable.ite (iM fM (Measurable.limsup fun n =>
   kS.comp ((continuous_inner (𝕜:=eC)).measurable.comp (((O n).measurable.comp je).prodMk i8))))
  fM fM
 refine⟨fun a e=>⟨w a e,(K a).aestronglyMeasurable.congr (w a e).symm⟩,
  (StronglyMeasurable.integral_prod_left (μ:=e5) (f:=cx)
   N.stronglyMeasurable).aestronglyMeasurable.congr
   ((cP v).mono fun z ⟨f,hf,h0,h1,hz⟩=>by
    dsimp only; rw[hz,(dE hf h0 h1).2]
    exact gb ((gq f5).mono fun a e=>by dsimp only; rw[cy e hf,(dE hf h0 h1).1 a (fY e)]))⟩
private lemma dz {μ : fI gf} (Y : iL μ) {a : eC} (T : a ∈ eF) {h : eC -> eC} (hh : gs h)
 {F : gf -> eC} (hF : jH F) :
 ∫ z,(eZ F z (fW h)+F z*eY (fW (e0 h)) z) * kX a z ∂μ =
  -(h a*(√(2*π*(a*(1-a))))⁻¹)*∫ z,F z∂(aP a):=by
 have u7:=ak;have J:fe (fun b=>fW (ab b)) := ah (fun b=>(aj b).continuousOn) fun t _=>ag t
 have v:μ=ad.map (fun b=>fW (ab b)) := brownianBridgeLaw_exists_unique.unique Y
   ⟨af,inferInstance,ad,ab,u7,rfl⟩
 obtain⟨q5,K⟩:=bo Y;obtain⟨v8,o⟩:=hF.2.2.1; obtain⟨v7,u5⟩:=hF.2.2.2;obtain⟨Cd,v6,R⟩:=ax
 let e:=max v8 0; let v9:=max v7 0;have E:0<=e:=gB _ _;have N:fk (eX) :=
  (gl (n:=2)).continuous_deriv (by norm_num)
 let G:gf->eC:=fun z =>
  eZ F z (fW h)+F z*eY (fW (e0 h)) z
 have Q:fk G := ((apply eC eC (fW h)).continuous.comp hF.2.1).add
   (hF.1.continuous.mul (fN.inner fO))
 have u6:fb G μ := (be fP K h hF).1.add (be fP K h hF).2;have u8:fb (fun b=>G (fW (ab b))) ad :=
  (hD Q.aestronglyMeasurable J.aemeasurable).mp (v ▸ u6)
 have U:∀{η:eC},0<η -> ∫ b,G (fW (ab b))*e4 (ab b a/η)∂ad = -(h a*(η⁻¹*∫ b,F (fW (ab b)) *
    eX (ab b a/η)∂ad)):=fun {η} p=>by
  have W:∀{O:eC},0<O -> ∫ b,G (fW (ab b)) * e4 (eY (fW (f8 a O)) (fW (ab b))/η)∂ad =
   -(eY (fW (f8 a O)) (fW h)*(η⁻¹ * ∫ b,F (fW (ab b))*eX (eY (fW (f8 a O)) (fW (ab b))/η)∂ad)) :=
   fun {O} _=>by
    let ξ:=fW (f8 a O);let L:gf →L[ℝ] eC:=η⁻¹•innerSL eC ξ;let S:gf->eC:=fun z=>e4 (L z)
    have h7:∀z,fC (fun w=>F w*S w) (S z•eZ F z+(F z*eX (L z))•L) z:=fun z =>
     ((hF.1 z).hasFDerivAt.mul (((gl (n:=1)).differentiable
      lr (L z)).hasDerivAt.comp_hasFDerivAt z L.hasFDerivAt)).congr_fderiv
      (by ext w; simp[S]; ring)
    have p3:jH (fun z=>F z*S z) := ⟨fun z=>(h7 z).differentiableAt,
      by rw[show fderiv ℝ (fun z=>F z*S z) = _ from funext fun z=>(h7 z).fderiv]
         exact ((fL.comp L.continuous).smul hF.2.1).add
          ((hF.1.continuous.mul (N.comp L.continuous)).smul fN),
      ⟨e,fun z=>by rw[gK,f6 (f1 _)];exact (f9 (go _) (gi _)).trans ((o z).trans (gv _ _))⟩,
      ⟨v9+e*Cd*‖L‖,fun z=>by
       rw[(h7 z).fderiv];refine (norm_add_le _ _).trans (kh ?_ ?_)
       · rw[kE,fZ,f6 (f1 _)];exact (gu (gG _) (gi _)).trans ((u5 z).trans (gv _ _))
       · rw[kE,fZ,gK];exact f4 (g8 ((o z).trans (gv _ _)) (R _) (go _) E) (gG _)⟩⟩
    have h0:=cJ Y hh p3;obtain⟨p1,p0⟩:=be (Z:=fun z=>z) fP K h p3
    have v5:fa (fun z=>eZ (fun w=>F w*S w) z (fW h) + F z*S z*eY (fW (e0 h)) z)
     (ad.map fun b=>fW (ab b)):=by
     rw[<-v]; exact (p1.add p0).aestronglyMeasurable
    unfold ik ibpfBoundary at h0;rw[<-i9 p1 p0,v,gz J.aemeasurable v5] at h0
    have p4:(fun b=>eZ (fun z=>F z*S z) (fW (ab b)) (fW h) + F (fW (ab b))*S (fW (ab b)) *
      eY (fW (e0 h)) (fW (ab b))) =
     fun b=>G (fW (ab b))*S (fW (ab b)) + eY ξ (fW h)*(η⁻¹*(F (fW (ab b)) *
       eX (L (fW (ab b))))):=funext fun b=>by
     unfold eZ; rw[(h7 _).fderiv]; simp only[G,S,L,add_apply,ld,mP,gC]; ring
    have hj1:fb (fun b=>G (fW (ab b))*S (fW (ab b))) ad:=u8.norm.mono'
     ((Q.mul (fL.comp L.continuous)).measurable.comp J).aestronglyMeasurable (eM fun b=>by
       rw[fZ,gK,f6 (f1 _)];exact f9 (go _) (gi _))
    have hj2:fb (fun b=>F (fW (ab b)) * eX (L (fW (ab b)))) ad :=
     au ((hF.1.continuous.mul (N.comp L.continuous)).measurable.comp
      J).aestronglyMeasurable (e*Cd) (eM fun b=>by
       rw[gK]; exact g8 ((o _).trans (gv _ _)) (R _) (go _) E)
    simp_rw[p4] at h0;rw[i9 hj1 ((hj2.const_mul η⁻¹).const_mul _),gh, gh] at h0
    have q1:∀z,L z=eY ξ z/η:=fun _=>by simp[L,innerSL_apply_apply,div_eq_inv_mul]
    simp_rw[S,q1] at h0; linarith
  have hl:Tendsto (fun O:eC=>∫ b,G (fW (ab b)) * e4 (eY (fW (f8 a O)) (fW (ab b))/η)∂ad) (eO)
   (fE (∫ b,G (fW (ab b)) * e4 (ab b a/η)∂ad)) :=
   gP (fun b=>‖G (fW (ab b))‖) (eM fun _=>((Q.mul (fL.comp
     ((fN.inner fO).div_const η))).measurable.comp
     J).aestronglyMeasurable)
    (eM fun _=>eM fun b=>by rw[fZ,gK,f6 (f1 _)];exact f9 (go _) (gi _))
    u8.norm (eM fun b=>gA.mul ((fL.tendsto _).comp ((aN T (aj b).continuousOn).div_const η)))
  have hr:Tendsto (fun O:eC=>-(eY (fW (f8 a O)) (fW h)*(η⁻¹ * ∫ b,F (fW (ab b))*eX
    (eY (fW (f8 a O)) (fW (ab b))/η)∂ad)))
   (eO) (fE (-(h a*(η⁻¹*∫ b,F (fW (ab b)) * eX (ab b a/η)∂ad)))) :=
   ((aN T hh.1.continuous.continuousOn).mul (gA.mul (gP (F:=fun O b=>F (fW (ab b))*eX
      (eY (fW (f8 a O)) (fW (ab b))/η))
     (fun _=>e*Cd) (eM fun _ =>
      ((hF.1.continuous.mul (N.comp ((fN.inner fO).div_const
       η))).measurable.comp J).aestronglyMeasurable)
     (eM fun _=>eM fun b=>by rw[fZ,gK];exact g8 ((o _).trans (gv _ _)) (R _) (go _) E)
     (f7 _) (eM fun b=>gA.mul ((N.tendsto _).comp ((aN T (aj b).continuousOn).div_const η)))))).neg
  exact ie hl (hr.congr' (Eventually.mono i5 fun _ hδ=>(W hδ).symm))
 have hv:0<a*(1-a):=g5 T.1 (eN T.2);have u1:(a*(1-a)).toNNReal≠0:=(js hv).ne'
 have X:∀ᵐ b∂ad,ab b a≠0:=by
  have v4:=b2 u7 (fY T);rw[ae_iff,show {b:af | ¬ab b a≠0} = (fun b=>ab b a) ⁻¹' {(0:eC)} by
   ext; simp,<-Measure.map_apply (ag a) (measurableSet_singleton 0),v4,
   gaussianReal_apply_eq_integral _ u1]
  simp
 have u3:Tendsto (fun η:eC=>∫ b,G (fW (ab b)) * e4 (ab b a/η)∂ad) (eO) (fE (∫ z,G z*kX a z ∂μ)):=by
  have p6:fe (cx a):=Measurable.ite (iM fM (Measurable.limsup fun _ =>
    kS.comp (fN.inner fO).measurable))
   fM fM
  have p5:∫ z,G z*kX a z ∂μ = ∫ b,G (fW (ab b))*(if 0<=ab b a then 1 else 0)∂ad:=by
   have q0:∫ z,G z*kX a z ∂μ=∫ z,G z*cx a z ∂μ := gb (((bL Y).1 a T).1.mono
     fun z hz=>kF (G z * ·) hz)
   rw[q0,v,gz (f:=fun z=>G z*cx a z) J.aemeasurable (Q.measurable.mul p6).aestronglyMeasurable]
   exact gb (eM fun b=>by dsimp only; rw[cy T (aj b).continuousOn])
  rw[p5];exact gP (fun b=>‖G (fW (ab b))‖) (eM fun _=>(Q.measurable.comp J |>.mul
    (fL.measurable.comp ((ag a).div_const _))).aestronglyMeasurable)
   (eM fun _=>eM fun b=>by rw[fZ,gK,f6 (f1 _)];exact f9 (go _) (gi _))
   u8.norm (X.mono fun b p9=>gA.mul (by
    rcases ke p9 with hlt | hgt
    · rw[l4 hlt.not_ge];exact gA.congr' (Eventually.mono i5 fun η (p:0<η) =>
       (iB (mt hlt.le p.le)).symm)
    · rw[jN hgt.le];exact gA.congr' (Eventually.mono (Ioo_mem_nhdsGT hgt) fun η p =>
       (hQ ((lf p.1).mpr p.2.le)).symm)))
 have u2:Tendsto (fun η:eC=>η⁻¹*∫ b,F (fW (ab b)) * eX (ab b a/η)∂ad) (eO)
  (fE ((√(2*π*(a*(1-a))))⁻¹*∫ z,F z∂(aP a))):=by
  let pL:=aP a; have:=aB.1 a;have h6:=aO a;let ψ:eC->eC:=fun y=>fJ (a*(1-a)).toNNReal y *
   ∫ z,F (z+y•fW (ae a))∂pL
  have u0:fk ψ:=(by unfold fJ gaussianPDFReal; fun_prop :
                     fk (fJ (a*(1-a)).toNNReal)).mul
                     (continuous_iff_continuousAt.mpr fun q4 =>
                      gP (fun _=>e) (eM fun _=>(hF.1.continuous.comp
                        (fO.add fN)).aestronglyMeasurable)
                       (eM fun _=>eM fun z =>
                        (fZ _).trans_le ((o _).trans (gv _ _)))
                       (f7 e) (eM fun z=>(hF.1.continuous.tendsto _).comp
                        (gA.add (tendsto_id.smul gA))))
  have v0:∀y,|ψ y|<=(√(2*π*(a*(1-a))))⁻¹*e:=fun y=>by
   dsimp only[ψ]; rw[gK,f6 (gL _ _ _)];refine g8 ?_ (gQ.trans ((gH (eM fun _=>go _) (f7 e)
    (eM fun z=>(o _).trans (gv _ _))).trans
    (by simp[probReal_univ]))) (abs_nonneg _) (by positivity)
   rw[i6,g9 _ hv.le];exact f9 (by positivity) (np (by rw[jr,nO]; exact m7 (by positivity)))
  have v2:∀{η:eC},0<η->η⁻¹*∫ b,F (fW (ab b)) * eX (ab b a/η)∂ad =
   ∫ u in (0:eC)..1,eX u*ψ (η*u):=fun {η} p=>by
   have p7:fe (fun b=>fW (ac ab a b)) := ah (fun b=>(aj b).continuousOn.sub (h6.mul gd))
     fun s _=>(ag s).sub (fM.mul (ag a))
   have p8:ad.map (fun b=>fW (ac ab a b))=pL:=by simp[pL,aP,T]
   let g:eC × gf->eC:=fun q=>F (q.2+q.1•fW (ae a)) * eX (q.1/η)
   have p2:fe g:=(hF.1.continuous.comp (iW.add (ig.smul fN))).measurable.mul
    (N.measurable.comp (je.div_const η))
   have h1:∫ b,F (fW (ab b))*eX (ab b a/η) ∂ad=∫ q,g q∂((fy (a*(1-a)).toNNReal).prod pL):=by
    rw[<-p8,<-cC u7 T,gz ((ag a).prodMk p7).aemeasurable p2.aestronglyMeasurable]
    refine gb (eM fun b => ?_)
    have v3:fW (ac ab a b)+ab b a•fW (ae a) = fW (ab b):=by
     rw[<-ay _ (aa h6), <-bv (f:=ac ab a b) (g:=fun x=>ab b a*ae a x) (aa ((aj b).continuousOn.sub
        (h6.mul gd))) ((aa h6).const_mul _)]
     exact aC fun s _=>by simp[ac,mul_comm]
    simp only[g,v3]
   rw[h1,jV _ (au p2.aestronglyMeasurable (e*Cd) (eM fun q=>by
     rw[gK]; exact g8 ((o _).trans (gv _ _)) (R _) (go _) E)),
    iU u1]
   simp_rw[g,iF,gC, show ∀y,fJ (a*(1-a)).toNNReal y * ((∫ z,F (z+y•fW (ae a))∂pL)*eX (y/η)) =
     eX (η⁻¹*y)*ψ y from fun y=>by dsimp only[ψ]; rw[ml]; ring]
   have u4:∫ y,eX (η⁻¹*y)*ψ y = η*∫ u,eX u*ψ (η*u):=by
    simpa only[inv_inv,gF p,gC, fun y:eC=>mul_inv_cancel_left₀ p.ne' y] using
     mv (fun u=>eX u*ψ (η*u)) (a:=η⁻¹)
   rw[u4,inv_mul_cancel_left₀ p.ne',gr zero_le_one, <-iG jm];refine gb (eM fun u => ?_)
   by_cases hu:u∈Ioc (0:eC) 1
   · simp[hu]
   · rw[ho hu];rcases le_or_gt u 0 with h0 | h0
     · simp[bN h0]
     · simp[bl (le_of_not_ge fun h1=>hu ⟨h0,h1⟩)]
  have v1:∫ u in (0:eC)..1,eX u*ψ 0 = (√(2*π*(a*(1-a))))⁻¹*∫ z,F z∂pL:=by
   rw[intervalIntegral.integral_mul_const,bI,iH]
   simp[ψ,gaussianPDFReal_def,Real.coe_toNNReal _ hv.le]
  rw[show ∫ z,F z∂aP a=∫ z,F z∂pL from rfl,<-v1]
  refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
   (F:=fun η u=>eX u*ψ (η*u))
   (fun _=>Cd*((√(2*π*(a*(1-a))))⁻¹*e))
   (eM fun _=>(N.mul (u0.comp (fN.mul fO))).aestronglyMeasurable)
   (eM fun _=>eM fun u _=>by rw[fZ,gK];exact g8 (R u) (v0 _) (go _) v6)
   iT (eM fun u _=>gA.mul ((u0.tendsto 0).comp (by simpa using
                              ((tendsto_id (x:=fE (0:eC))).mono_left l0).mul_const u)))).congr'
   (Eventually.mono i5 fun _ p=>(v2 p).symm)
 exact (ie u3 (((gA.mul u2).neg).congr' (Eventually.mono i5 fun _ p=>(U p).symm))).trans (by ring)
private lemma dm {μ : fI gf} (o : iL μ) {h : eC -> eC} (hh : gs h) {F : gf -> eC} (hF : jH F) :
 ∫ z,(eZ F z (fW h)+F z*eY (fW (e0 h)) z) * ki z ∂μ = ∫ a,-(h a*(√(2*π*(a*(1-a))))⁻¹) *
   (∫ z,F z∂(aP a))∂e5:=by
 have N:=ak;have w:fe (fun b=>fW (ab b)) := ah (fun b=>(aj b).continuousOn) fun t _=>ag t
 have e:μ=ad.map (fun b=>fW (ab b)) := brownianBridgeLaw_exists_unique.unique o
   ⟨af,inferInstance,ad,ab,N,rfl⟩
 obtain⟨_,n⟩:=bo o;let G:gf->eC:=fun z =>
  eZ F z (fW h)+F z*eY (fW (e0 h)) z
 have v:fk G := ((apply eC eC (fW h)).continuous.comp hF.2.1).add
   (hF.1.continuous.mul (fN.inner fO))
 have T:fb (fun b=>G (fW (ab b))) ad := (hD v.aestronglyMeasurable w.aemeasurable).mp
   (e ▸ ((be fP n h hF).1.add (be fP n h hF).2))
 let ind:af × eC->eC:=fun p =>
  if 0<=(if p.2∈eF then ab p.1 p.2 else -1) then 1 else 0
 have q:fe ind:=Measurable.ite (iM fM (by
  rw[show (fun p:af × eC=>if p.2∈eF then ab p.1 p.2 else -1) = fun p=>if p.2∈eF then
    (if p.2∈eF then ab p.1 p.2 else 0) else -1 from
   funext fun p=>by by_cases hp:p.2∈eF<;>simp[hp]]
  exact Measurable.ite (measurableSet_Ioo.preimage i8) (aX (fun b=>(aj b).continuousOn)
    fun t _=>ag t) fM)) fM fM
 have K:fb (fun p:af × eC=>G (fW (ab p.1))*ind p) (ad.prod e5):=(T.norm.comp_fst e5).mono'
  (((v.measurable.comp w).comp je).mul q).aestronglyMeasurable
  (eM fun p=>by dsimp only[ind]; split_ifs<;>simp)
 have Q:fa (fun z=>G z*ki z) (ad.map fun b=>fW (ab b)):=by
  rw[<-e]; exact v.aestronglyMeasurable.mul (bL o).2
 have J:∫ z,G z*ki z ∂μ = ∫ p,G (fW (ab p.1))*ind p∂(ad.prod e5):=by
  rw[jV _ K,e,gz (f:=fun z=>G z*ki z) w.aemeasurable Q];refine gb (eM fun b => ?_)
  dsimp only; rw[gh,(dE (aj b).continuousOn (bS b) (b3 b)).2]
  exact kF _ (gb ((gq f5).mono fun a E=>by
   dsimp only; rw[(dE (aj b).continuousOn (bS b) (b3 b)).1 a (fY E)];dsimp only[ind]; rw[jN E]))
 rw[J,ob _ K];refine gb ((gq f5).mono fun a E => ?_)
 have O:fe (cx a):=Measurable.ite (iM fM (Measurable.limsup fun _ =>
   kS.comp (fN.inner fO).measurable))
  fM fM
 have R:∫ z,G z*kX a z ∂μ=∫ z,G z*cx a z ∂μ := gb (((bL o).1 a E).1.mono fun z U=>kF (G z * ·) U)
 dsimp only; rw[<-dz o E hh hF,show ∫ z,(fderiv ℝ F z (toL2Unit h) +
  F z*eY (fW (e0 h)) z)*kX a z ∂μ =
  ∫ z,G z*kX a z ∂μ from rfl,R,
  e,gz (f:=fun z=>G z*cx a z) w.aemeasurable (v.measurable.mul O).aestronglyMeasurable]
 exact gb (eM fun b=>by dsimp only[ind]; rw[jN E,cy E (aj b).continuousOn])
private lemma cE (W₁ W₂ : fT gf (fS jw))
 [IsFiniteMeasure W₁.variation] [IsFiniteMeasure W₂.variation]
 (h6 : ∀ (h : eC -> eC) (hh : gs h) (F : gf -> eC),
  kr F -> (∫ᵛ z, F z ∂•W₁) (bf hh) = (∫ᵛ z, F z ∂•W₂) (bf hh)) :
 W₁=W₂:=by
 have J:∀(ξ:gf),kr (fun z=>cos (eY ξ z)) /\ kr (fun z=>sin (eY ξ z)):=fun ξ=>by
  have Y:fl 1 (fun v:Fin 1->eC=>v 0):=contDiff_apply eC eC 0
  have Z:‖proj (R:=eC) (φ:=fun _:Fin 1=>eC) 0‖<=1 :=
   ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w=>by
    simpa only[iH,ContinuousLinearMap.proj_apply] using norm_le_pi_norm w 0
  refine⟨⟨1,fun v=>cos (v 0),fun _=>ξ, ⟨Real.contDiff_cos.comp Y,⟨1,fun _=>lS _⟩,⟨1,fun v=>by
    have hd:fC (fun w:Fin 1->eC=>cos (w 0)) ((-sin (v 0))•proj (R:=eC) (φ:=fun _:Fin 1=>eC) 0) v :=
     by
     change fC (cos ∘ fun w:Fin 1->eC=>w 0) _ v;exact (Real.hasDerivAt_cos (v 0)).comp_hasFDerivAt v
      ((proj (R:=eC) (φ:=fun _:Fin 1=>eC) 0).hasFDerivAt)
    rw[hd.fderiv,kE,fZ,lw];exact mul_le_one₀ (kd _) (gG _) Z⟩⟩,fun _=>rfl⟩,
   ⟨1,fun v=>sin (v 0),fun _=>ξ, ⟨Real.contDiff_sin.comp Y,⟨1,fun _=>kd _⟩,⟨1,fun v=>by
     have hd:fC (fun w:Fin 1->eC=>sin (w 0)) (cos (v 0)•proj (R:=eC) (φ:=fun _:Fin 1=>eC) 0) v := by
      change fC (sin ∘ fun w:Fin 1->eC=>w 0) _ v;exact (n1 (v 0)).comp_hasFDerivAt v
       ((proj (R:=eC) (φ:=fun _:Fin 1=>eC) 0).hasFDerivAt)
     rw[hd.fderiv,kE,fZ];exact mul_le_one₀ (lS _) (gG _) Z⟩⟩,fun _=>rfl⟩⟩
 have X:∀(W:fT gf (fS jw)) [IsFiniteMeasure W.variation] (u:jw), ∃p n:fI gf,fG p/\fG n /\
   ∀B,fd B->(W B) u=p.real B-n.real B:=fun W _ u=>by
  let ev:fS jw →L[ℝ] eC:=apply eC eC u;let s:SignedMeasure L2Unit := {
     measureOf':=fun B=>(W B) u
     empty':=by simp
     not_measurable':=fun B hB=>by rw[W.not_measurable hB]; rfl
     m_iUnion':=fun f hf hd=>ev.hasSum (W.m_iUnion hf hd) }
  refine⟨s.toJordanDecomposition.posPart,s.toJordanDecomposition.negPart,
   inferInstance,inferInstance,fun B hB => ?_⟩
  have:=kF (fun m:SignedMeasure gf=>m B) s.toSignedMeasure_toJordanDecomposition.symm
  simp only[JordanDecomposition.toSignedMeasure,sub_apply,
   Measure.toSignedMeasure_apply_measurable hB,j3] at this ⊢
  exact this
 ext B hB:1;have E:∀(h:eC->eC) (hh:gs h), (W₁ B) (bf hh)=(W₂ B) (bf hh):=fun h hh=>by
  let u:H01Dirichlet:=bf hh;obtain⟨e,n₁,_,_,N⟩:=X W₁ u;obtain⟨b,o,_,_,K⟩:=X W₂ u
  have U:e+o=b+n₁:=ll (funext fun ξ=>by
   have hc:=h6 h hh _ (J ξ).1;have hs:=h6 h hh _ (J ξ).2
   rw[a8 W₁ u e n₁ N (by fun_prop) zero_le_one fun _ =>
    lS
    _,
    a8 W₂ u b o K (by fun_prop) zero_le_one fun _ =>
     lS _]
    at hc
   rw[a8 W₁ u e n₁ N (by fun_prop) zero_le_one fun _ =>
    kd
    _,
    a8 W₂ u b o K (by fun_prop) zero_le_one fun _ =>
     kd _]
    at hs
   have O:∀(q:fI gf) [IsFiniteMeasure q], charFun q ξ=((∫ z,cos (eY ξ z)∂q:eC):ℂ) +
     ((∫ z,sin (eY ξ z)∂q:eC):ℂ)*I:=fun q _=>by
    rw[kI];have he:(fun z:gf=>gE ((eY z ξ:eC)*I))=fun z =>
     (cos (eY ξ z):ℂ)+(sin (eY ξ z):ℂ)*I :=
     funext fun z=>by rw[eY,gE,lx,Complex.exp_mul_I];simp[eY]
    simp_rw[he];rw[i9 (au (by fun_prop) 1 (eM fun _=>lS _)).ofReal ((au (by fun_prop) 1
               (eM fun _=>kd _)).ofReal.mul_const _),
     iF]
    have h0:∀f:gf->eC,∫ z,(f z:ℂ)∂q=((∫ z,f z∂q:eC):ℂ) := fun _=>integral_ofReal
    rw[h0,h0]
   have Q:∀(q ν:fI gf) [IsFiniteMeasure q] [IsFiniteMeasure ν],
    charFun (q+ν) ξ=charFun q ξ+charFun ν ξ:=fun q ν _ _=>by
    simp only[kI];exact integral_add_measure ((f7 (1:eC)).mono' (by fun_prop) (eM fun _=>kP (hX _)))
     ((f7 (1:eC)).mono' (by fun_prop) (eM fun _=>kP (hX _)))
   rw[Q,Q,O e,O o,O b,O n₁];apply Complex.ext<;>simp<;>linarith)
  have h7:=kF (fun q:fI gf=>q.real B) U
  rw[Measure.real,Measure.add_apply,ENNReal.toReal_add (jo _ _)
   (jo _ _),Measure.real,Measure.add_apply,
   ENNReal.toReal_add (jo _ _) (jo _ _)] at h7
  change e.real B+o.real B=b.real B+n₁.real B at h7;rw[N B hB,K B hB]; linarith
 ext u;obtain⟨un,T⟩:=mem_closure_iff_seq_limit.mp (by rw[dS.2.2.2.closure_eq]; exact n5 u)
 exact ie (((W₁ B).continuous.tendsto u).comp T.2)
  ((((W₂ B).continuous.tendsto u).comp T.2).congr fun n=>by
   obtain⟨h,hh,he⟩:=T.1 n; dsimp only[Function.comp_def];rw[he]; exact (E h hh).symm)

/-- Grothaus-Renner vector-measure representation, uniqueness, and exact `L^2(0, 1)` and
`(C_0[0, 1], ‖·‖_∞)` supports of `‖σ^{(a)}‖` and `‖ν‖` (`arXiv:2606.11951`, Theorem 5.20,
Lemma 5.23, and Remark 5.28): for the canonical continuous dense embedding
`j : H_0^1(0, 1) →L[ℝ] L^2(0, 1)`, each `a ∈ (0, 1)` admits a unique bounded-variation
`(H_0^1)'`-valued Borel vector measure `σ^{(a)}` representing the IbPF of `ρ^a μ^β`, with
`‖σ^{(a)}‖(L^2(0, 1)) = (2 π)^{-1/2}`, `supp_{L^2} ‖σ^{(a)}‖ = L^2(0, 1)`, and
`supp_{(C_0[0, 1], ‖·‖_∞)} ‖σ^{(a)}‖ = {f ∈ C_0[0, 1] : f(a) = 0}`; and `ρ μ^β` admits a unique
bounded-variation `(H_0^1)'`-valued Borel vector measure `ν` representing its IbPF, with
`‖ν‖(L^2(0, 1)) ≤ (2 π)^{-1/2}`, `supp_{L^2} ‖ν‖ = L^2(0, 1)`,
`supp_{(C_0[0, 1], ‖·‖_∞)} ‖ν‖ = C_0[0, 1]`, and full `‖ν‖`-concentration on the proper dense
interior-zero-hit set `c0InteriorZeroSet`. -/
theorem grothaus_renner_vectorMeasures_unique_and_full_support {μ : Measure L2Unit}
    (hμ : IsBrownianBridgeLaw μ) :
    ∃ j : H01Dirichlet →L[ℝ] L2Unit,
      Function.Injective j ∧ DenseRange j ∧
      (∀ h : ℝ → ℝ, IsDirichletDomainC2 h → ∃ u : H01Dirichlet, j u = toL2Unit h) ∧
      (∀ a ∈ Ioo (0 : ℝ) 1,
        ∃! σ : VectorMeasure L2Unit (StrongDual ℝ H01Dirichlet),
          IsFiniteMeasure σ.variation ∧
            (∀ (h : ℝ → ℝ) (u : H01Dirichlet) (F : L2Unit → ℝ),
              IsDirichletDomainC2 h → j u = toL2Unit h → IsCylinderFCb1 F →
              ∫ z, (fderiv ℝ F z (toL2Unit h) +
                F z * inner ℝ (toL2Unit (iteratedDeriv 2 h)) z) * rhoPoint a z ∂μ =
                (∫ᵛ z, F z ∂•σ : StrongDual ℝ H01Dirichlet) u) ∧
            σ.variation univ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) ∧
            (∀ z₀ : L2Unit, ∀ r : ℝ, 0 < r → 0 < σ.variation (Metric.ball z₀ r)) ∧
            (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → f 0 = 0 → f 1 = 0 →
              ((∀ r : ℝ, 0 < r → 0 < σ.variation (c0SupBall f r)) ↔ f a = 0))) ∧
      (∃! ν : VectorMeasure L2Unit (StrongDual ℝ H01Dirichlet),
        IsFiniteMeasure ν.variation ∧
          (∀ (h : ℝ → ℝ) (u : H01Dirichlet) (F : L2Unit → ℝ),
            IsDirichletDomainC2 h → j u = toL2Unit h → IsCylinderFCb1 F →
            ∫ z, (fderiv ℝ F z (toL2Unit h) +
              F z * inner ℝ (toL2Unit (iteratedDeriv 2 h)) z) * rhoOccupation z ∂μ =
              (∫ᵛ z, F z ∂•ν : StrongDual ℝ H01Dirichlet) u) ∧
          ν.variation univ ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) ∧
          (∀ z₀ : L2Unit, ∀ r : ℝ, 0 < r → 0 < ν.variation (Metric.ball z₀ r)) ∧
          (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → f 0 = 0 → f 1 = 0 →
            ∀ r : ℝ, 0 < r → 0 < ν.variation (c0SupBall f r)) ∧
          (∀ᵐ z ∂VectorMeasure.variation (V := StrongDual ℝ H01Dirichlet) ν,
            z ∈ c0InteriorZeroSet)) := by
 obtain⟨u3,u6,o,_⟩:=dS;obtain⟨_,Z,u1,q1,v6,u9,T,N,O,Y⟩ := cT
 refine⟨c4,u3,u6,fun h hh=>⟨bf hh,o h hh⟩, fun a b => ?_,?_⟩
 · let wa:fS H01Dirichlet :=
    -((√(2*π*(a*(1-a))))⁻¹)•ek a (fY b)
   have q:‖wa‖=(√(2*π))⁻¹:=by
    have hv:0<a*(1-a):=g5 b.1 (eN b.2);dsimp only[wa]; rw[kE,fZ,lw,gF (by positivity),
     dG (fY b),i3 (by positivity),nw,
     ip,inv_mul_cancel₀ (eS hv).ne',jE]
   let c₀:eC:=(√(2*π))⁻¹;have e:0<c₀:=by dsimp only[c₀]; positivity
   have q6:=cp (lam:=Measure.dirac a) (w:=fun _=>wa) (g:=fun _=>c₀) (κ:=aP) (fun _=>fM) fM
    (f7 c₀) (fun _=>e.le)
    (fun _ u=>(wa.le_opNorm u).trans_eq (by rw[q]))
    aB.1 aB.2.1
   let σ:=cn (Measure.dirac a) (fun _=>wa) (fun _=>c₀) aP (fun _=>fM) fM (f7 c₀) (fun _=>e.le)
    (fun _ u=>(wa.le_opNorm u).trans_eq (by rw[q]))
    aB.1 aB.2.1
   obtain⟨p3,v,J,U,u2⟩:=q6;have:fG σ.variation:=U
   have p:∀B,fd B->‖σ B‖=c₀*(aP a).real B:=fun B hB=>by
    have v7:σ B=(aP a).real B•wa:=by ext u; rw[p3 B hB u,integral_dirac]; simp only[wa,ld,gC];ring
    rw[v7,kE,fZ,f6 gV,q,iy]
   have h8:σ.variation univ=ofReal c₀:=by
    refine ni (J.trans_eq (by simp)) ?_
    have Q:=σ.enorm_measure_le_variation univ;have:=aB.1 a
    rw[<-nV,p univ MeasurableSet.univ,i2,jE] at Q;exact Q
   have W:∀z₀:gf,∀r:eC,0<r->0<σ.variation (fR z₀ r) := fun z₀ r hr=>by
     have h1:0<‖σ (fR z₀ r)‖:=by rw[p _ og.measurableSet];exact g5 e (aB.2.2 a b z₀ hr)
     have Q:=σ.enorm_measure_le_variation (fR z₀ r);rw[<-nV] at Q;exact (jk h1).trans_le Q
   have hrep:∀(h:eC->eC) (u:jw) (F:gf->eC), gs h->c4 u=fW h->kr F -> ∫ z,(eZ F z (fW h) +
     F z*eY (fW (e0 h)) z)*kX a z ∂μ =
     (∫ᵛ z,F z ∂•σ) u:=fun h u F hh hu hF=>by
    have p0:u=bf hh:=u3 (hu.trans (o h hh).symm);subst p0;have X:=ao hF;obtain⟨C,hC⟩:=X.2.2.1
    rw[dz hμ b hh X, u2 _ F (max C 0) X.1.continuous.measurable (gB _ _)
      fun z=>(hC z).trans (gv _ _),integral_dirac]
    simp[wa,bi (Ioo_subset_Icc_self b),bO hh (Ioo_subset_Icc_self b), iy]
   have u7:∀f:eC->eC,ff f (eE)->f 0=0->f 1=0 ->
    ((∀r:eC,0<r->0<σ.variation (c0SupBall f r))<->f a=0):=fun f hf v1 p2=>by
    refine⟨fun p8=>by_contra fun q0 => ?_,fun p1 r hr => ?_⟩
    · obtain⟨E,q7,v5,v0⟩:=Y b f q0;obtain⟨_,u4,_⟩:=bs (lam:=Measure.dirac a) (g:=fun _=>c₀)
       (κ:=aP) fM (f7 c₀) (fun _=>e.le)
       aB.1 aB.2.1
      have q8:σ.variation E=0:=mo ((v E).trans_eq (by rw[u4 E q7,lintegral_dirac,v0,jh]))
      exact (na 0) ((p8 |f a| (l9 q0)).trans_le ((j7 v5).trans_eq q8))
    · have h1:0<‖σ (u1 f r)‖:=by
       rw[p _ (T f r)];exact g5 e (O b hr f f hf v1 p2 p1 fun _ _=>by rw[ko,l8]; positivity)
      have Q:=σ.enorm_measure_le_variation (u1 f r);rw[<-nV] at Q
      exact (jk h1).trans_le (Q.trans (j7 (N f hf hr)))
   refine⟨σ,⟨U,hrep,h8,W,u7⟩,fun σ' ⟨hfin',hrep',_⟩ => ?_⟩
   have:=hfin';exact cE σ' σ fun h hh F hF =>
    (hrep' h (bf hh) F hh (o h hh) hF).symm.trans (hrep h (bf hh) F hh (o h hh) hF)
 · let c₀:eC:=(√(2*π))⁻¹;have e:0<c₀:=by dsimp only[c₀]; positivity
   let w:eC->fS H01Dirichlet:=fun a =>
    if b:a∈eF then
     -((√(2*π*(a*(1-a))))⁻¹)•ek a (fY b)
    else 0
   have v8:∀u,fe (fun a=>w a u):=fun u=>by
    have hc:ff (fun a=>-((√(2*π*(a*(1-a))))⁻¹) * evalH01 u a) (eF) :=
     (ContinuousOn.inv₀ (ContinuousOn.sqrt (by fun_prop)) fun a b =>
                                                (eS (g5 (by positivity) (g5 b.1 (eN b.2)))).ne').neg
                                                |>.mul ((bB u).mono fY)
    intro s hs;have p5:(fun a=>w a u) ⁻¹' s = (eF∩(fun a=>-((√(2*π*(a*(1-a))))⁻¹)*evalH01 u a) ⁻¹'
      s)
      ∪ ((eF)ᶜ ∩ (fun _:eC=>(0:eC)) ⁻¹' s):=by
     ext a; by_cases b:a∈eF
     · simp only[ot,mem_union,nj,mem_compl_iff,b,not_true_eq_false, false_and,or_false,true_and]
       simp only[w,lb b,ld,bi (fY b), gC,nv]
     · simp only[ot,mem_union,nj,mem_compl_iff,b,false_and, not_false_eq_true,true_and,false_or]
       simp only[w,dif_neg b,zero_apply]
    rw[p5];exact (bA f5 hc hs).union (measurableSet_Ioo.compl.inter (fM hs))
   have v9:∀a u,|w a u|<=c₀*‖u‖:=fun a u=>by
    by_cases b:a∈eF
    · have hv:0<a*(1-a):=g5 b.1 (eN b.2);refine ((w a).le_opNorm u).trans_eq ?_
      have q3:(√(a*(1-a)))≠0:=(eS hv).ne';simp only[w,lb b]; rw[kE,fZ,lw,
       gF (by positivity),dG (fY b),
       i3 jc.le,nw]
      dsimp only[c₀]; field_simp[q3]
    · simp only[w,dif_neg b,zero_apply,l8];exact gk e.le (gG u)
   let ν:=cn e5 w (fun _=>c₀) aP v8 fM (f7 c₀) (fun _=>e.le) v9 aB.1 aB.2.1
   obtain⟨p3,v,J,U,u2⟩:=cp (lam:=e5) (w:=w) (g:=fun _=>c₀) (κ:=aP) v8 fM (f7 c₀)
    (fun _=>e.le) v9 aB.1 aB.2.1
   have:fG ν.variation:=U;have h7:ν.variation univ<=ofReal c₀ := J.trans_eq (by simp[probReal_univ])
   have R:∀(B:Set gf),fd B->∀(δ:eC),0<δ->δ<=1 ->
    (∀a∈Ioo (0:eC) δ,0<(aP a).real B)->0<ν.variation B :=
    fun B hBm δ hδ0 hδ1 hBpos=>by
    have n:gs (fun x=>sin (π*x)) := ⟨(Real.contDiff_sin.comp (iX.mul mK)).of_le oj, by simp,by simp⟩
    have p6:(ν B) (bf n)<0:=by
     rw[p3 B hBm (bf n)];have p7:∫ a,w a (bf n)*(aP a).real B∂e5 =
      -(∫ a,(√(2*π*(a*(1-a))))⁻¹*sin (π*a) * (aP a).real B∂e5):=by
      rw[<-lQ]; refine gb ?_
      filter_upwards[gq f5] with a b
      simp only[w,lb b,ld, bi (fY b),bO n (fY b), gC]; ring
     rw[p7,neg_lt_zero];have hi:fb (fun a=>(√(2*π*(a*(1-a))))⁻¹ * sin (π*a)*(aP a).real B) e5 :=
      au ((((v8 (bf n)).neg).mul (aB.2.1 B hBm).ennreal_toReal).aestronglyMeasurable.congr
       (by filter_upwards[gq f5] with a b
           simp only[Pi.mul_apply,Pi.neg_apply,w,lb b,ld, bi (fY b),bO n (fY b), gC,nv,neg_neg,j3]))
       (c₀*‖bf n‖) (by
        filter_upwards[gq f5] with a b
        have:=aB.1 a;have h1:=v9 a (bf n);simp only[w,lb b,ld, bi (fY b),bO n (fY b), gC] at h1
        rw[gK,f6 gV];exact (f9 (go _) jB).trans (by simpa only[nv,lw] using h1))
     refine (integral_pos_iff_support_of_nonneg_ae ?_ hi).mpr ?_
     · filter_upwards[gq f5] with a b
       exact gk (gk (by positivity) (lo (g5 io b.1) (kz io b.2)).le) gV
     · have p4:Ioo (0:eC) δ⊆Function.support (fun a =>
        (√(2*π*(a*(1-a))))⁻¹*sin (π*a) * (aP a).real B):=fun a b=>by
        have K:a∈eF:=⟨b.1,gj b.2 hδ1⟩;exact (g5 (g5 (eQ (eS (g5 jc (g5 K.1 (eN K.2))))) (lo
         (g5 io K.1) (kz io K.2)))
         (hBpos a b)).ne'
       have hm:(0:ℝ≥0∞)<e5 (Ioo 0 δ):=by
        rw[kA f5, ji (Ioo_subset_Ioo_right hδ1),Real.volume_Ioo,jr];exact jk hδ0
       exact gj hm (j7 p4)
    have hn:0<‖ν B‖:=norm_pos_iff.mpr fun h0=>by simp[h0] at p6
    have Q:=ν.enorm_measure_le_variation B; rw[<-nV] at Q;exact (jk hn).trans_le Q
   have W:∀z₀:gf,∀r:eC,0<r->0<ν.variation (fR z₀ r) := fun z₀ r hr=>R _ og.measurableSet 1 jW kj
     fun a b=>aB.2.2 a b z₀ hr
   have u8:∀f:eC->eC,ff f (eE)->f 0=0->f 1=0 ->
    ∀r:eC,0<r->0<ν.variation (c0SupBall f r):=fun f hf v1 p2 r hr=>by
    obtain⟨v4,u5,h6⟩:=mZ hf 0 ⟨kj,zero_le_one⟩ (r/4) (by positivity);let δ:eC:=min v4 (1/2)
    refine (R (u1 f r) (T f r) δ (lu u5 (by norm_num))
                                             ((ia _ _).trans (by norm_num)) fun a b => ?_).trans_le
                                             (j7 (N f hf hr))
    have K:a∈eF := ⟨b.1,gj (gj b.2 (ia _ _)) (by norm_num)⟩;have p1:|f a|<=r/4:=by
     have:=h6 a (fY K) (by
      rw[gJ,jr,gF b.1];exact gj b.2 (iP _ _))
     simpa[Real.dist_eq,v1] using this.le
    have hv:a*(1-a)≠0:=(g5 K.1 (eN K.2)).ne'
    have q4:ff (ae a) (eE):=by unfold ae gg bridgeCov; fun_prop
    have q5:ae a a=1:=by unfold ae gg bridgeCov;rw[n4,show a-a*a=a*(1-a) by ring,n6 hv]
    exact O K hr f (fun x=>f x-f a*ae a x) (hf.sub (gd.mul q4)) (by simp[v1,ae,bridgeCov,K.1.le])
     (by simp[p2,ae,bridgeCov,K.2.le])
     (by simp[q5])
     fun x hx=>by
      have p9:=ch K hx;rw[show f x-f a*ae a x-f x = -(f a*ae a x) by ring,
       lw,gK,f6 p9.1]
      exact (f9 (go _) p9.2).trans p1
   have u0:∀ᵐ z ∂ν.variation,z∈c0InteriorZeroSet:=by
    obtain⟨_,u4,_⟩:=bs (lam:=e5) (g:=fun _=>c₀) (κ:=aP) fM (f7 c₀) (fun _=>e.le) aB.1 aB.2.1
    have h0:ν.variation Zᶜ = 0:=mo ((v Zᶜ).trans_eq (by
     rw[u4 Zᶜ q1.compl];exact (lintegral_eq_zero_iff' (fM.mul (aB.2.1 Zᶜ
       q1.compl)).aemeasurable).mpr
      ((gq f5).mono fun a b=>by simp[u9 a b])))
    exact ae_iff.mpr (lC (compl_subset_compl.mpr v6) h0)
   have hrep:∀(h:eC->eC) (u:jw) (F:gf->eC), gs h->c4 u=fW h->kr F -> ∫ z,(eZ F z (fW h) +
     F z*eY (fW (e0 h)) z)*ki z ∂μ =
     (∫ᵛ z,F z ∂•ν) u:=fun h u F hh hu hF=>by
    have p0:u=bf hh:=u3 (hu.trans (o h hh).symm);subst p0;have X:=ao hF;obtain⟨C,hC⟩:=X.2.2.1
    rw[dm hμ hh X, u2 _ F (max C 0) X.1.continuous.measurable (gB _ _) fun z=>(hC z).trans (gv _ _)]
    refine gb ?_
    filter_upwards[gq f5] with a b
    simp only[w,lb b,ld, bi (fY b),bO hh (fY b), gC]; ring
   refine⟨ν,⟨U,hrep,h7,W,u8,u0⟩,fun ν' ⟨hfin',hrep',_⟩ => ?_⟩
   have:=hfin';exact cE ν' ν fun h hh F hF =>
    (hrep' h (bf hh) F hh (o h hh) hF).symm.trans (hrep h (bf hh) F hh (o h hh) hF)
private lemma b5 {μ : fI gf} (J : iL μ) (G : TestVectorField) : (∀a∈eF,∫ z,G.divAdj z*kX a z ∂μ =
  (√(2*π*(a*(1-a))))⁻¹*∫ z,G.evalAt z a∂(aP a)) /\
 ∫ z,G.divAdj z*ki z ∂μ = ∫ a,(√(2*π*(a*(1-a))))⁻¹ * (∫ z,G.evalAt z a∂(aP a))∂e5:=by
 obtain⟨X,K⟩:=bo J;obtain⟨n,o⟩:=bL J;have p:∀(i:Fin G.rank) (f:gf->eC),(∀z,|f z|<=1) ->
  fa f μ->fb (fun z =>
   (-eZ (G.coeff i) z (fW (G.dir i)) - G.coeff i z*eY (fW (e0 (G.dir i))) z)*f z) μ :=
  fun i f U T=>by
   obtain⟨h1,h2⟩:=be fP K (G.dir i) (ao (G.coeff_fcb1 i));have Z:=h1.neg.sub h2
   exact Z.norm.mono' (Z.aestronglyMeasurable.mul T) (eM fun z=>by
    rw[fZ,gK,fZ];exact f9 (go _) (U z))
 have w:∀a z,|kX a z|<=1:=fun _ _=>by unfold kX rhoPoint; split_ifs<;>norm_num
 have E:∀z,|ki z|<=1:=fun _=>by
  unfold ki rhoOccupation; split_ifs
  · rw[f6 ENNReal.toReal_nonneg];exact jt zero_le_one
     ((j7 inter_subset_left).trans (by simp[Real.volume_Ioo]))
  · norm_num
 have O:∀a (i:Fin G.rank),fb (fun z=>G.coeff i z*G.dir i a) (aP a) := fun a i=>by
   have:=aB.1 a;have q:=ao (G.coeff_fcb1 i);obtain⟨b,e⟩:=q.2.2.1
   exact (au q.1.continuous.aestronglyMeasurable (max b 0)
    (eM fun z=>(e z).trans (gv _ _))).mul_const _
 refine⟨fun a v => ?_,?_⟩
 · unfold TestVectorField.divAdj TestVectorField.evalAt; simp_rw[Finset.sum_mul]
   rw[iZ _ fun i _=>p i _ (w a) (n a v).2, iZ _ fun i _=>O a i,gN];refine ga rfl fun i _ => ?_
   simp_rw[show ∀z,(-eZ (G.coeff i) z (fW (G.dir i)) -
    G.coeff i z*eY (fW (e0 (G.dir i))) z)*kX a z =
    -((eZ (G.coeff i) z (fW (G.dir i)) + G.coeff i z*eY (fW (e0 (G.dir i))) z)*kX a z)
    from fun _=>by ring]
   rw[lQ,dz J v (G.dir_domain i) (ao (G.coeff_fcb1 i)),iF]; ring
 · have W:∀i:Fin G.rank,fb (fun a =>
    (√(2*π*(a*(1-a))))⁻¹*(G.dir i a * ∫ z,G.coeff i z∂(aP a))) e5:=fun i=>by
    have hh:=G.dir_domain i;have q:=ao (G.coeff_fcb1 i);obtain⟨b,e⟩:=q.2.2.1;have Q:=(bY aB.1 aB.2.1
     q.1.continuous.measurable (gB b 0)
     fun z=>(e z).trans (gv _ _)).aestronglyMeasurable (μ:=e5)
    refine au (((ContinuousOn.inv₀ (by fun_prop) fun a (v:a∈eF) =>
                               (eS (g5 jc (g5 v.1 (eN v.2)))).ne')
                               |>.aestronglyMeasurable f5).mul
                               (hh.1.continuous.aestronglyMeasurable.mul Q))
     (‖bf hh‖*max b 0) ((gq f5).mono fun a v=>by
      have:=aB.1 a;have ha':=fY v;have Y:0<√(a*(1-a)) := eS (g5 v.1 (eN v.2))
      have R:|G.dir i a|<=‖bf hh‖*√(a*(1-a)):=by
       have h0:=(ek a ha').le_opNorm (bf hh);rwa[bi ha',bO hh ha',dG ha',fZ, iy] at h0
      have N:|∫ z,G.coeff i z∂aP a|<=max b 0:=gQ.trans ((gH (eM fun _=>go _)
        (f7 (max b 0)) (eM fun z =>
         (e z).trans (gv b 0))).trans (by simp[probReal_univ]))
      rw[gK,gK,gF (eQ (eS (g5 jc (g5 v.1 (eN v.2))))),i3 jc.le, nw]
      exact (g8 (f4 (inv_le_one_of_one_le₀ (nR (by linarith[m9]))) (by positivity))
       (g8 R N (go _) (gk (gG _) Y.le))
       (gk (go _) (go _)) (by positivity)).trans_eq (by field_simp[Y.ne']))
   unfold TestVectorField.divAdj TestVectorField.evalAt; simp_rw[Finset.sum_mul]
   rw[iZ _ fun i _=>p i _ E o, show ∫ a,(√(2*π*(a*(1-a))))⁻¹ *
     (∫ z,∑ i:Fin G.rank,G.coeff i z*G.dir i a∂aP a)∂e5 =
     ∑ i:Fin G.rank,∫ a,(√(2*π*(a*(1-a))))⁻¹ * (G.dir i a*∫ z,G.coeff i z∂aP a)∂e5 by
     rw[<-iZ _ fun i _=>W i];exact gb (eM fun a=>by
      dsimp only; rw[iZ _ fun i _=>O a i,gN];exact ga rfl fun i _=>by rw[iF]; ring)]
   refine ga rfl fun i _ => ?_
   simp_rw[show ∀z,(-eZ (G.coeff i) z (fW (G.dir i)) - G.coeff i z*eY (fW (e0 (G.dir i))) z)*ki z =
    -((eZ (G.coeff i) z (fW (G.dir i)) + G.coeff i z*eY (fW (e0 (G.dir i))) z)*ki z)
    from fun _=>by ring]
   rw[lQ,dm J (G.dir_domain i) (ao (G.coeff_fcb1 i)),<-lQ];exact gb (eM fun _=>by ring)
private lemma ee {μ : fI gf} (X : iL μ) : ¬InBVL2L2 μ rhoOccupation:=fun⟨M,hM⟩=>by
 let K:eC:=√(2*π)*(max M 0+1);let T:eC:=max 8 ((2*K+8)^2);have E:0<T:=by positivity
 let ε:eC:=fQ (-T);have n:0<ε:=i4 _;have O:ε<=1/32:=by
  have h4:(32:eC)<fQ 8:=by
   have:=Real.sum_le_exp_of_nonneg (by norm_num:(0:eC)<=8) 5
   simp[Finset.sum_range_succ,Nat.factorial] at this; linarith
  exact (kc (by linarith[gv 8 ((2*K+8)^2)]:-T<=-8)).trans
   (by rw[Real.exp_neg,mT]; exact inv_anti₀ (by norm_num) h4.le)
 have p:=dh kj (by norm_num:(1/2:eC)<=1) n;let raw:eC->eC:=fun x=>bz 0 (1/2) ε x*x⁻¹.sqrt
 have v:∀x,(x<=ε\/1/2-ε<=x)->raw x=0:=fun x e=>by
  dsimp only[raw]; rw[p.2.2.2 x (e.imp (fun h=>by linarith) id),ka]
 have q:gs raw:=⟨contDiff_iff_contDiffAt.mpr fun x=>by
  by_cases e:x∈Ioo (ε/2) (1/2-ε/2)
  · have R:0<x:=lq (i0 n) e.1;exact (p.1.1.of_le (jA oj)).contDiffAt.mul
     ((contDiffAt_id.inv R.ne').sqrt (eQ R).ne')
  · refine (contDiffAt_const (c:=(0:eC))).congr_of_eventuallyEq ?_
    rcases not_and_or.mp (show ¬(ε/2<x/\x<1/2-ε/2) from e) with h1 | h2
    · filter_upwards[Iio_mem_nhds (show x<ε by linarith[kD h1,n])] with y hy using v y (Or.inl
       hy.le)
    · filter_upwards[Ioi_mem_nhds (show 1/2-ε<x by linarith[kD h2,n])] with y hy using v y (Or.inr
       hy.le),
  v 0 (Or.inl n.le),v 1 (Or.inr (by linarith))⟩
 have o:∀a b:eC,0<a->a<=b->∫ x in a..b,x⁻¹=log (b/a):=fun a b J Q=>by
  have hd:∀x∈uIcc a b,fB log x⁻¹ x:=fun x e =>
   Real.hasDerivAt_log (gj J (Set.uIcc_of_le Q ▸ e).1).ne'
  have hc:ff (fun x:eC=>x⁻¹) (uIcc a b) :=
   continuousOn_id.inv₀ fun x e=>(gj J (Set.uIcc_of_le Q ▸ e).1).ne'
  rw[gS hd hc.intervalIntegrable, Real.log_div (gj J Q).ne' J.ne']
 have h0:‖fW raw‖<=√T:=by
  rw[<-jP (gG _),aR (aa q.1.continuous.continuousOn)];refine ir ?_
  have W:ff (fun x:eC=>x⁻¹) (Icc ε 1) := continuousOn_id.inv₀ fun x e=>(gj n e.1).ne'
  have h6:Integrable ((Ioc ε 1).indicator fun x:eC=>x⁻¹) e5 := ((ng jm).mpr
    (W.integrableOn_Icc.mono_set lT)).mono_measure lW
  refine (j9 (aa q.1.continuous.continuousOn).integrable_sq h6
   ((gq f5).mono fun x e => ?_)).trans ?_
  · by_cases hxe:ε<x
    · have Y:x∈Ioc ε 1:=⟨hxe,e.2.le⟩;rw[kZ Y]; dsimp only[raw];rw[la,hH (eR e.1.le)]
      exact gu (eR e.1.le) (pow_le_one₀ (p.2.1 x).1 (p.2.1 x).2)
    · dsimp only; rw[v x (Or.inl (kD hxe)),n3 mJ];exact Set.indicator_apply_nonneg fun _=>eR e.1.le
  · rw[iG jm,jx jm];have h7:∫ x in Ioc ε 1∩eF,x⁻¹<=∫ x in Ioc ε 1,x⁻¹ :=
     setIntegral_mono_set (W.integrableOn_Icc.mono_set lT) ((gq jm).mono fun x e=>eR (lq n e.1).le)
      (eM fun _ e=>e.1)
    refine h7.trans ?_
    rw[<-gr (by linarith),o ε 1 n (by linarith), mT,Real.log_inv]; dsimp only[ε]; rw[ou,neg_neg]
 let c:eC:=(√T)⁻¹;let G:TestVectorField:=⟨1,fun _ _=>1,fun _ x=>c*raw x,
  fun _=>⟨0,fun _=>1,Fin.elim0,⟨iX,⟨1,fun _=>by norm_num⟩,
   ⟨0,fun _=>by simp⟩⟩,fun _=>rfl⟩,
  fun _=>⟨iX.mul q.1,by simp[q.2.1],by simp[q.2.2]⟩⟩
 have w:=hM G fun z=>by
  simp only[TestVectorField.eval,G,oG,my];rw[<-fW,ay c (aa q.1.continuous.continuousOn),kE,
   fZ,gF (eQ (eS E))]
  exact (inv_mul_le_one₀ (eS E)).mpr h0
 rw[(b5 X G).2] at w;have Z:∫ a,(√(2*π*(a*(1-a))))⁻¹ * (∫ z,G.evalAt z a∂aP a)∂e5 = (√T*√(2*π))⁻¹ *
   ∫ a,(a*(1-a))⁻¹.sqrt*raw a∂e5:=by
  rw[<-gh]; refine gb ((gq f5).mono fun a J => ?_)
  have:=aB.1 a;simp only[G,TestVectorField.evalAt,oG,iH, kp,i2,gC,c];rw[i3 jc.le,nk,nw,nw]; ring
 rw[Z] at w;have u1:T-4<=∫ a,(a*(1-a))⁻¹.sqrt*raw a∂e5:=by
  have U:Integrable (fun a=>(a*(1-a))⁻¹.sqrt*raw a) e5:=by
   have h8:ff (fun a=>(a*(1-a))⁻¹.sqrt*raw a) (Icc ε (1/2-ε)) :=
    ((j4.mul (gd.sub j4)).inv₀ fun a J =>
     (g5 (gj n J.1) (show 0<1-a by linarith[J.2,O])).ne').sqrt.mul
     q.1.continuous.continuousOn
   obtain⟨B,hB⟩:=iJ.exists_bound_of_continuousOn h8;refine au (((fP.mul (fM.sub
    fP)).inv.sqrt).mul q.1.continuous.measurable).aestronglyMeasurable (max B 0)
    ((gq f5).mono fun a J => ?_)
   by_cases hm:a∈Icc ε (1/2-ε)
   · exact (fZ _ ▸ hB a hm).trans (gv _ _)
   · rcases not_and_or.mp hm with h1 | h2
     · simp[v a (Or.inl (le_of_not_ge h1))]
     · simp[v a (Or.inr (le_of_not_ge h2))]
  have N:Ioc (2*ε) (1/4)⊆eF:=fun x e=>⟨by linarith[e.1,n],by linarith[e.2]⟩
  have h1:∫ x in (2*ε)..(1/4),x⁻¹<=∫ a,(a*(1-a))⁻¹.sqrt*raw a∂e5:=by
   rw[gr (by linarith), <-ji N,<-jx jm, <-iG jm]
   refine j9 (U.mono' ((measurable_inv).indicator jm).aestronglyMeasurable
    ((gq f5).mono fun x e => ?_)) U
    ((gq f5).mono fun x e => ?_)
   · by_cases hm:x∈Ioc (2*ε) (1/4)
     · rw[fZ,kZ hm,gF (eQ (N hm).1)]
       dsimp only[raw]; rw[p.2.2.1 x ⟨by linarith[hm.1],by linarith[hm.2]⟩,iH]
       nth_rw 1 [<-kN (eR e.1.le)];exact f4 (ir (inv_anti₀ (g5 e.1 (eN e.2))
         (f9 e.1.le (by linarith[e.1])))) (eP _)
     · rw[l5 hm,norm_zero];exact gk (eP _) (gk (p.2.1 x).1 (eP _))
   · by_cases hm:x∈Ioc (2*ε) (1/4)
     · rw[kZ hm]; dsimp only[raw];rw[p.2.2.1 x ⟨by linarith[hm.1],by linarith[hm.2]⟩,iH]
       nth_rw 1 [<-kN (eR e.1.le)];exact f4 (ir (inv_anti₀ (g5 e.1 (eN e.2))
         (f9 e.1.le (by linarith[e.1])))) (eP _)
     · rw[l5 hm];exact gk (eP _) (gk (p.2.1 x).1 (eP _))
  refine gO ?_ h1
  rw[o (2*ε) (1/4) (by positivity) (by linarith),
   show (1/4:eC)/(2*ε)=(8:eC)⁻¹*fQ T by dsimp only[ε]; rw[kf,nw,fQ,Real.exp_neg,inv_inv]; ring,
   Real.log_mul (by norm_num) (i4 T).ne',Real.log_inv,ou]
  have u2:log 8<=4:=by
   have:(8:eC)<=fQ 4:=by
    have:=Real.sum_le_exp_of_nonneg (by norm_num:(0:eC)<=4) 4
    simp[Finset.sum_range_succ,Nat.factorial] at this; linarith
   exact (nI (by norm_num) this).trans_eq (ou 4)
  linarith
 have u3:2*K+8<=√T:=by
  rw[<-jP (by dsimp only[K]; positivity:(0:ℝ)<=2*K+8)]
  exact ir (gB _ _)
 have h1:(T-4)<=√T*(√(2*π)*max M 0):=by
  have hp:0<√T*√(2*π):=by positivity
  have:=(inv_mul_le_iff₀ hp).mp (w.trans (gv M 0));linarith
 have u0:T=√T*√T:=(kN E.le).symm
 have u4:√(2*π)*max M 0<K:=by dsimp only[K]; linarith[Real.sqrt_pos.mpr jc]
 have u5:0<=K:=by dsimp only[K]; positivity
 nlinarith[eS E]
private lemma cw {q : eC} (J : 1 < q) : Summable (fun k:ℕ=>((k+1:ℕ):eC)^(-q)):=by
 refine summable_of_sum_range_le (fun k=>by positivity) (c:=1+(q-1)⁻¹) fun N => ?_
 rcases N with _ | M
 · simp only[Finset.range_zero,Finset.sum_empty];exact add_nonneg zero_le_one (eR (eN J).le)
 have b:∀k:ℕ,((k+2:ℕ):eC)^(-q) <= (q-1)⁻¹*(((k+1:ℕ):eC)^(1-q)-((k+2:ℕ):eC)^(1-q)):=fun k=>by
  have v:∫ t in ((k+1:ℕ):eC)..((k+2:ℕ):eC),t^(-q) =
   (q-1)⁻¹*(((k+1:ℕ):eC)^(1-q)-((k+2:ℕ):eC)^(1-q)):=by
   have K:∀t∈uIcc ((k+1:ℕ):eC) ((k+2:ℕ):eC), fB (fun u:eC=>(1-q)⁻¹*u^(1-q)) (t^(-q)) t:=fun t ht=>by
    rw[lO (by exact_mod_cast mL (k+1))] at ht;have E:0<t:=gj (by positivity) ht.1
    refine ((Real.hasDerivAt_rpow_const (p:=1-q) (Or.inl E.ne')).const_mul (1-q)⁻¹).congr_deriv ?_
    have e:(1:eC)-q≠0:=by linarith
    rw[show (1:eC)-q-1 = -q by ring,inv_mul_cancel_left₀ e]
   rw[gS K (ContinuousOn.intervalIntegrable (by
     rw[lO (by exact_mod_cast mL (k+1))];exact ContinuousOn.rpow_const j4 fun t ht =>
      Or.inl (gj (by positivity) ht.1).ne'))]
   have e:(1:eC)-q≠0:=by linarith
   have hne':q-1≠0:=by linarith
   field_simp[e,hne']; ring
  rw[<-v];have w:((k+1:ℕ):eC)<=((k+2:ℕ):eC):=by exact_mod_cast mL (k+1)
  have O:((k+2:ℕ):eC)^(-q) = ∫ _ in ((k+1:ℕ):eC)..((k+2:ℕ):eC),((k+2:ℕ):eC)^(-q):=by
   rw[i1,gC]; push_cast; ring
  rw[O]; exact jf w (iT (μ:=volume)) (ContinuousOn.intervalIntegrable_of_Icc w
    (ContinuousOn.rpow_const j4 fun t ht =>
     Or.inl (gj (by positivity) ht.1).ne'))
   fun t ht=>by
    rw[lZ (gj (by positivity) ht.1).le, lZ (by positivity)]
    exact inv_anti₀ (lI (gj (by positivity) ht.1) q)
     (Real.rpow_le_rpow (gj (by positivity) ht.1).le ht.2 (by linarith))
 have o:∑ k∈e8 M, (((k+1:ℕ):eC)^(1-q)-((k+2:ℕ):eC)^(1-q)) = 1-((M+1:ℕ):eC)^(1-q):=by
  induction M with
  | zero=>simp
  | succ n ih=>rw[g6,ih]; ring
 rw[Finset.sum_range_succ'];simp only[Nat.zero_add,ow,Real.one_rpow,add_comm _ (1:ℝ)]
 refine ns ((gR fun k _=>b k).trans ?_) 1
 rw[<-gN,o];exact f9 (eR (by linarith)) (sub_le_self 1 (by positivity))
private lemma cc : (∀j k:ℕ,eY (fW (f3 j)) (fW (f3 k)) = if j=k then 1 else 0) /\
 (∀(l:eC->eC),gs l->∀a∈eE, HasSum (fun k:ℕ=>eY (fW (f3 k)) (fW l) * f3 k a) (l a)):=by
 have w:∀k,fk (f3 k):=fun k=>by unfold f3 dirichletEigenfun; fun_prop
 have o:∀m:ℕ,1<=m->∫ x in (0:eC)..1,cos ((m:eC)*π*x)=0 := fun m hm=>by
   have q4:(m:eC)*π≠0:=mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
   have hd:∀x∈uIcc (0:eC) 1, fB (fun t=>((m:eC)*π)⁻¹*sin ((m:eC)*π*t))
     (cos ((m:eC)*π*x)) x:=fun x _ =>
    (((n1 _).comp x (((hasDerivAt_id' x).const_mul _).congr_deriv
     (jE _))).const_mul _).congr_deriv (by field_simp[q4])
   rw[gS hd (fz (by fun_prop) _ _)];simp[Real.sin_nat_mul_pi]
 have Q:∀j k:ℕ,eY (fW (f3 j)) (fW (f3 k))=if j=k then 1 else 0:=fun j k=>by
  rw[aq (aa (w j).continuousOn) (aa (w k).continuousOn),e5,<-gZ, <-gr zero_le_one]
  have u5:(fun x=>f3 j x*f3 k x)=fun x =>
   cos ((((j+1:ℕ):eC)-((k+1:ℕ):eC))*π*x) -
   cos (((j+k+2:ℕ):eC)*π*x):=funext fun x=>by
   unfold f3 dirichletEigenfun;have w5:=Real.two_mul_sin_mul_sin (((j+1:ℕ):eC)*π*x)
    (((k+1:ℕ):eC)*π*x)
   have q1:√2*√2=2:=kN ks
   calc √2*sin (((j+1:ℕ):eC)*π*x) *
         (√2*sin (((k+1:ℕ):eC)*π*x))
     _ = 2*sin (((j+1:ℕ):eC)*π*x) *
        sin (((k+1:ℕ):eC)*π*x):=by
        linear_combination sin (((j+1:ℕ):eC)*π*x) *
         sin (((k+1:ℕ):eC)*π*x)*q1
     _ = _:=by rw[w5]; congr 1<;>congr 1<;>push_cast<;>ring
  simp_rw[u5];rw[jZ (fz (by fun_prop) _ _) (fz (by fun_prop) _ _),o (j+k+2) (by omega), jr]
  by_cases hjk:j=k
  · subst hjk; simp
  · rw[l4 hjk];rcases ke hjk with hlt | hgt
    · have:(fun x=>cos ((((j+1:ℕ):eC)-((k+1:ℕ):eC))*π*x)) =
       fun x=>cos (((k-j:ℕ):eC)*π*x):=funext fun x=>by
       rw[<-Real.cos_neg]; congr 1; rw[mV hlt.le]; push_cast; ring
      rw[this]; exact o (k-j) (by omega)
    · have:(fun x=>cos ((((j+1:ℕ):eC)-((k+1:ℕ):eC))*π*x)) =
       fun x=>cos (((j-k:ℕ):eC)*π*x):=funext fun x=>by
       congr 1; rw[mV hgt.le]; push_cast; ring
      rw[this]; exact o (j-k) (by omega)
 refine⟨Q,fun l hl a ha => ?_⟩
 let q:ℕ->eC:=fun k=>eY (fW (f3 k)) (fW l)
 let dk:ℕ->eC:=fun k =>
  eY (fW (f3 k)) (fW (iteratedDeriv 2 l))
 have p6:fk (iteratedDeriv 2 l):=hl.1.continuous_iteratedDeriv 2 kj
 have v4:fk (deriv l):=hl.1.continuous_deriv (by norm_num)
 have h7:∀k,q k = -((((k+1:ℕ):eC)*π)^2)⁻¹*dk k:=fun k=>by
  set p:eC:=((k+1:ℕ):eC)*π;have Z:p≠0:=by dsimp only[p]; positivity
  have Y:=ib (a:=0) (b:=1) (u:=l) (u':=deriv l) (v:=fun x=>-p⁻¹*√2*cos (p*x)) (v':=f3 k)
   (fun x _=>(hl.1.differentiable (by norm_num) x).hasDerivAt)
   (fun x _=>((((Real.hasDerivAt_cos (p*x)).comp x (((hasDerivAt_id' x).const_mul p)
    |>.congr_deriv (jE p))).const_mul (-p⁻¹*√2)).congr_deriv
    (by unfold f3 dirichletEigenfun; dsimp only[p] at Z ⊢; field_simp[Z])))
   (v4.intervalIntegrable 0 1) ((w k).intervalIntegrable 0 1)
  simp only[hl.2.1,hl.2.2,ka,ko,mx] at Y;have u4:f3 k 0=0:=by simp[dirichletEigenfun]
  have u3:f3 k 1=0:=by unfold f3 dirichletEigenfun; rw[mul_one,
   n0,jh]
  have u7:q k=∫ x in (0:eC)..1,l x*f3 k x:=by
   rw[show q k = _ from aq (aa (w k).continuousOn) (aa hl.1.continuous.continuousOn),e5,
    <-gZ,<-gr zero_le_one]
   exact gM fun x _=>iy _ _
  have u6:dk k=∫ x in (0:eC)..1,f3 k x*iteratedDeriv 2 l x:=by
   rw[show dk k = _ from aq (aa (w k).continuousOn) (aa p6.continuousOn),e5,<-gZ, <-gr zero_le_one]
  have h1':q k=p⁻¹*∫ x in (0:eC)..1,√2*cos (p*x)*deriv l x:=by
   rw[u7,Y,<-li,<-hO];exact gM fun x _=>by ring
  have X:=ib (a:=0) (b:=1) (u:=deriv l) (u':=iteratedDeriv 2 l) (v:=fun x=>p⁻¹*f3 k x)
   (v':=fun x=>√2*cos (p*x))
   (fun x _=>by
    have hd:=((hl.1.differentiable_iteratedDeriv 1 (by norm_num)) x).hasDerivAt
    rw[iteratedDeriv_succ,iteratedDeriv_one]; simpa[iteratedDeriv_one] using hd)
   (fun x _=>by
    have q7:(fun y=>p⁻¹*f3 k y) = fun y=>(p⁻¹*√2)*sin (p*y):=by
     ext y; unfold f3 dirichletEigenfun; dsimp only[p]; ring
    rw[q7];exact ((((n1 (p*x)).comp x (((hasDerivAt_id' x).const_mul p)
     |>.congr_deriv (jE p))).const_mul (p⁻¹*√2)).congr_deriv
     (by dsimp only[p] at Z ⊢; field_simp[Z])))
   (p6.intervalIntegrable 0 1) (fz (by fun_prop) 0 1)
  simp only[u4,u3,jh,ko,mx] at X;have h3':∫ x in (0:eC)..1,√2*cos (p*x)*deriv l x = -p⁻¹*dk k:=by
   rw[show (∫ x in (0:eC)..1,√2*cos (p*x)*deriv l x) =
    ∫ x in (0:eC)..1,deriv l x*(√2*cos (p*x)) from
    gM fun x _=>iy _ _,X,u6,
    <-li,<-hO]
   exact gM fun x _=>by ring
  rw[h1',h3']; field_simp[Z]
 have e:Summable (fun k:ℕ=>|q k| * √2):=by
  have h2:Summable (fun k:ℕ=>((k+1:ℕ):eC)^(-2:ℤ)) :=
   (cw one_lt_two).congr fun k=>by rw[lZ (jl (k+1)),Real.rpow_two,zpow_neg]; simp[sq]
  refine Summable.of_nonneg_of_le (fun _=>by positivity) (fun k => ?_)
   (h2.mul_left (π⁻¹^2*‖fW (iteratedDeriv 2 l)‖*2))
  have v3:‖fW (f3 k)‖=1:=by
   have:=Q k k; rw[jN rfl,eY,ju] at this;exact (jP (gG _)).symm.trans (by simp[this])
  have q9:|dk k|<=‖fW (iteratedDeriv 2 l)‖ := (iD _ _).trans_eq (by rw[v3,iH])
  rw[h7 k,gK,lw,gF (by positivity),la,nw, zpow_neg,zpow_two];have:√2<=2:=by nlinarith[hH ks,eP 2]
  calc   (((k+1:ℕ):eC)^2)⁻¹*(π^2)⁻¹ * |dk k| * √2
    _ <= (((k+1:ℕ):eC)^2)⁻¹*(π^2)⁻¹*‖fW (iteratedDeriv 2 l)‖*2 :=
       g8 (f2 q9 (by positivity)) this
        (eP _) (by positivity)
    _ = _:=by rw[inv_pow]; ring
 have u0:∀k x,‖q k*f3 k x‖<=|q k| * √2:=fun k x=>by
  unfold f3 dirichletEigenfun; rw[Real.norm_eq_abs,abs_mul,abs_mul, gF (eS two_pos),ip]
  exact f2 (f9 (eP _) (kd _)) (go _)
 have J:∀x,Summable (fun k=>q k*f3 k x):=fun x =>
  Summable.of_norm_bounded e fun k=>u0 k x
 let S:eC->eC:=fun x=>∑' k,q k*f3 k x
 have u1:fk S:=continuous_tsum (fun k=>fN.mul (w k)) e u0
 suffices heq:S a=l a by rw[<-heq]; exact (J a).hasSum
 have E:∀k:ℕ,eY (fW (f3 k)) (fW (l-S))=0:=by
  intro k;have u8:Tendsto (fun N=>fW (fun x=>∑ j∈e8 N, q j*f3 j x)) fi (fE (fW S)):=by
   refine Metric.tendsto_atTop.mpr fun ε v0 => ?_
   have ht:Tendsto (fun N=>(∑' j,|q j| * √2) - ∑ j∈e8 N,|q j| * √2) fi (fE 0):=by
    simpa using (gA (x:=∑' j,|q j| * √2)).sub e.hasSum.tendsto_sum_nat
   obtain⟨p4,u9⟩:=(ht.eventually (k9 v0)).exists_forall_of_atTop;refine⟨p4,fun N hN => ?_⟩
   have p5:MemLp (fun x=>∑ j∈e8 N,q j*f3 j x) 2 e5:=aa (by fun_prop)
   rw[jg,<-aM p5 (aa u1.continuousOn)];refine (aA (p5.sub (aa u1.continuousOn))
    (tsum_nonneg fun m:ℕ=>gk (go (q (m+N))) (eP 2))
    fun x _ => ?_).trans_lt (by
     simpa only[<-e.sum_add_tsum_nat_add N,add_sub_cancel_left] using u9 N hN)
   have x0:=(J x).sum_add_tsum_nat_add N;have p9:|∑' m,q (m+N)*f3 (m+N) x| <=
    ∑' m,|q (m+N)| * √2:=by
    have h1:=e.comp_injective (l3 N)
    have h2:=Summable.of_nonneg_of_le (fun _=>gG _) (fun m=>u0 (m+N) x) h1
    exact (fZ _ ▸ ny h2).trans (h2.tsum_le_tsum (fun m=>u0 (m+N) x) h1)
   have q2:(∑ j∈e8 N,q j*f3 j x)-S x = -(∑' m,q (m+N)*f3 (m+N) x):=by dsimp only[S]; linarith
   dsimp only[Pi.sub_apply]; rw[q2,lw];exact p9
  have w0:eY (fW (f3 k)) (fW S)=q k:=by
   refine ie (((fN.inner fO).tendsto _).comp u8)
    (tendsto_atTop_of_eventually_const (i₀:=k+1) fun N hN => ?_)
   have v9:∀s:Finset ℕ,eY (fW (f3 k)) (fW fun x=>∑ j∈s,q j*f3 j x) =
    ∑ j∈s,q j*if k=j then 1 else 0:=fun s=>by
    induction s using kw with
    | empty=>simp[bj]
    | @insert j s hj ih =>
     simp_rw[lE hj];have q0:fk (fun x=>∑ i∈s,q i*f3 i x) := kY s fun i _=>fN.mul (w i)
     rw[bv (f:=fun x=>q j*f3 j x) (g:=fun x=>∑ i∈s,q i*f3 i x) (aa (fN.mul (w j)).continuousOn)
      (aa q0.continuousOn),eY,inner_add_right,
      ay _ (aa (w j).continuousOn),mz,
      <-eY,Q k j,<-eY,ih]
   dsimp only[Function.comp_def,id_eq];rw[<-eY,v9,jR k (fun j _ hj=>by simp[Ne.symm hj])
    (fun hk=>False.elim (hk (eW hN))),jN rfl,jE]
  rw[show fW (l-S)=fW l-fW S from aM (aa hl.1.continuous.continuousOn)
    (aa u1.continuousOn),eY,inner_sub_right];dsimp only[eY] at w0;rw[w0];exact ko _
 let g:eC->eC:=fun x=>l x-S x
 have h8:fk g:=hl.1.continuous.sub u1;have O:∀m:ℕ,∫ x in (0:eC)..1,g x*sin ((m:eC)*π*x)=0:=by
  intro m; rcases m with _ | k
  · simp
  · have h:eY (fW (f3 k)) (fW g)=0:=E k;rw[aq (aa (w k).continuousOn) (aa h8.continuousOn),e5,<-gZ,
     <-gr zero_le_one] at h
    have:∫ x in (0:eC)..1,f3 k x*g x = √2*∫ x in (0:eC)..1,g x*sin (((k+1:ℕ):eC)*π*x):=by
     rw[<-hO];exact gM fun x _=>by simp only[dirichletEigenfun,g]; ring
    rw[this] at h;exact (mul_eq_zero.mp h).resolve_left (eS two_pos).ne'
 have R:∀n m:ℕ, ∫ x in (0:eC)..1,g x*(sin ((m:eC)*π*x) * (cos (π*x))^n)=0:=by
  intro n; induction n with
  | zero=>intro m; simpa using O m
  | succ n ih =>
   intro m;rcases m with _ | k
   · simp
   · have u2:∀x:eC,g x*(sin (((k+1:ℕ):eC)*π*x) * (cos (π*x))^(n+1)) =
      (1/2)*(g x*(sin (((k+2:ℕ):eC)*π*x) * (cos (π*x))^n)) +
      (1/2)*(g x*(sin ((k:eC)*π*x) * (cos (π*x))^n)):=fun x=>by
      have hs:=Real.two_mul_sin_mul_cos (((k+1:ℕ):eC)*π*x) (π*x)
      have h1:((k+1:ℕ):eC)*π*x-π*x=(k:eC)*π*x:=by push_cast; ring
      have h2:((k+1:ℕ):eC)*π*x+π*x = ((k+2:ℕ):eC)*π*x:=by push_cast; ring
      rw[h1,h2] at hs;rw[lp]; linear_combination (1/2)*g x*(cos (π*x))^n*hs
     simp_rw[u2];rw[intervalIntegral.integral_add ((fz (by fun_prop) 0 1)) ((fz (by fun_prop) 0 1)),
      hO,hO,
      ih (k+2),ih k]; simp
 have v5:∫ x in (0:eC)..1,(g x)^2*sin (π*x)=0:=by
  refine ni ?_ (intervalIntegral.integral_nonneg zero_le_one fun x K =>
   gk (iQ _) (lX (gk io.le K.1) (f9 io.le K.2)))
  refine le_of_forall_pos_le_add fun ε v0 => ?_
  rw[lU];obtain⟨Cg,w3⟩:=iJ.exists_bound_of_continuousOn (s:=eE) h8.continuousOn;let T:=max Cg 0+1
  let gc:eC->eC:=fun u=>g (arccos u/π)
  have p0:fk gc:=h8.comp (Real.continuous_arccos.div_const _)
  have w4:0<T:=by dsimp only[T]; positivity
  obtain⟨P,hP⟩:=exists_polynomial_near_of_continuousOn (-1) 1 gc p0.continuousOn (ε/T) (lv v0 w4)
  let pn:eC->eC:=fun u=>P.eval u
  have p8:fk pn:=P.continuous
  have W:∀u∈Icc (-1:eC) 1,|gc u-pn u|<=ε/T:=fun u hu=>by rw[nD]; exact (hP u hu).le
  have w1:∫ x in (0:eC)..1,g x*sin (π*x) * pn (cos (π*x))=0:=by
   have q8:(fun x=>g x*sin (π*x)*pn (cos (π*x))) = fun x=>∑ i∈e8 (P.natDegree+1),
     P.coeff i*(g x*(sin ((1:eC)*π*x) * (cos (π*x))^i)):=funext fun x=>by
    dsimp only[pn]; rw[Polynomial.eval_eq_sum_range,gN];exact ga rfl fun i _=>by rw[iH]; ring
   rw[q8,intervalIntegral.integral_finsetSum fun i _ =>
    fz (by fun_prop) 0 1]
   refine jT fun i _ => ?_
   have v4:∫ x in (0:eC)..1, g x*(sin ((1:eC)*π*x)*(cos (π*x))^i)=0:=by simpa only[ow] using R i 1
   rw[hO,v4,jh]
  have U:∫ x in (0:eC)..1,(g x)^2*sin (π*x) = ∫ x in (0:eC)..1,g x*sin (π*x) *
    (g x-pn (cos (π*x))):=by
   have p1:(∫ x in (0:eC)..1,(g x)^2*sin (π*x)) = (∫ x in (0:eC)..1,(g x)^2*sin (π*x)) -
     ∫ x in (0:eC)..1,g x*sin (π*x)*pn (cos (π*x)):=by
    rw[w1,jr]
   rw[p1,<-jZ (fz (by fun_prop) _ _) (fz (by fun_prop) _ _)];exact gM fun x _=>by ring
  rw[U];refine (jf zero_le_one (fz (by fun_prop) _ _) iT
   fun x K => ?_).trans_eq (by rw[i1,gC]; ring)
  have h6:cos (π*x)∈Icc (-1:eC) 1:=Real.cos_mem_Icc _;have p3:gc (cos (π*x))=g x:=by
   dsimp only[gc];rw[Real.arccos_cos (gk io.le K.1)
    (f9 io.le K.2),mul_div_cancel_left₀ _ Real.pi_ne_zero]
  have q3:|g x-pn (cos (π*x))|<=ε/T := p3 ▸ W (cos (π*x)) h6
  have q5:|g x|<=T:=by linarith[fZ (g x) ▸ w3 x K,gv Cg 0]
  have v2:0<=sin (π*x)/\sin (π*x)<=1 := ⟨lX (gk io.le K.1) (f9 io.le K.2),Real.sin_le_one _⟩
  refine (jX _).trans ?_
  rw[gK,gK,f6 v2.1]
  calc |g x| * sin (π*x) * |g x-pn (cos (π*x))|
    _ <= T*1*(ε/T):=g8 (g8 q5 v2.2 v2.1 (by dsimp[T]; positivity))
       q3 (go _) (by dsimp[T]; positivity)
    _ = ε:=by field_simp[(show (0:eC)<T by dsimp[T]; positivity).ne']
 have q6:g a=0:=by
  rcases jG ha.1 with rfl | ha0; · simp[g,S,hl.2.1,dirichletEigenfun]
  rcases jG ha.2 with rfl | ha1
  · have p2:∀k:ℕ,f3 k 1=0:=fun k=>by
     unfold f3 dirichletEigenfun; rw[mul_one,Real.sin_nat_mul_pi,mul_zero]
    simp[g,S,hl.2.2,p2]
  by_contra v3
  have v8:0<(g a)^2*sin (π*a):=g5 (sq_pos_of_ne_zero v3) (lo (g5 io ha0) (kz io ha1))
  have:=(intervalIntegral.integral_pos_iff_support_of_nonneg_ae' (a:=(0:eC)) (b:=1)
   (μ:=volume) (f:=fun x=>(g x)^2*sin (π*x))
   ((gq measurableSet_uIoc).mono fun x K=>by
    rw[Set.uIoc_of_le zero_le_one] at K;exact gk (iQ _) (lX (gk io.le K.1.le) (f9 io.le K.2)))
   (fz (by fun_prop) 0 1)).mpr ⟨jW,by
           obtain⟨δ,v1,hb⟩:=Metric.isOpen_iff.mp
            (isOpen_lt fN ((h8.pow 2).mul (Real.continuous_sin.comp (fN.mul fO)))) a v8
           have v7:Ioo (max 0 (a-δ)) (min 1 (a+δ)) ⊆
            Function.support (fun x=>(g x)^2*sin (π*x))∩Ioc 0 1 :=
            fun x K=>⟨(hb (by
             rw[Metric.mem_ball,gJ,mU];exact⟨by linarith[(gB 0 (a-δ)).trans_lt K.1],
                       by linarith[K.2.trans_le (ia 1 (a+δ))]⟩)).ne',
             gI (gv _ _) K.1,K.2.le.trans (iP _ _)⟩
           refine gj ?_ (j7 v7)
           rw[Real.volume_Ioo]; exact jk (eN (max_lt (lu jW (by linarith[ha0,v1]))
                                (lu (by linarith[ha1,v1]) (by linarith[v1]))))⟩
  linarith
 dsimp only[g] at q6; linarith
private lemma cj {s : eC} (hs : 1 / 2 < s) : ∃Cs:eC,0<=Cs/\∀(G:TestVectorField) (z:gf),
  Summable (fun k:ℕ=>(((k+1:ℕ):eC)*π)^(2*s) * (eY (fW (f3 k)) (G.eval z))^2) ->
  spectralSobolevNormSq s (G.eval z)<=1 ->
  ∀a∈eE,|G.evalAt z a|<=Cs:=by
 have n:Summable (fun k:ℕ=>(((k+1:ℕ):eC)*π)^(-(2*s))):=by
  have h1:Summable (fun k:ℕ=>((k+1:ℕ):eC)^(-(2*s))) := cw (by linarith)
  refine (h1.mul_right (π^(-(2*s)))).congr fun k => ?_
  rw[Real.mul_rpow (jl _) io.le]
 let Cs:eC:=√(2*∑' k:ℕ,(((k+1:ℕ):eC)*π)^(-(2*s)));refine⟨Cs,eP _,fun G z hGs hGle a ha => ?_⟩
 have p:HasSum (fun k:ℕ =>
  eY (fW (f3 k)) (G.eval z)*f3 k a)
  (G.evalAt z a):=by
  have b:HasSum (fun k:ℕ=>∑ i:Fin G.rank, G.coeff i z*(eY (fW (f3 k)) (fW (G.dir i)) *
    f3 k a)) (G.evalAt z a):=by
   unfold TestVectorField.evalAt;have o:∀S:Finset (Fin G.rank),HasSum (fun k:ℕ=>∑ i∈S,
    G.coeff i z*(eY (fW (f3 k)) (fW (G.dir i)) * f3 k a)) (∑ i∈S,G.coeff i z*G.dir i a):=fun S =>
    S.induction_on (by simp) fun i S v q=>by
     simp_rw[lE v];exact ((cc.2 (G.dir i) (G.dir_domain i) a ha).mul_left (G.coeff i z)).add q
   exact o Finset.univ
  refine b.congr_fun fun k => ?_
  unfold TestVectorField.eval;rw[eY,inner_sum,jp];exact ga rfl fun i _=>by rw[mz]; ring
 refine le_of_tendsto p.tendsto_sum_nat.abs (eM fun N => ?_)
 have e:∀k:ℕ,0<((k+1:ℕ):eC)*π:=fun k=>by positivity
 calc |∑ k∈e8 N,
       eY (fW (f3 k)) (G.eval z)*f3 k a|
   _ <= ∑ k∈e8 N,
      |eY (fW (f3 k)) (G.eval z)*f3 k a| :=
      iO _ _
   _ = ∑ k∈e8 N,
      ((((k+1:ℕ):eC)*π)^(-s) * |f3 k a|) *
      ((((k+1:ℕ):eC)*π)^s *
       |eY (fW (f3 k)) (G.eval z)|):=by
      refine ga rfl fun k _ => ?_
      rw[gK,show (((k+1:ℕ):eC)*π)^(-s) * |f3 k a| *
       ((((k+1:ℕ):eC)*π)^s *
        |eY (fW (f3 k)) (G.eval z)|) =
       ((((k+1:ℕ):eC)*π)^(-s)*(((k+1:ℕ):eC)*π)^s) *
        (|eY (fW (f3 k)) (G.eval z)| * |f3 k a|)
       by ring,<-lc (e k),neg_add_cancel,Real.rpow_zero,iH]
   _<=√(∑ k∈e8 N,
      ((((k+1:ℕ):eC)*π)^(-s) * |f3 k a|)^2) *
      √(∑ k∈e8 N,
       ((((k+1:ℕ):eC)*π)^s *
        |eY (fW (f3 k)) (G.eval z)|)^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
   _<=Cs*1:=by
      refine g8 ?_ ?_ (eP _) (eP _)
      · refine ir ((gR fun k _ => ?_).trans
         ((n.mul_left 2).sum_le_tsum (e8 N) fun k _=>by positivity))
         |>.trans_eq (by dsimp only[Cs]; rw[tsum_mul_left])
        rw[la,sq_abs,<-lD _ 2,<-lA (e k).le,Nat.cast_ofNat,
         show -s*2 = -(2*s) by ring,
         iy]
        refine f4 ?_ (Real.rpow_nonneg (e k).le _)
        unfold f3 dirichletEigenfun
        rw[la,hH ks]
        exact f9 ks (Real.sin_sq_le_one _)
      · rw[<-Real.sqrt_one]
        refine ir (gO ?_ hGle)
        refine (gR fun k _=>kP ?_).trans
         (hGs.sum_le_tsum (e8 N) fun k _=>by positivity)
        rw[la,sq_abs,<-lD _ 2,<-lA (e k).le,Nat.cast_ofNat,
         show s*2=2*s by ring]
   _ = Cs:=jE Cs
private lemma ej {μ : fI gf} (E : iL μ) {s : eC} (hs : 1 / 2 < s) :
 InBVSobolev μ s rhoOccupation:=by
 obtain⟨Cs,N,w⟩:=cj hs;refine⟨Cs*∫ a,(√(2*π*(a*(1-a))))⁻¹∂e5,fun G hG => ?_⟩
 rw[(b5 E G).2,iy Cs,<-iF];have n:=aB;have J:∀a∈eF,
  (√(2*π*(a*(1-a))))⁻¹*(∫ z,G.evalAt z a∂(aP a)) <= (√(2*π*(a*(1-a))))⁻¹*Cs:=fun a q=>by
  have:=n.1 a;refine f2 ((jX _).trans ?_) (by positivity)
  refine (gQ.trans (gH (eM fun _=>go _) (f7 Cs) (eM fun z=>w G z (hG z).1 (hG z).2 a (fY q))))
   |>.trans_eq (by simp)
 have p:fb (fun a=>(√(2*π*(a*(1-a))))⁻¹ * (∫ z,G.evalAt z a∂(aP a))) e5:=by
  have v:fe (fun a:eC=>∫ z,G.evalAt z a∂(aP a)):=by
   unfold TestVectorField.evalAt;have:(fun a:eC=>∫ z,∑ i:Fin G.rank,G.coeff i z*G.dir i a∂(aP a)) =
    fun a=>∑ i:Fin G.rank,G.dir i a*∫ z,G.coeff i z∂(aP a):=by
    ext a;have O:∀i:Fin G.rank,fb (fun z=>G.coeff i z*G.dir i a) (aP a) := fun i=>by
      have:=n.1 a;have o:=ao (G.coeff_fcb1 i);obtain⟨e,b⟩:=o.2.2.1
      exact ((f7 e).mono' o.1.continuous.aestronglyMeasurable (eM fun z=>b z)).mul_const _
    rw[iZ _ fun i _=>O i];exact ga rfl fun i _=>by rw[iF,iy]
   rw[this];refine hJ _ fun i _ => ?_
   have o:=ao (G.coeff_fcb1 i);obtain⟨e,b⟩:=o.2.2.1;have K:fe (fun a=>∫ z,G.coeff i z∂(aP a)) :=
    bY n.1 n.2.1 o.1.continuous.measurable (gB e 0) fun z=>(b z).trans (gv _ _)
   exact (G.dir_domain i).1.continuous.measurable.mul K
  refine (bM.mul_const Cs).mono' (((ContinuousOn.inv₀ (by fun_prop) fun a q =>
                             (eS (g5 jc (g5 q.1 (eN q.2)))).ne')
                             |>.aestronglyMeasurable f5).mul v.aestronglyMeasurable) ?_
  filter_upwards[gq f5] with a q
  have:=n.1 a;rw[fZ,gK,f6 (by positivity)];refine f2 ?_ (by positivity)
  exact (gQ.trans (gH (eM fun _=>go _) (f7 Cs) (eM fun z=>w G z (hG z).1 (hG z).2 a (fY q))))
   |>.trans_eq (by simp)
 refine j9 p (bM.mul_const Cs) ?_
 filter_upwards[gq f5] with a q using J a q
private lemma dc {μ : fI gf} (u2 : iL μ) {a : eC} (ha : a ∈ eF) {s : eC} (v7 : s ≤ 1 / 2) (M : eC) :
 ∃G:TestVectorField,(s=0->∀z,‖G.eval z‖<=1) /\ (∀z,Summable (fun j:ℕ=>(((j+1:ℕ):eC)*π)^(2*s) *
   (eY (fW (f3 j)) (G.eval z))^2) /\
   spectralSobolevNormSq s (G.eval z)<=1) /\
  M<∫ z,G.divAdj z*kX a z ∂μ:=by
 have u8:=aB;let e:ℕ->eC:=fun k=>((k+1:ℕ):eC)*π
 have u0:∀k,0<e k:=fun k=>by dsimp only[e]; positivity
 let S:ℕ->eC:=fun N=>∑ k∈e8 N,(e k)^(-(2*s))*(f3 k a) ^ 2
 have Q:0<sin (π*a):=lo (g5 io ha.1) (kz io ha.2);let U:ℕ->eC:=fun m=>∑ k∈e8 m,
  cos (2*((k+1:ℕ):eC)*π*a)
 have K:∀m:ℕ,|U m|<=(sin (π*a))⁻¹:=fun m=>by
  have X:2*sin (π*a)*U m = sin ((2*(m:eC)+1)*π*a)-sin (π*a):=by
   induction m with
   | zero=>simp[U]
   | succ n ih =>
    dsimp only[U] at ih ⊢;rw[g6,n8,ih,Nat.cast_succ];have u5:2*sin (π*a) *
     cos (2*((n+1:ℕ):eC)*π*a) =
     sin ((2*((n:eC)+1)+1)*π*a) - sin ((2*(n:eC)+1)*π*a):=by
     have:=Real.sin_sub_sin ((2*((n:eC)+1)+1)*π*a) ((2*(n:eC)+1)*π*a)
     rw[show ((2*((n:eC)+1)+1)*π*a-(2*(n:eC)+1)*π*a)/2 = π*a by ring,
      show ((2*((n:eC)+1)+1)*π*a+(2*(n:eC)+1)*π*a)/2 = 2*((n:eC)+1)*π*a by ring] at this
     rw[show ((n+1:ℕ):eC)=(n:eC)+1 by push_cast; ring]
     linear_combination -this
    rw[show ((n+1:ℕ):eC)=(n:eC)+1 by push_cast; ring] at u5; linarith
  rw[<-mT,le_div_iff₀ Q];have Z:|2*sin (π*a)*U m|<=2:=by
   have v6:=kd ((2*(m:eC)+1)*π*a);have v5:=kd (π*a);rw[X]; exact (abs_sub _ _).trans (by linarith)
  rw[gK,gF (by positivity)] at Z; linarith
 have R:∀N:ℕ,|∑ k∈e8 N, cos (2*((k+1:ℕ):eC)*π*a)/((k+1:ℕ):eC)| <= (sin (π*a))⁻¹:=by
  intro N;rcases N with _ | m; · simp[inv_nonneg.mpr Q.le]
  have v4:∑ k∈e8 (m+1), cos (2*((k+1:ℕ):eC)*π*a)/((k+1:ℕ):eC) = U (m+1)*((m+1:ℕ):eC)⁻¹+∑ k∈e8 m,
    U (k+1)*(((k+1:ℕ):eC)⁻¹-((k+2:ℕ):eC)⁻¹):=by
   induction m with
   | zero=>simp[U,div_eq_mul_inv]
   | succ n ih =>
    rw[g6,ih,g6];have:cos (2*((n+1+1:ℕ):eC)*π*a) = U (n+2)-U (n+1):=by dsimp only[U]; rw[g6]; ring
    rw[this,kf]; ring
  rw[v4];have p:∀r:ℕ,((r+1:ℕ):eC)⁻¹ + ∑ k∈e8 r,(((k+1:ℕ):eC)⁻¹-((k+2:ℕ):eC)⁻¹)=1:=fun r=>by
   induction r with
   | zero=>simp
   | succ n ih=>rw[g6,<-ih]; push_cast; ring
  have p:=p m
  calc |U (m+1)*((m+1:ℕ):eC)⁻¹+∑ k∈e8 m,
        U (k+1)*(((k+1:ℕ):eC)⁻¹-((k+2:ℕ):eC)⁻¹)|
    _ <= |U (m+1)| * ((m+1:ℕ):eC)⁻¹+∑ k∈e8 m,
       |U (k+1)| * (((k+1:ℕ):eC)⁻¹-((k+2:ℕ):eC)⁻¹):=by
       refine (jQ _ _).trans (kh ?_ ?_)
       · exact kP (by
          rw[gK,f6 (a:=((m+1:ℕ):eC)⁻¹)
           (eR (jl (m+1)))])
       · refine (iO _ _).trans (gR fun k _ =>
          kP ?_)
         rw[gK,f6 (iw
          (inv_anti₀ (by positivity) (by exact_mod_cast mL (k+1))))]
    _<=(sin (π*a))⁻¹*(((m+1:ℕ):eC)⁻¹ +
       ∑ k∈e8 m,(((k+1:ℕ):eC)⁻¹-((k+2:ℕ):eC)⁻¹)):=by
       rw[n8,gN]
       refine kh (f4 (K _) (by positivity))
        (gR fun k _=>f4 (K _)
         (iw (inv_anti₀ (by positivity)
                             (by exact_mod_cast mL (k+1)))))
    _ = (sin (π*a))⁻¹:=by rw[p,jE]
 have T:∀N:ℕ,π⁻¹*((∑ k∈e8 N,((k+1:ℕ):eC)⁻¹) - (sin (π*a))⁻¹)<=S N:=fun N=>by
  have h1:∑ k∈e8 N,π⁻¹*(f3 k a)^2 / ((k+1:ℕ):eC)<=S N:=gR fun k _=>by
   have Y:1<=e k:=by
    dsimp only[e];have:(1:eC)<=((k+1:ℕ):eC):=by exact_mod_cast Nat.succ_pos k
    nlinarith[m9]
   have u7:(e k)⁻¹<=(e k)^(-(2*s)):=by
    rw[<-Real.rpow_neg_one];exact Real.rpow_le_rpow_of_exponent_le Y (by linarith)
   rw[show π⁻¹*(f3 k a)^2/((k+1:ℕ):eC) = (e k)⁻¹*(f3 k a)^2 by dsimp only[e]; field_simp]
   exact f4 u7 (iQ _)
  refine gO ?_ h1
  have h2:∑ k∈e8 N,π⁻¹*(f3 k a)^2 / ((k+1:ℕ):eC)=π⁻¹*((∑ k∈e8 N,((k+1:ℕ):eC)⁻¹) - ∑ k∈e8 N,
    cos (2*((k+1:ℕ):eC)*π*a)/((k+1:ℕ):eC)):=by
   rw[<-hT,gN];refine ga rfl fun k _ => ?_
   have u3:(f3 k a)^2 = 1-cos (2*((k+1:ℕ):eC)*π*a):=by
    unfold f3 dirichletEigenfun;rw[la,hH ks, show 2*((k+1:ℕ):eC)*π*a =
      2*(((k+1:ℕ):eC)*π*a) by ring,Real.cos_two_mul,Real.sin_sq]; ring
   rw[u3]; ring
  rw[h2]; exact f2 (by linarith[(kR (R N)).2])
   (eR io.le)
 have w:∀N:ℕ,log ((N:eC)+1) <= ∑ k∈e8 N,((k+1:ℕ):eC)⁻¹:=fun N=>by
  induction N with
  | zero=>simp
  | succ n ih =>
   rw[g6];have h:=mY (show (0:eC)<((n:eC)+2)/((n:eC)+1) by positivity)
   rw[Real.log_div (by positivity) (by positivity),
    show ((n:eC)+2)/((n:eC)+1)-1=(((n+1:ℕ):eC))⁻¹ by push_cast; field_simp; ring] at h
   have hc:((n+1:ℕ):eC)+1=(n:eC)+2:=by push_cast; ring
   rw[hc]; linarith
 let o:eC:=(max M 0*√(2*π*(a*(1-a)))+1)^2;obtain⟨N,v9⟩:=kl (fQ (π*o+(sin (π*a))⁻¹))
 have hN:π*o+(sin (π*a))⁻¹ < ∑ k∈e8 N,((k+1:ℕ):eC)⁻¹ := gj (by
   rw[<-ou (π*o+(sin (π*a))⁻¹)];exact Real.log_lt_log (i4 _) (by linarith)) (w N)
 have q:o<S N:=gj (by
  rw[<-mul_lt_mul_iff_right₀ io,<-ip,mul_inv_cancel₀ Real.pi_ne_zero, iH]; linarith) (T N)
 have b:0<S N:=gj (by dsimp only[o]; positivity) q.le
 let l:eC->eC:=fun x=>(√(S N))⁻¹ * ∑ k∈e8 N,(e k)^(-(2*s))*f3 k a*f3 k x
 have v0:gs l:=by
  refine⟨by dsimp only[l,f3,dirichletEigenfun]; fun_prop,?_,?_⟩
  · simp[l,dirichletEigenfun]
  · simp only[l,dirichletEigenfun,jE];refine mul_eq_zero_of_right _ (jT fun k _ => ?_)
    rw[n0 (k+1),jh,jh]
 have v3:kr (fun _:gf=>(1:eC)) := ⟨0,fun _=>1,Fin.elim0,⟨iX,⟨1,fun _=>by norm_num⟩,
   ⟨0,fun _=>by simp⟩⟩,fun _=>rfl⟩
 let G:TestVectorField:=⟨1,fun _ _=>1,fun _=>l,fun _=>v3,fun _=>v0⟩
 have v:∀z:gf,G.eval z=fW l:=fun z=>by simp[TestVectorField.eval,G]
 have h8:fW l=(√(S N))⁻¹•∑ k∈e8 N, ((e k)^(-(2*s))*f3 k a)•fW (f3 k):=by
  have v2:∀m,fW (fun x=>∑ k∈e8 m, (e k)^(-(2*s))*f3 k a*f3 k x) = ∑ k∈e8 m,((e k)^(-(2*s))*f3 k a) •
    fW (f3 k):=fun m=>by
   induction m with
   | zero=>simpa using bj
   | succ n ih =>
    simp_rw[g6];rw[bv (aa (by unfold f3 dirichletEigenfun; fun_prop))
     (aa (by unfold f3 dirichletEigenfun; fun_prop)),ih,
     ay _ (aa (by unfold f3 dirichletEigenfun; fun_prop))]
  exact (ay _ (aa (by dsimp only[f3,dirichletEigenfun]; fun_prop))).trans (kF _ (v2 N))
 have J:∀j:ℕ,eY (fW (f3 j)) (fW l) = if j<N then (√(S N))⁻¹*(e j)^(-(2*s))*f3 j a else 0:=fun j=>by
  rw[h8,eY,mz,inner_sum];simp_rw[mz];have hcc:=cc.1 j;dsimp only[eY] at hcc;simp_rw[hcc]
  by_cases E:j<N
  · rw[jN E,jR j (fun k _ v1=>by simp[Ne.symm v1])
     (fun u9=>absurd (eW E) u9)]
    simp[mul_assoc]
  · rw[l4 E,jT fun k hk=>by rw[l4 (by have:=eV hk; omega),jh],jh]
 have O:∀z:gf,Summable (fun j:ℕ=>(e j)^(2*s) * (eY (fW (f3 j)) (G.eval z))^2) /\
  spectralSobolevNormSq s (G.eval z)<=1:=fun z=>by
  have W:∀j:ℕ,(e j)^(2*s) * (eY (fW (f3 j)) (G.eval z))^2 =
   if j<N then (S N)⁻¹*((e j)^(-(2*s))*(f3 j a)^2)
   else 0:=fun j=>by
   rw[v,J];by_cases E:j<N
   · rw[jN E,jN E,la,la,inv_pow,hH b.le, <-lD ((e j)^(-(2*s))) 2,
      <-lA (u0 j).le (-(2*s)),Nat.cast_two]
     have:(e j)^(2*s)*(e j)^(-(2*s)*2)=(e j)^(-(2*s)):=by rw[<-lc (u0 j)]; congr 1; ring
     calc (e j)^(2*s)*(((S N)⁻¹*(e j)^(-(2*s)*2)) *
           (f3 j a)^2)
       _ = (S N)⁻¹*(((e j)^(2*s)*(e j)^(-(2*s)*2)) *
          (f3 j a)^2):=by ring
       _ = (S N)⁻¹*((e j)^(-(2*s))*(f3 j a)^2):=by rw[this]
   · simp[E]
  have u4:Summable (fun j:ℕ=>(e j)^(2*s) * (eY (fW (f3 j)) (G.eval z))^2) :=
   summable_of_ne_finset_zero (s:=e8 N) fun j E=>by rw[W,if_neg (by simpa using E)]
  refine⟨u4,?_⟩
  unfold spectralSobolevNormSq;change ∑' j:ℕ,(e j)^(2*s) * (eY (fW (f3 j)) (G.eval z))^2<=1
  rw[tsum_eq_sum (s:=Finset.range N) fun j E=>by rw[W,if_neg (by simpa using E)],
   ga rfl fun j E=>by rw[W,jN (eV E)],
   <-gN,inv_mul_cancel₀ b.ne']
 have h0:s=0->∀z:gf,‖G.eval z‖<=1:=fun u6 z=>by
  refine (sq_le_one_iff₀ (gG _)).mp ?_
  rw[v,<-ju];nth_rw 1 [h8]; rw[k4,sum_inner];simp_rw[k4,starRingEnd_apply,star_trivial,J]
  rw[ga rfl fun i hi=>by rw[jN (eV hi)],
   show (√(S N))⁻¹*∑ i∈e8 N, (e i^(-(2*s))*f3 i a) * ((√(S N))⁻¹*e i^(-(2*s))*f3 i a) =
    (S N)⁻¹*S N by
     have hq:((√(S N))⁻¹)^2=(S N)⁻¹:=by rw[inv_pow,hH b.le]
     rw[<-hq,sq,gN,gN];exact ga rfl fun _ _=>by simp only[u6,jh,oy,Real.rpow_zero,iH]; ring,
   inv_mul_cancel₀ b.ne']
 refine⟨G,h0,O,?_⟩
 rw[(b5 u2 G).1 a ha];have h6:∀z:gf,G.evalAt z a=√(S N):=fun z=>by
  simp only[TestVectorField.evalAt,G,oG,iH,l];rw[show ∑ k∈e8 N,
   (e k)^(-(2*s))*f3 k a*f3 k a=S N from
   ga rfl fun k _=>by ring]
  nth_rw 2 [<-hH b.le];rw[sq,inv_mul_cancel_left₀ (eS b).ne']
 have:=u8.1 a;simp_rw[h6,kp,i2,my];have h7:0<√(2*π*(a*(1-a))) := eS (g5 jc (g5 ha.1 (eN ha.2)))
 have v8:max M 0*√(2*π*(a*(1-a)))+1<√(S N):=by
  have h1:=Real.sqrt_lt_sqrt (by dsimp only[o]; positivity) q
  rwa[jP (by positivity)] at h1
 rw[lt_inv_mul_iff₀' h7];exact gI (f4 (gv M 0) h7.le) (by linarith)
private lemma du {μ : fI gf} (b : iL μ) {a : eC} (v : a ∈ eF) {s : eC} (_hs0 : 0 ≤ s) :
 InBVSobolev μ s (kX a)<->1/2<s:=by
 have e:=aB;constructor
 · rintro⟨M,hM⟩; refine lt_of_not_ge fun n => ?_
   obtain⟨G,_,q,o⟩:=dc b v n M;exact (hM G q).not_gt o
 · intro E;obtain⟨Cs,w,p⟩:=cj E;refine⟨(√(2*π*(a*(1-a))))⁻¹*Cs,fun G hG => ?_⟩
   rw[(b5 b G).1 a v];have:=e.1 a;refine f2 ((jX _).trans ?_) (by positivity)
   exact (gQ.trans (gH (eM fun _=>go _) (f7 Cs) (eM fun z=>p G z (hG z).1 (hG z).2 a (fY v))))
    |>.trans_eq (by simp)

/-- Non-membership in `BV(L^2(0, 1), L^2(0, 1))` and sharp fractional Dirichlet-Sobolev threshold
`s = 1 / 2` (`arXiv:2606.11951`, Remark 5.28): for any Brownian bridge law `μ` on `L^2(0, 1)`, the
occupation density `ρ` does not belong to `BV(L^2(0, 1), L^2(0, 1))` whereas `ρ ∈ BV(L^2, H^{-s})`
for every `s > 1 / 2`, and for every `a ∈ (0, 1)` one has `ρ^a ∉ BV(L^2(0, 1), L^2(0, 1))` and,
for every `s ≥ 0`, `ρ^a ∈ BV(L^2, H^{-s}) ↔ s > 1 / 2`. -/
theorem rho_not_in_BV_L2_L2_and_sobolev_threshold {μ : Measure L2Unit}
    (hμ : IsBrownianBridgeLaw μ) :
    ¬ InBVL2L2 μ rhoOccupation ∧
    (∀ s : ℝ, 1 / 2 < s → InBVSobolev μ s rhoOccupation) ∧
    (∀ a ∈ Ioo (0 : ℝ) 1, ¬ InBVL2L2 μ (rhoPoint a)) ∧
    (∀ a ∈ Ioo (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ s →
      (InBVSobolev μ s (rhoPoint a) ↔ 1 / 2 < s)) :=
 ⟨ee hμ,fun _ hs=>ej hμ hs, fun _ ha ⟨M,hM⟩ =>
   let ⟨G,hGl,_,hgt⟩:=dc hμ ha (by norm_num:(0:eC)<=1/2) M
   (hM G (hGl rfl)).not_gt hgt,
  fun _ ha _ hs=>du hμ ha hs⟩

end Arxiv260611951

end
