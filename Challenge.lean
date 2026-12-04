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
set_option maxSynthPendingDepth 3

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Real

namespace Arxiv260611951

noncomputable abbrev unitMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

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

def ofLp (z : Lp ℝ 2 unitMeasure) : L2Unit := z

def toLp (z : L2Unit) : Lp ℝ 2 unitMeasure := z

noncomputable def toL2Unit (f : ℝ → ℝ) : L2Unit :=
  @dite L2Unit (MemLp f 2 unitMeasure) (Classical.propDecidable _)
    (fun hf => ofLp (hf.toLp f)) (fun _ => 0)

def bridgeCov (s t : ℝ) : ℝ :=
  min s t - s * t

def IsBrownianBridgeProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (β : Ω → ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ ω, ContinuousOn (β ω) (Icc 0 1) ∧ β ω 0 = 0 ∧ β ω 1 = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Measurable (fun ω => β ω t)) ∧
    ∀ (m : ℕ) (c : Fin m → ℝ) (t : Fin m → ℝ), (∀ i, t i ∈ Icc (0 : ℝ) 1) →
      P.map (fun ω => ∑ i, c i * β ω (t i)) =
        gaussianReal 0 (∑ i, ∑ j, c i * c j * bridgeCov (t i) (t j)).toNNReal

def IsBrownianBridgeLaw (μ : Measure L2Unit) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (β : Ω → ℝ → ℝ),
    @IsBrownianBridgeProcess Ω mΩ P β ∧
    μ = @Measure.map Ω L2Unit mΩ instMeasurableSpaceL2Unit (fun ω => toL2Unit (β ω)) P

def IsReflectedBrownianBridgeLaw (μ : Measure L2Unit) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (β : Ω → ℝ → ℝ),
    @IsBrownianBridgeProcess Ω mΩ P β ∧
    μ = @Measure.map Ω L2Unit mΩ instMeasurableSpaceL2Unit
      (fun ω => toL2Unit (fun x => |β ω x|)) P

def IsIndepBrownianBridgeTuple (d : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Fin d → Ω → ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ r ω, ContinuousOn (B r ω) (Icc 0 1) ∧ B r ω 0 = 0 ∧ B r ω 1 = 0) ∧
    (∀ r, ∀ t ∈ Icc (0 : ℝ) 1, Measurable (fun ω => B r ω t)) ∧
    ∀ (m : ℕ) (c : Fin d → Fin m → ℝ) (t : Fin m → ℝ), (∀ i, t i ∈ Icc (0 : ℝ) 1) →
      P.map (fun ω => ∑ r, ∑ i, c r i * B r ω (t i)) =
        gaussianReal 0
          (∑ r, ∑ i, ∑ j, c r i * c r j * bridgeCov (t i) (t j)).toNNReal

noncomputable def radialPath {d : ℕ} {Ω : Type*} (B : Fin d → Ω → ℝ → ℝ) (ω : Ω) (x : ℝ) : ℝ :=
  Real.sqrt (∑ r : Fin d, (B r ω x) ^ 2)

def IsBesselBridgeLaw (d : ℕ) (μ : Measure L2Unit) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (B : Fin d → Ω → ℝ → ℝ),
    @IsIndepBrownianBridgeTuple d Ω mΩ P B ∧
    μ = @Measure.map Ω L2Unit mΩ instMeasurableSpaceL2Unit
      (fun ω => toL2Unit (radialPath B ω)) P

def IsC1Bounded (k : ℕ) (g : (Fin k → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧ (∃ C : ℝ, ∀ x, ‖fderiv ℝ g x‖ ≤ C)

def IsSmoothBounded (k : ℕ) (g : (Fin k → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C

def IsCylinderFCb1 (F : L2Unit → ℝ) : Prop :=
  ∃ (k : ℕ) (g : (Fin k → ℝ) → ℝ) (η : Fin k → L2Unit),
    IsC1Bounded k g ∧ ∀ z, F z = g (fun i => inner ℝ (η i) z)

def IsCylinderFCbSmooth (F : L2Unit → ℝ) : Prop :=
  ∃ (k : ℕ) (g : (Fin k → ℝ) → ℝ) (η : Fin k → L2Unit),
    IsSmoothBounded k g ∧ ∀ z, F z = g (fun i => inner ℝ (η i) z)

def IsCompactlySupportedC2 (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 h ∧ HasCompactSupport h ∧ tsupport h ⊆ Ioo 0 1

def IsCompactlySupportedSmooth (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧ tsupport h ⊆ Ioo 0 1

def IsDirichletDomainC2 (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 h ∧ h 0 = 0 ∧ h 1 = 0

noncomputable def ibpfBoundary (μ : Measure L2Unit) (h : ℝ → ℝ) (F : L2Unit → ℝ) : ℝ :=
  (∫ z, fderiv ℝ F z (toL2Unit h) ∂μ) +
    ∫ z, F z * inner ℝ (toL2Unit (iteratedDeriv 2 h)) z ∂μ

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

def HasSignedMeasureRep (μ : Measure L2Unit) (h : ℝ → ℝ) : Prop :=
  ∃ νPos νNeg : Measure L2Unit, IsFiniteMeasure νPos ∧ IsFiniteMeasure νNeg ∧
    ∀ F : L2Unit → ℝ, IsCylinderFCbSmooth F →
      ibpfBoundary μ h F = (∫ z, F z ∂νPos) - ∫ z, F z ∂νNeg

def HasFiniteSemivariation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : VectorMeasure L2Unit (StrongDual ℝ H)) : Prop :=
  ∀ u : H, ∃ νPos νNeg : Measure L2Unit, IsFiniteMeasure νPos ∧ IsFiniteMeasure νNeg ∧
    ∀ B : Set L2Unit, MeasurableSet B → V B u = νPos.real B - νNeg.real B

def HasHolderBoundL2 (α C : ℝ) (F : L2Unit → ℝ) : Prop :=
  (∀ z, |F z| ≤ C) ∧ ∀ z₁ z₂, |F z₁ - F z₂| ≤ C * ‖z₁ - z₂‖ ^ α

def HasC0Representative (z : L2Unit) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧ z = toL2Unit f

def c0SupBall (f : ℝ → ℝ) (r : ℝ) : Set L2Unit :=
  {z : L2Unit | ∃ g : ℝ → ℝ, HasC0Representative z g ∧ ∀ x ∈ Icc (0 : ℝ) 1, |g x - f x| < r}

def c0InteriorZeroSet : Set L2Unit :=
  {z : L2Unit | ∃ g : ℝ → ℝ, HasC0Representative z g ∧ ∃ a ∈ Ioo (0 : ℝ) 1, g a = 0}

noncomputable def stdBump (u : ℝ) : ℝ :=
  Real.smoothTransition (1 + u) * Real.smoothTransition (1 - u)

noncomputable def stdBumpMass : ℝ :=
  ∫ u : ℝ, stdBump u

noncomputable def mollifier (a δ x : ℝ) : ℝ :=
  if 0 < δ then (δ * stdBumpMass)⁻¹ * stdBump ((x - a) / δ) else 0

noncomputable def multipointProbe (S : Finset ℝ) (η δ : ℝ) (z : L2Unit) : ℝ :=
  ∏ a ∈ S, Real.smoothTransition (inner ℝ (toL2Unit (mollifier a δ)) z / η)

noncomputable def rhoPoint (a : ℝ) (z : L2Unit) : ℝ :=
  @dite ℝ (∃ f : ℝ → ℝ, HasC0Representative z f) (Classical.propDecidable _)
    (fun h => if 0 ≤ Classical.choose h a then 1 else 0) (fun _ => 0)

noncomputable def rhoOccupation (z : L2Unit) : ℝ :=
  @dite ℝ (∃ f : ℝ → ℝ, HasC0Representative z f) (Classical.propDecidable _)
    (fun h => (volume (Ioo (0 : ℝ) 1 ∩ {x : ℝ | 0 ≤ Classical.choose h x})).toReal)
    (fun _ => 0)

def IsCb1Functional (F : L2Unit → ℝ) : Prop :=
  Differentiable ℝ F ∧ Continuous (fderiv ℝ F) ∧
    (∃ C : ℝ, ∀ z, |F z| ≤ C) ∧ (∃ C : ℝ, ∀ z, ‖fderiv ℝ F z‖ ≤ C)

structure TestVectorField where
  rank : ℕ
  coeff : Fin rank → L2Unit → ℝ
  dir : Fin rank → ℝ → ℝ
  coeff_fcb1 : ∀ i, IsCylinderFCb1 (coeff i)
  dir_domain : ∀ i, IsDirichletDomainC2 (dir i)

noncomputable def TestVectorField.eval (G : TestVectorField) (z : L2Unit) : L2Unit :=
  ∑ i : Fin G.rank, G.coeff i z • toL2Unit (G.dir i)

noncomputable def TestVectorField.evalAt (G : TestVectorField) (z : L2Unit) (x : ℝ) : ℝ :=
  ∑ i : Fin G.rank, G.coeff i z * G.dir i x

noncomputable def TestVectorField.divAdj (G : TestVectorField) (z : L2Unit) : ℝ :=
  ∑ i : Fin G.rank,
    (-fderiv ℝ (G.coeff i) z (toL2Unit (G.dir i)) -
      G.coeff i z * inner ℝ (toL2Unit (iteratedDeriv 2 (G.dir i))) z)

noncomputable def dirichletEigenfun (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)

noncomputable def spectralSobolevNormSq (s : ℝ) (u : L2Unit) : ℝ :=
  ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * s) *
    (inner ℝ (toL2Unit (dirichletEigenfun k)) u) ^ 2

def InBVL2L2 (μ : Measure L2Unit) (f : L2Unit → ℝ) : Prop :=
  ∃ M : ℝ, ∀ G : TestVectorField, (∀ z, ‖G.eval z‖ ≤ 1) →
    ∫ z, G.divAdj z * f z ∂μ ≤ M

def InBVSobolev (μ : Measure L2Unit) (s : ℝ) (f : L2Unit → ℝ) : Prop :=
  ∃ M : ℝ, ∀ G : TestVectorField,
    (∀ z, Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * s) *
        (inner ℝ (toL2Unit (dirichletEigenfun k)) (G.eval z)) ^ 2) ∧
      spectralSobolevNormSq s (G.eval z) ≤ 1) →
    ∫ z, G.divAdj z * f z ∂μ ≤ M

noncomputable abbrev H01Submodule : Submodule ℝ L2Unit :=
  LinearMap.ker (innerSL ℝ (toL2Unit (fun _ => (1 : ℝ)))).toLinearMap

noncomputable abbrev H01Dirichlet : Type :=
  ↥H01Submodule

noncomputable def evalH01 (g : H01Dirichlet) (x : ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) x, (toLp g.1 : ℝ → ℝ) t ∂unitMeasure

open Real (log sin cos arccos smoothTransition toNNReal)
open ENNReal (ofReal)
open Complex (I)
open Metric (ball)
open Set (uIcc)
open Function (Injective)
open ContinuousLinearMap (inl inr apply proj)
noncomputable instance instENormedStrongDualH01 :
    ENormedAddCommMonoid (StrongDual ℝ H01Dirichlet) :=
  @NormedAddCommGroup.toENormedAddCommMonoid _ ContinuousLinearMap.toNormedAddCommGroup
instance instIsBoundedSMulStrongDualH01 : IsBoundedSMul ℝ (StrongDual ℝ H01Dirichlet) :=
  @NormedSpace.toIsBoundedSMul ℝ _ _ ContinuousLinearMap.toSeminormedAddCommGroup
    ContinuousLinearMap.toNormedSpace

theorem brownianBridgeLaw_exists_unique :
    ∃! μ : Measure L2Unit, IsBrownianBridgeLaw μ := by
  sorry

theorem reflectedBrownianBridgeLaw_exists_unique :
    ∃! μ : Measure L2Unit, IsReflectedBrownianBridgeLaw μ := by
  sorry

theorem besselBridgeLaw_exists_unique (d : ℕ) :
    (∃! μ : Measure L2Unit, IsBesselBridgeLaw d μ) ∧
      ∀ ν : Measure L2Unit, IsBesselBridgeLaw 1 ν ↔ IsReflectedBrownianBridgeLaw ν := by
  sorry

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
  sorry

theorem ibpfBoundary_two_sided_unbounded {μ : Measure L2Unit}
    (hμ : IsReflectedBrownianBridgeLaw μ) {h : ℝ → ℝ} (hh : IsDirichletDomainC2 h)
    (hne : ¬ EqOn h 0 (Icc 0 1)) (M : ℝ) :
    ∃ Fpos Fneg : L2Unit → ℝ,
      IsCylinderFCbSmooth Fpos ∧ IsCylinderFCbSmooth Fneg ∧
      (∀ z, 0 ≤ Fpos z ∧ Fpos z ≤ 1) ∧ (∀ z, 0 ≤ Fneg z ∧ Fneg z ≤ 1) ∧
      M < ibpfBoundary μ h Fpos ∧ ibpfBoundary μ h Fneg < -M := by
  sorry

theorem hasSignedMeasureRep_iff_eqOn_zero {μ : Measure L2Unit}
    (hμ : IsReflectedBrownianBridgeLaw μ) {h : ℝ → ℝ} (hh : IsDirichletDomainC2 h) :
    HasSignedMeasureRep μ h ↔ EqOn h 0 (Icc 0 1) := by
  sorry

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
  sorry

theorem arxiv_2606_11951_refutation :
    (∃! μ : Measure L2Unit, IsReflectedBrownianBridgeLaw μ) ∧
    (∀ μ : Measure L2Unit, IsReflectedBrownianBridgeLaw μ → ¬ HasBVVectorMeasureRep μ) ∧
    ¬ ∃ μ : Measure L2Unit, IsReflectedBrownianBridgeLaw μ ∧ HasBVVectorMeasureRep μ := by
  sorry

theorem brownianBridge_hasBVVectorMeasureRep {μ : Measure L2Unit}
    (hμ : IsBrownianBridgeLaw μ) :
    (∀ (h : ℝ → ℝ) (F : L2Unit → ℝ), IsDirichletDomainC2 h → IsCylinderFCb1 F →
      ibpfBoundary μ h F = 0) ∧
    HasBVVectorMeasureRep μ := by
  sorry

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
        M < |ibpfBoundary μ h F|) := by
  sorry

theorem besselBridge_dim2_no_vectorMeasure {μ : Measure L2Unit} (hμ : IsBesselBridgeLaw 2 μ) :
    (∀ h : ℝ → ℝ, IsDirichletDomainC2 h → ¬ EqOn h 0 (Icc 0 1) → ∀ M : ℝ,
      (∃ Fp : L2Unit → ℝ, IsCylinderFCbSmooth Fp ∧ (∀ z, 0 ≤ Fp z ∧ Fp z ≤ 1) ∧
        M < ibpfBoundary μ h Fp) ∧
      (∃ Fn : L2Unit → ℝ, IsCylinderFCbSmooth Fn ∧ (∀ z, 0 ≤ Fn z ∧ Fn z ≤ 1) ∧
        ibpfBoundary μ h Fn < -M)) ∧
    (∀ h : ℝ → ℝ, IsDirichletDomainC2 h → (HasSignedMeasureRep μ h ↔ EqOn h 0 (Icc 0 1))) ∧
    ¬ HasBVVectorMeasureRep μ := by
  sorry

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
  sorry

theorem rho_not_in_BV_L2_L2_and_sobolev_threshold {μ : Measure L2Unit}
    (hμ : IsBrownianBridgeLaw μ) :
    ¬ InBVL2L2 μ rhoOccupation ∧
    (∀ s : ℝ, 1 / 2 < s → InBVSobolev μ s rhoOccupation) ∧
    (∀ a ∈ Ioo (0 : ℝ) 1, ¬ InBVL2L2 μ (rhoPoint a)) ∧
    (∀ a ∈ Ioo (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ s →
      (InBVSobolev μ s (rhoPoint a) ↔ 1 / 2 < s)) := by
  sorry

end Arxiv260611951

end
