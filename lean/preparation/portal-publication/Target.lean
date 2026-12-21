import Mathlib

open MeasureTheory Set

noncomputable def transitionParameter (x : ℝ) : ℝ := (x - 449/1000) / (1/500)

noncomputable def smoothStepPolynomial (u : ℝ) : ℝ := 3*u^2-2*u^3

noncomputable def auctionDensity (x : ℝ) : ℝ :=
  (1 + (if x ≤ 449/1000 then 0
    else if 451/1000 ≤ x then 1
    else smoothStepPolynomial (transitionParameter x))/20) / (411/400)

noncomputable def smoothStepPrimitive (u : ℝ) : ℝ :=
  (max 0 u)^3 - (max 0 u)^4/2 + (max 0 (u-1))^3 + (max 0 (u-1))^4/2

noncomputable def auctionDensityPrimitive (x : ℝ) : ℝ :=
  (x + smoothStepPrimitive (transitionParameter x)/10000)/(411/400)

noncomputable def auctionCDF (t : ℝ) : ℝ :=
  auctionDensityPrimitive t - auctionDensityPrimitive 0

noncomputable def cutoffExpression (c t : ℝ) : ℝ :=
  (c+t)*auctionDensity t + auctionCDF t

noncomputable def auctionPremium (c t : ℝ) : ℝ :=
  (c+t) * deriv auctionDensity t / auctionDensity t

noncomputable def auctionMoment (c t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..t, (c+x) * auctionDensity x

noncomputable def auctionRevenue (c t : ℝ) : ℝ :=
  (c+t)*(1-auctionCDF t)

def IsExplicitAuctionThreshold (c s : ℝ) : Prop :=
  ∃ r ∈ Ioo (0:ℝ) 1, cutoffExpression c r = 1 ∧
    ∃ p ∈ Icc 0 r, IsMaxOn (auctionPremium c) (Icc 0 r) p ∧
      ∃ z ∈ Icc (0:ℝ) 1, IsMaxOn (auctionRevenue c) (Icc 0 1) z ∧
        ∃ t ∈ Ioc (0:ℝ) 1, ∃ third ≥ 1, third * auctionCDF t = 1 ∧
          auctionMoment c t / auctionCDF t = auctionRevenue c z ∧
          s = max (1/auctionCDF r) (max (2+auctionPremium c p) third)

def wishpool_target_prop : Prop :=
  (∀ x ∈ Icc (0:ℝ) 1, 0 < auctionDensity x) ∧
  MonotoneOn auctionDensity (Icc (0:ℝ) 1) ∧
  ContDiffOn ℝ 1 auctionDensity (Icc (0:ℝ) 1) ∧
  (∫ x in (0:ℝ)..1, auctionDensity x) = 1 ∧
  (∃ s, IsExplicitAuctionThreshold 0 s) ∧
  (∃ s, IsExplicitAuctionThreshold (1/4) s) ∧
  (∀ s₀ s₁, IsExplicitAuctionThreshold 0 s₀ → IsExplicitAuctionThreshold (1/4) s₁ →
    18 < s₀ ∧ s₁ < 10)
