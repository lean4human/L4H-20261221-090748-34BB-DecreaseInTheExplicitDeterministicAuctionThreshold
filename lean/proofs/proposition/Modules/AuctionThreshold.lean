import AuctionDensity

open MeasureTheory Set

theorem Auction.cutoff_bounds {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    (400/411) * (c+2*t) ≤ cutoffExpression c t ∧
    cutoffExpression c t ≤ (420/411) * (c+2*t) := by
  obtain ⟨hgL, hgU⟩ := Auction.density_bounds t
  obtain ⟨hGL, hGU⟩ := Auction.cdf_bounds ht
  have h₁ := mul_le_mul_of_nonneg_left hgL (add_nonneg hc ht)
  have h₂ := mul_le_mul_of_nonneg_left hgU (add_nonneg hc ht)
  unfold cutoffExpression
  constructor <;> linarith

theorem Auction.cutoff_exists {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/4) :
    ∃ r ∈ Ioo (0 : ℝ) 1, cutoffExpression c r = 1 := by
  have hcont : Continuous (cutoffExpression c) :=
    ((continuous_const.add continuous_id).mul Auction.density_C1.continuous).add
      Auction.cdf_continuous
  have h₀ : cutoffExpression c 0 < 1 := by
    have h := (Auction.cutoff_bounds hc (show (0 : ℝ) ≤ 0 from le_rfl)).2
    linarith
  have h₁ : 1 < cutoffExpression c 1 := by
    unfold cutoffExpression
    rw [Auction.cdf_one]
    have h := mul_pos (show 0 < c + 1 by linarith) (Auction.density_positive 1)
    linarith
  obtain ⟨r, hr, eq⟩ :=
    intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hcont.continuousOn
      (show (1 : ℝ) ∈ Icc (cutoffExpression c 0) (cutoffExpression c 1) from ⟨h₀.le, h₁.le⟩)
  refine ⟨r, ⟨?_, ?_⟩, eq⟩
  · exact lt_of_le_of_ne hr.1 (by rintro rfl; linarith)
  · exact lt_of_le_of_ne hr.2 (by rintro rfl; linarith)

theorem Auction.premium_continuous (c : ℝ) : Continuous (auctionPremium c) :=
  ((continuous_const.add continuous_id).mul
    (contDiff_one_iff_deriv.mp Auction.density_C1).2).div
    Auction.density_C1.continuous (fun x => (Auction.density_positive x).ne')

theorem Auction.revenue_continuous (c : ℝ) : Continuous (auctionRevenue c) :=
  (continuous_const.add continuous_id).mul (continuous_const.sub Auction.cdf_continuous)

theorem Auction.moment_integrand_continuous (c : ℝ) :
    Continuous (fun x => (c+x)*auctionDensity x) :=
  (continuous_const.add continuous_id).mul Auction.density_C1.continuous

theorem Auction.moment_continuous (c : ℝ) : Continuous (auctionMoment c) :=
  intervalIntegral.continuous_primitive (μ:=volume)
    (fun a b => (Auction.moment_integrand_continuous c).intervalIntegrable a b) 0

theorem Auction.moment_upper (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    auctionMoment c t ≤ (c+t) * auctionCDF t := by
  rw [auctionMoment, Auction.cdf_integral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ht
    ((Auction.moment_integrand_continuous c).intervalIntegrable 0 t)
    ((continuous_const.mul Auction.density_C1.continuous).intervalIntegrable 0 t)
  intro x hx
  exact mul_le_mul_of_nonneg_right
    (show c+x ≤ c+t by linarith [hx.2]) (Auction.density_positive x).le

theorem Auction.moment_one_lower {c : ℝ} (hc : 0 ≤ c) :
    (c+1/2) * (400/411) ≤ auctionMoment c 1 := by
  have hcont : Continuous (fun x : ℝ => (c+x)*(400/411)) :=
    (continuous_const.add continuous_id).mul continuous_const
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=(0:ℝ)) (b:=1) (f:=fun x : ℝ => (c*x+x^2/2)*(400/411))
      (f':=fun x : ℝ => (c+x)*(400/411)) (fun x _ => by
        convert ((((hasDerivAt_id x).const_mul c).add
          (((hasDerivAt_id x).pow 2).div_const 2)).mul_const (400/411)) using 1
        · rfl
        · norm_num) (hcont.intervalIntegrable 0 1)
  have comparison : (∫ x in (0:ℝ)..1, (c+x)*(400/411)) ≤ auctionMoment c 1 := by
    unfold auctionMoment
    apply intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable 0 1)
      ((Auction.moment_integrand_continuous c).intervalIntegrable 0 1)
    intro x hx
    exact mul_le_mul_of_nonneg_left (Auction.density_bounds x).1 (add_nonneg hc hx.1)
  rw [hIntegral] at comparison
  linarith

theorem Auction.revenue_large {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/4) :
    c+1/8 < auctionRevenue c (3/8) := by
  have h := (Auction.cdf_bounds (show 0 ≤ (3/8 : ℝ) by norm_num)).2
  have hb := mul_le_mul_of_nonneg_left (sub_le_sub_left h 1)
    (show 0 ≤ c+3/8 by linarith)
  unfold auctionRevenue
  linarith

theorem Auction.revenue_upper {c z : ℝ} (hc : 0 ≤ c) (hz : z ∈ Icc (0:ℝ) 1) :
    auctionRevenue c z ≤ c+411/1600 := by
  have hG := (Auction.cdf_bounds hz.1).1
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hG 1) (add_nonneg hc hz.1)
  unfold auctionRevenue
  have hsq := sq_nonneg (z-411/800)
  have hcz := mul_nonneg hc hz.1
  nlinarith

theorem Auction.average_upper (c : ℝ) {t : ℝ} (ht : 0 < t) :
    auctionMoment c t / auctionCDF t ≤ c+t :=
  (div_le_iff₀ (Auction.cdf_positive ht)).2 (Auction.moment_upper c ht.le)

theorem Auction.threshold_exists {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/4) :
    ∃ s, IsExplicitAuctionThreshold c s := by
  obtain ⟨r, hr, hcut⟩ := Auction.cutoff_exists hc hc'
  obtain ⟨p, hp, hmaxp⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hr.1.le) (Auction.premium_continuous c).continuousOn
  obtain ⟨z, hz, hmaxz⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) (Auction.revenue_continuous c).continuousOn
  let avg := fun t => auctionMoment c t / auctionCDF t
  have hcont : ContinuousOn avg (Icc (1/8 : ℝ) 1) :=
    (Auction.moment_continuous c).continuousOn.div Auction.cdf_continuous.continuousOn
      (fun t ht => (Auction.cdf_positive (lt_of_lt_of_le (by norm_num) ht.1)).ne')
  have hL : avg (1/8) ≤ auctionRevenue c z := by
    have h₁ := Auction.average_upper c (show 0 < (1/8:ℝ) by norm_num)
    have h₂ := Auction.revenue_large hc hc'
    exact h₁.trans ((h₂.le).trans (hmaxz (by norm_num : (3/8:ℝ) ∈ Icc 0 1)))
  have hU : auctionRevenue c z ≤ avg 1 := by
    have h₁ := Auction.revenue_upper hc hz
    have h₂ := Auction.moment_one_lower hc
    change auctionRevenue c z ≤ auctionMoment c 1 / auctionCDF 1
    rw [Auction.cdf_one, div_one]
    linarith
  obtain ⟨t, ht, htavg⟩ := intermediate_value_Icc (by norm_num) hcont
    (show auctionRevenue c z ∈ Icc (avg (1/8)) (avg 1) from ⟨hL,hU⟩)
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hG := Auction.cdf_positive htpos
  refine ⟨max (1/auctionCDF r) (max (2+auctionPremium c p) (1/auctionCDF t)),
    r, hr, hcut, p, hp, hmaxp, z, hz, hmaxz, t, ⟨htpos,ht.2⟩, 1/auctionCDF t,
    ?_, ?_, htavg, rfl⟩
  · apply (le_div_iff₀ hG).2
    simpa only [one_mul] using Auction.cdf_le_one ht.2
  · exact div_mul_cancel₀ 1 hG.ne'
