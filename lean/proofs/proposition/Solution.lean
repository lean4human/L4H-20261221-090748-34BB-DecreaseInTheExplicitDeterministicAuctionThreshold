import Target
import AuctionThreshold

open MeasureTheory Set

theorem Auction.premium_midpoint :
    auctionPremium 0 (9/20) = 675/41 := by
  unfold auctionPremium
  rw [(Auction.density_derivative (9/20)).deriv]
  norm_num [auctionDensity, transitionParameter, smoothStepPolynomial, max_def]

theorem Auction.large_threshold {s : ℝ} (h : IsExplicitAuctionThreshold 0 s) :
    18 < s := by
  obtain ⟨r, hr, hcut, p, hp, hmax, z, hz, hmaxz, t, ht, third, hthird, hprod, havg, hs⟩ := h
  have hrmid : (9/20 : ℝ) < r := by
    have hu := (Auction.cutoff_bounds (c:=0) le_rfl hr.1.le).2
    rw [hcut] at hu
    linarith
  have hmid := hmax (show (9/20 : ℝ) ∈ Icc 0 r from ⟨by norm_num, hrmid.le⟩)
  change auctionPremium 0 (9/20) ≤ auctionPremium 0 p at hmid
  rw [Auction.premium_midpoint] at hmid
  rw [hs]
  apply lt_of_lt_of_le _ (le_trans (le_max_left _ third) (le_max_right _ _))
  linarith

theorem Auction.small_threshold {s : ℝ} (h : IsExplicitAuctionThreshold (1/4) s) :
    s < 10 := by
  obtain ⟨r, hr, hcut, p, hp, hmax, z, hz, hmaxz, t, ht, third, hthird, hprod, havg, hs⟩ := h
  obtain ⟨hrlo, hrhi⟩ := Auction.cutoff_bounds (c:=1/4) (by norm_num) hr.1.le
  rw [hcut] at hrlo hrhi
  have rLarge : 1/8 < r := by linarith
  have rSmall : r < 449/1000 := by linarith
  have pSmall : p ≤ 449/1000 := hp.2.trans rSmall.le
  have hP : auctionPremium (1/4) p = 0 := by
    unfold auctionPremium
    rw [Auction.density_plateau_deriv pSmall, mul_zero, zero_div]
  have tLarge : 1/8 < t := by
    have hv := Auction.average_upper (1/4) ht.1
    rw [havg] at hv
    have hl := Auction.revenue_large (c:=1/4) (by norm_num) le_rfl
    have hm := hmaxz (by norm_num : (3/8 : ℝ) ∈ Icc 0 1)
    change auctionRevenue (1/4) (3/8) ≤ auctionRevenue (1/4) z at hm
    linarith
  have hGr : 1/10 < auctionCDF r := by
    have hh := (Auction.cdf_bounds hr.1.le).1
    linarith
  have hGt : 1/10 < auctionCDF t := by
    have hh := (Auction.cdf_bounds ht.1.le).1
    linarith
  have hR : 1 / auctionCDF r < 10 := by
    apply (div_lt_iff₀ (Auction.cdf_positive hr.1)).2
    linarith
  have hT : third < 10 := by
    by_contra! hh
    have hh' := mul_le_mul_of_nonneg_right hh (Auction.cdf_positive ht.1).le
    linarith
  rw [hs, hP]
  exact max_lt hR (max_lt (by norm_num) hT)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨fun x _ => Auction.density_positive x, Auction.density_mono.monotoneOn _,
    Auction.density_C1.contDiffOn, ?_, ?_, ?_, ?_⟩
  · rw [← Auction.cdf_integral, Auction.cdf_one]
  · exact Auction.threshold_exists (by norm_num) (by norm_num)
  · exact Auction.threshold_exists (by norm_num) le_rfl
  · intro s₀ s₁ h₀ h₁
    exact ⟨Auction.large_threshold h₀, Auction.small_threshold h₁⟩
