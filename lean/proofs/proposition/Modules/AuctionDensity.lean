import AuctionBase

open MeasureTheory Set

theorem Auction.transition_bounds {x : ℝ} (hl : 449/1000 < x) (hr : x < 451/1000) :
    0 ≤ transitionParameter x ∧ transitionParameter x ≤ 1 := by
  unfold transitionParameter
  constructor <;> linarith

theorem Auction.density_bounds (x : ℝ) :
    400/411 ≤ auctionDensity x ∧ auctionDensity x ≤ 420/411 := by
  unfold auctionDensity
  split_ifs with hl hr
  · norm_num
  · norm_num
  · have ⟨hu, hv⟩ := Auction.transition_bounds (lt_of_not_ge hl) (lt_of_not_ge hr)
    let u := transitionParameter x
    change 0 ≤ u at hu
    change u ≤ 1 at hv
    change 400/411 ≤ (1 + smoothStepPolynomial u / 20) / (411/400) ∧
      (1 + smoothStepPolynomial u / 20) / (411/400) ≤ 420/411
    have low : 0 ≤ smoothStepPolynomial u := by
      unfold smoothStepPolynomial
      nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 3 - 2*u by linarith)]
    have high : smoothStepPolynomial u ≤ 1 := by
      unfold smoothStepPolynomial
      nlinarith [mul_nonneg (sq_nonneg (1-u)) (show 0 ≤ 1+2*u by linarith)]
    constructor <;> linarith

theorem Auction.density_positive (x : ℝ) : 0 < auctionDensity x :=
  lt_of_lt_of_le (by norm_num) (Auction.density_bounds x).1

theorem Auction.density_deriv_nonneg (x : ℝ) : 0 ≤ deriv auctionDensity x := by
  rw [(Auction.density_derivative x).deriv]
  apply mul_nonneg (by norm_num)
  let u := transitionParameter x
  change 0 ≤ 6 * max 0 u - 6 * (max 0 u)^2 + 6 * max 0 (u-1) + 6 * (max 0 (u-1))^2
  by_cases hu : u ≤ 0
  · rw [max_eq_left hu, max_eq_left (by linarith : u-1 ≤ 0)]
    norm_num
  · rw [max_eq_right (le_of_lt (lt_of_not_ge hu))]
    by_cases hu1 : u ≤ 1
    · rw [max_eq_left (by linarith : u-1 ≤ 0)]
      nlinarith [mul_nonneg (le_of_lt (lt_of_not_ge hu)) (show 0 ≤ 1-u by linarith)]
    · rw [max_eq_right (by linarith : 0 ≤ u-1)]
      ring_nf
      exact le_rfl

theorem Auction.density_plateau_deriv {x : ℝ} (hx : x ≤ 449/1000) :
    deriv auctionDensity x = 0 := by
  rw [(Auction.density_derivative x).deriv]
  have hu : transitionParameter x ≤ 0 := by
    unfold transitionParameter
    linarith
  rw [max_eq_left hu, max_eq_left (by linarith : transitionParameter x - 1 ≤ 0)]
  norm_num

theorem Auction.density_C1 : ContDiff ℝ 1 auctionDensity := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (Auction.density_derivative x).differentiableAt, ?_⟩
  change Continuous (fun x => deriv auctionDensity x)
  simp_rw [(Auction.density_derivative _).deriv]
  unfold transitionParameter
  fun_prop

theorem Auction.density_mono : Monotone auctionDensity :=
  monotone_of_deriv_nonneg (fun x => (Auction.density_derivative x).differentiableAt)
    Auction.density_deriv_nonneg

theorem Auction.cdf_integral (t : ℝ) :
    auctionCDF t = ∫ x in (0:ℝ)..t, auctionDensity x := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => Auction.auctionPrimitive_hasDerivAt x)
    (Auction.density_C1.continuous.intervalIntegrable 0 t)

theorem Auction.cdf_continuous : Continuous auctionCDF :=
  continuous_iff_continuousAt.mpr fun x =>
    ((Auction.auctionPrimitive_hasDerivAt x).sub_const (auctionDensityPrimitive 0)).continuousAt

theorem Auction.cdf_zero : auctionCDF 0 = 0 := by
  unfold auctionCDF
  exact sub_self _

theorem Auction.cdf_one : auctionCDF 1 = 1 := by
  norm_num [auctionCDF, auctionDensityPrimitive, smoothStepPrimitive, transitionParameter, max_def]

theorem Auction.cdf_bounds {t : ℝ} (ht : 0 ≤ t) :
    (400/411) * t ≤ auctionCDF t ∧ auctionCDF t ≤ (420/411) * t := by
  rw [Auction.cdf_integral]
  have hi : IntervalIntegrable auctionDensity volume 0 t :=
    Auction.density_C1.continuous.intervalIntegrable 0 t
  constructor
  · have h := intervalIntegral.integral_mono_on (a:=0) (b:=t) (f:=fun _ => (400/411 : ℝ))
      ht (continuous_const.intervalIntegrable 0 t) hi (fun x _ => (Auction.density_bounds x).1)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc, mul_comm] using h
  · have h := intervalIntegral.integral_mono_on (a:=0) (b:=t) (g:=fun _ => (420/411 : ℝ))
      ht hi (continuous_const.intervalIntegrable 0 t) (fun x _ => (Auction.density_bounds x).2)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc, mul_comm] using h

theorem Auction.cdf_positive {t : ℝ} (ht : 0 < t) : 0 < auctionCDF t :=
  lt_of_lt_of_le (mul_pos (by norm_num) ht) (Auction.cdf_bounds ht.le).1

theorem Auction.cdf_le_one {t : ℝ} (ht : t ≤ 1) : auctionCDF t ≤ 1 := by
  rw [← Auction.cdf_one]
  apply (strictMono_of_deriv_pos (f:=auctionCDF) (fun x => ?_)).monotone ht
  unfold auctionCDF
  rw [((Auction.auctionPrimitive_hasDerivAt x).sub_const (auctionDensityPrimitive 0)).deriv]
  exact Auction.density_positive x
