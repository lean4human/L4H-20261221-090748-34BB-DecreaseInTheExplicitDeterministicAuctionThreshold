import Target

open MeasureTheory Set Filter

theorem Auction.max_pow_deriv (n : ℕ) (hn : 2 ≤ n) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max 0 y)^n)
      ((n : ℝ) * (max 0 x)^(n - 1)) x := by
  have hn0 : n ≠ 0 := by omega
  have hnm : n - 1 ≠ 0 := by omega
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_left hx.le, zero_pow hnm, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_left hy.le, zero_pow hn0]
  · rw [max_self, zero_pow hnm, mul_zero, ← hasDerivWithinAt_univ]
    have left : HasDerivWithinAt (fun y : ℝ => (max 0 y)^n) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem
      · intro y hy
        simp [max_eq_left (mem_Iic.mp hy), zero_pow hn0]
      · exact mem_Iic.mpr (le_rfl : (0 : ℝ) ≤ 0)
    have right : HasDerivWithinAt (fun y : ℝ => (max 0 y)^n) 0 (Ici 0) 0 := by
      have hp := (hasDerivAt_id (0 : ℝ)).pow n
      simp only [id_eq, zero_pow hnm, mul_zero, zero_mul] at hp
      apply hp.hasDerivWithinAt.congr_of_mem
      · intro y hy
        simp [max_eq_right (mem_Ici.mp hy)]
      · exact mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)
    have eq : (Iic (0 : ℝ) ∪ Ici 0) = univ :=
      eq_univ_of_forall fun q => (le_total q 0).elim Or.inl Or.inr
    rw [← eq]
    exact left.union right
  · rw [max_eq_right hx.le]
    have hp : HasDerivAt (fun y : ℝ => y^n) ((n : ℝ) * x^(n-1)) x := by
      convert (hasDerivAt_id x).pow n using 1
      · rfl
      · simp
    apply hp.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [max_eq_right hy.le]

noncomputable def Auction.clippedStep (u : ℝ) : ℝ :=
  3 * (max 0 u)^2 - 2 * (max 0 u)^3 +
    3 * (max 0 (u - 1))^2 + 2 * (max 0 (u - 1))^3

theorem Auction.step_expr (x : ℝ) :
    (if x ≤ 449/1000 then 0 else if 451/1000 ≤ x then 1
      else smoothStepPolynomial (transitionParameter x)) =
      Auction.clippedStep (transitionParameter x) := by
  by_cases hl : x ≤ 449/1000
  · have hu : transitionParameter x ≤ 0 := by
      unfold transitionParameter
      linarith
    rw [ite_eq_left hl]
    simp [Auction.clippedStep, max_eq_left hu, max_eq_left (by linarith : transitionParameter x - 1 ≤ 0)]
  · rw [ite_eq_right hl]
    by_cases hr : 451/1000 ≤ x
    · have hu : 1 ≤ transitionParameter x := by
        unfold transitionParameter
        linarith
      rw [ite_eq_left hr]
      unfold Auction.clippedStep
      rw [max_eq_right (by linarith : 0 ≤ transitionParameter x),
        max_eq_right (by linarith : 0 ≤ transitionParameter x - 1)]
      ring
    · have hu : 0 ≤ transitionParameter x := by
        unfold transitionParameter
        linarith
      have hu1 : transitionParameter x - 1 ≤ 0 := by
        unfold transitionParameter
        linarith
      rw [ite_eq_right hr]
      simp [Auction.clippedStep, max_eq_right hu, max_eq_left hu1, smoothStepPolynomial]

theorem Auction.step_derivative (u : ℝ) :
    HasDerivAt Auction.clippedStep
      (6 * max 0 u - 6 * (max 0 u)^2 + 6 * max 0 (u-1) + 6 * (max 0 (u-1))^2) u := by
  have hsub := (hasDerivAt_id u).sub_const 1
  have h2 := Auction.max_pow_deriv 2 (by decide) u
  have h3 := Auction.max_pow_deriv 3 (by decide) u
  have h2s := (Auction.max_pow_deriv 2 (by decide) (u-1)).comp u hsub
  have h3s := (Auction.max_pow_deriv 3 (by decide) (u-1)).comp u hsub
  unfold Auction.clippedStep
  convert ((((h2.const_mul 3).sub (h3.const_mul 2)).add (h2s.const_mul 3)).add
    (h3s.const_mul 2)) using 1
  · rfl
  · norm_num
    ring

theorem Auction.transition_derivative (x : ℝ) :
    HasDerivAt transitionParameter 500 x := by
  unfold transitionParameter
  convert ((hasDerivAt_id x).sub_const (449/1000 : ℝ)).div_const (1/500) using 1
  · rfl
  · norm_num

theorem Auction.density_derivative (x : ℝ) :
    HasDerivAt auctionDensity
      ((500/20) / (411/400) *
        (6 * max 0 (transitionParameter x) - 6 * (max 0 (transitionParameter x))^2 +
          6 * max 0 (transitionParameter x-1) + 6 * (max 0 (transitionParameter x-1))^2)) x := by
  have h := (Auction.step_derivative (transitionParameter x)).comp x (Auction.transition_derivative x)
  convert ((h.div_const 20).const_add 1).div_const (411/400) using 1
  · ext y
    unfold auctionDensity
    rw [Auction.step_expr]
    rfl
  · ring

theorem Auction.primitive_derivative (u : ℝ) :
    HasDerivAt smoothStepPrimitive (Auction.clippedStep u) u := by
  have hsub := (hasDerivAt_id u).sub_const 1
  have h3 := Auction.max_pow_deriv 3 (by decide) u
  have h4 := Auction.max_pow_deriv 4 (by decide) u
  have h3s := (Auction.max_pow_deriv 3 (by decide) (u-1)).comp u hsub
  have h4s := (Auction.max_pow_deriv 4 (by decide) (u-1)).comp u hsub
  unfold smoothStepPrimitive Auction.clippedStep
  convert ((((h3.sub (h4.div_const 2)).add h3s).add (h4s.div_const 2))) using 1
  · rfl
  · norm_num
    ring

theorem Auction.auctionPrimitive_hasDerivAt (x : ℝ) :
    HasDerivAt auctionDensityPrimitive (auctionDensity x) x := by
  have h := (Auction.primitive_derivative (transitionParameter x)).comp x
    (Auction.transition_derivative x)
  unfold auctionDensityPrimitive auctionDensity
  rw [Auction.step_expr]
  convert ((hasDerivAt_id x).add (h.div_const 10000)).div_const (411/400) using 1
  · rfl
  · ring
