import BrunSixteenTail
import BrunV44NineRungs
import V44Integrated117

open Set MeasureTheory Real Filter Topology

namespace TwinBrunSieve.MasterCoordinator

open Certificate77 Certificate91 Certificate114Brun
open private atStart logModel log_integrable finite_model_upper from BrunV44NineRungs
open private Gap extend_gap surplus surplus_step rung_of_gap from BrunV44NineRungs
open private correctedPrefix blocks_from_four saved_segments finish width from BrunSixteenTail
open private pointwise_le_model from BrunV44PrefixOnly
open private boundary_vanishes from BrunFourier91

set_option autoImplicit false
set_option maxHeartbeats 2000000

private noncomputable abbrev saving : ℝ :=
  (849/100)/270^2 + 15/(2*440^2) + 93/(20*600^2) + 81/(20*630^2) +
    17/(10*639^2) + 39/(20*900^2) + 27/(20*2048^2) + 1/(2*4096^2) + 11/(20*32768^2)

private theorem rung_surplus {b : ℝ} (hb : Real.exp 32768 ≤ b) :
    surplus (Real.exp 270) + saving - (1537/50)/(Real.log b)^2 ≤ surplus b := by
  have g270 : Gap 270 (53/5) (849/50) := fun _ hu => (model_density_gap hu).le
  have g440 : Gap 440 (227/20) (1599/50) := by
    convert extend_gap (by norm_num : (270:ℝ) ≤ 440) g270
      (fun _ hu => Certificate92.bootstrap_density_gap hu Certificate89.manuscript_constant_interval.1.le) using 1
    norm_num
  have g600 : Gap 600 (1181/100) (1032/25) := by
    convert extend_gap (by norm_num : (440:ℝ) ≤ 600) g440
      (fun _ hu => Certificate97.density_gap hu Certificate89.manuscript_constant_interval.1.le) using 1
    norm_num
  have g630 : Gap 630 (1221/100) (2469/50) := by
    convert extend_gap (by norm_num : (600:ℝ) ≤ 630) g600
      (fun _ hu => Certificate98.density_gap hu Certificate89.manuscript_constant_interval.1.le) using 1
    norm_num
  have g639 : Gap 639 (6189/500) (2639/50) := by
    convert extend_gap (by norm_num : (630:ℝ) ≤ 639) g630
      (fun _ hu => Certificate99.density_gap hu Certificate89.manuscript_constant_interval.1.le) using 1
    norm_num
  have g900 : Gap 900 (1257/100) (1417/25) := by
    convert extend_gap (by norm_num : (639:ℝ) ≤ 900) g639
      (fun _ hu => Certificate107.density_gap hu Certificate89.manuscript_constant_interval.1.le) using 1
    norm_num
  have g2048 : Gap 2048 (127/10) (2969/50) := by
    convert extend_gap (by norm_num : (900:ℝ) ≤ 2048) g900
      (fun _ hu => Certificate109.density_gap hu Certificate89.manuscript_constant_interval.1.le) using 1
    norm_num
  have g4096 : Gap 4096 (51/4) (3019/50) := by
    convert extend_gap (by norm_num : (2048:ℝ) ≤ 4096) g2048
      (fun _ hu => Certificate110.density_gap hu Certificate89.manuscript_constant_interval.1.le) using 1
    norm_num
  have g32768 : Gap 32768 (64/5) (1537/25) := by
    convert extend_gap (by norm_num : (900:ℝ) ≤ 32768) g900
      (fun _ hu => Certificate107.large_density_gap hu Certificate89.manuscript_constant_interval.1.le) using 1
    norm_num
  have h270 := surplus_step (b:=(Real.exp 440)) (by norm_num : (270:ℝ) ≤ 270) (Real.exp_le_exp.mpr (by norm_num : (270:ℝ) ≤ 440))
    (rung_of_gap g270 Certificate91.finite_fourier_pointwise)
  rw [Real.log_exp] at h270
  have h440 := surplus_step (b:=(Real.exp 600)) (by norm_num : (270:ℝ) ≤ 440) (Real.exp_le_exp.mpr (by norm_num : (440:ℝ) ≤ 600))
    (rung_of_gap g440 Certificate92.bootstrap_pointwise)
  rw [Real.log_exp] at h440
  have h600 := surplus_step (b:=(Real.exp 630)) (by norm_num : (270:ℝ) ≤ 600) (Real.exp_le_exp.mpr (by norm_num : (600:ℝ) ≤ 630))
    (rung_of_gap g600 Certificate97Brun.bootstrap_pointwise)
  rw [Real.log_exp] at h600
  have h630 := surplus_step (b:=(Real.exp 639)) (by norm_num : (270:ℝ) ≤ 630) (Real.exp_le_exp.mpr (by norm_num : (630:ℝ) ≤ 639))
    (rung_of_gap g630 Certificate98Brun.bootstrap_pointwise)
  rw [Real.log_exp] at h630
  have h639 := surplus_step (b:=(Real.exp 900)) (by norm_num : (270:ℝ) ≤ 639) (Real.exp_le_exp.mpr (by norm_num : (639:ℝ) ≤ 900))
    (rung_of_gap g639 Certificate100Brun.bootstrap_pointwise)
  rw [Real.log_exp] at h639
  have h900 := surplus_step (b:=(Real.exp 2048)) (by norm_num : (270:ℝ) ≤ 900) (Real.exp_le_exp.mpr (by norm_num : (900:ℝ) ≤ 2048))
    (rung_of_gap g900 Certificate107Brun.bootstrap_pointwise)
  rw [Real.log_exp] at h900
  have h2048 := surplus_step (b:=(Real.exp 4096)) (by norm_num : (270:ℝ) ≤ 2048) (Real.exp_le_exp.mpr (by norm_num : (2048:ℝ) ≤ 4096))
    (rung_of_gap g2048 Certificate109Brun.bootstrap_pointwise)
  rw [Real.log_exp] at h2048
  have h4096 := surplus_step (b:=(Real.exp 32768)) (by norm_num : (270:ℝ) ≤ 4096) (Real.exp_le_exp.mpr (by norm_num : (4096:ℝ) ≤ 32768))
    (rung_of_gap g4096 Certificate110Brun.bootstrap_pointwise)
  rw [Real.log_exp] at h4096
  have h32768 := surplus_step (b:=b) (by norm_num : (270:ℝ) ≤ 32768) hb
    (rung_of_gap g32768 Certificate104Brun.bootstrap_pointwise)
  unfold saving
  linarith only [h270,h440,h600,h630,h639,h900,h2048,h4096,h32768]

theorem sixteen_endpoint_before_nine_rungs :
    (16*10^18 : ℝ) < Real.exp 270 := by
  have h := Certificate90Fourier.finite_length_large (Real.exp_pos 270)
    (by rw [Real.log_exp]; norm_num)
  exact (show (16*10^18 : ℝ) < 10^40 by norm_num).trans_le h

theorem nine_rung_saving_lower : (1852443 : ℝ)/10^10 < saving := by
  norm_num [saving]

private theorem merge_surpluses {earlyGap common saving vanishing model count floor lo hi : ℝ}
    (hGap : 0 ≤ earlyGap)
    (hRung : (common + earlyGap) + saving - vanishing ≤ common + (model - count))
    (hFloor : lo ≤ floor) (hModel : floor + model ≤ hi) :
    count + saving - vanishing ≤ hi - lo := by linarith

private theorem after_replacement {b : ℝ} (hb : Real.exp 32768 ≤ b) :
    (∫ t in finish..b, countDensity t) + saving - (1537/50)/(Real.log b)^2 ≤
      444819799508/10^12 - ((693147/1000000)*(910/100000+884/100000)) := by
  let a := Real.exp 270
  have hx : 0 < x0 := by norm_num [x0]
  have hxf : x0 ≤ finish := by norm_num [x0,finish,width]
  have hfa : finish ≤ a := by
    have h := sixteen_endpoint_before_nine_rungs.le
    norm_num [a,finish,width] at h ⊢
    exact h
  have hab : a ≤ b := (Real.exp_le_exp.mpr (by norm_num : (270:ℝ) ≤ 32768)).trans hb
  have hfb := hfa.trans hab
  have lm {s t : ℝ} (hs : x0 ≤ s) (hst : s ≤ t) := log_integrable
    (hx.trans_le hs) hst (atStart.trans (Real.log_le_log hx hs))
  have ci {s t : ℝ} (hs : x0 ≤ s) (hst : s ≤ t) :=
    count_integrable (hx.trans_le hs) hst
  have hi : 0 ≤ ∫ t in finish..a, (logModel t - countDensity t) :=
    intervalIntegral.integral_nonneg hfa fun t ht =>
      sub_nonneg.mpr (pointwise_le_model (hxf.trans ht.1))
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    ((lm le_rfl hxf).sub (ci le_rfl hxf)) ((lm hxf hfa).sub (ci hxf hfa))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    ((lm le_rfl hxf).sub (ci le_rfl hxf)) ((lm hxf hfb).sub (ci hxf hfb))
  have h₃ := intervalIntegral.integral_sub (lm hxf hfb) (ci hxf hfb)
  have h₄ := intervalIntegral.integral_add_adjacent_intervals (lm le_rfl hxf) (lm hxf hfb)
  have hr := rung_surplus hb
  change surplus a + _ - _ ≤ _ at hr
  unfold surplus at hr
  rw [← h₁, ← h₂, h₃] at hr
  have hmodel := finite_model_upper (hxf.trans hfb)
  rw [← h₄] at hmodel
  have hfloor : ((693147/1000000)*(910/100000+884/100000):ℝ) ≤
      ∫ t in x0..finish, logModel t := saved_segments
  exact merge_surpluses
    (earlyGap := ∫ t in finish..a, (logModel t - countDensity t))
    (common := ∫ t in x0..finish, (logModel t - countDensity t))
    (saving := saving) (vanishing := (1537/50)/(Real.log b)^2)
    (model := ∫ t in finish..b, logModel t)
    (count := ∫ t in finish..b, countDensity t)
    (floor := ∫ t in x0..finish, logModel t)
    (lo := (693147/1000000)*(910/100000+884/100000))
    (hi := 444819799508/10^12) hi hr hfloor hmodel

/-- The early Abel replacement and the nine late Fourier gains apply on disjoint intervals. -/
theorem brun_tail_sixteen_nine_rungs :
    brunConstant ≤ brunPrefix x0 - (2/(16*10^18))*(twinPrimeCount x0:ℝ) +
      ((49414033175197:ℝ)/6942478504500000 + 444819799508/10^12 -
        (693147/1000000)*(910/100000+884/100000) -
        ((849/100)/270^2 + 15/(2*440^2) + 93/(20*600^2) + 81/(20*630^2) +
         17/(10*639^2) + 39/(20*900^2) + 27/(20*2048^2) + 1/(2*4096^2) + 11/(20*32768^2))) := by
  let B := correctedPrefix finish + (444819799508/10^12 -
    ((693147/1000000)*(910/100000+884/100000)) - saving)
  have he : Tendsto (fun b : ℝ => (1537/50:ℝ)/(Real.log b)^2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (n:=2) (by decide)).comp Real.tendsto_log_atTop).const_div_atTop _
  have hlim : Tendsto (fun b : ℝ => B + (2/b)*(twinPrimeCount b:ℝ) +
      (1537/50)/(Real.log b)^2) atTop (𝓝 B) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x:=B)).add boundary_vanishes).add he
  have hb : brunConstant ≤ B := by
    apply Real.tsum_le_of_sum_range_le brunTerm_nonneg
    intro N
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [eventually_ge_atTop (N:ℝ), eventually_ge_atTop finish,
      eventually_ge_atTop (Real.exp 32768)] with b hn hf hh
    apply (range_le_prefix N).trans ((brunPrefix_mono hn).trans _)
    have hp := prefix_tail_le (by norm_num [finish,width] : 0<finish) hf
    have hi := after_replacement hh
    unfold countDensity at hi
    dsimp only [B,correctedPrefix]
    linarith only [hp,hi]
  have h := hb.trans (add_le_add_right blocks_from_four _)
  unfold correctedPrefix saving at h
  norm_num [finish,width] at h ⊢
  linarith only [h]

theorem brun_ceiling_sixteen_nine_rungs_of_prefix
    (hprefix : brunPrefix x0 ≤ (1840518:ℝ)/10^6)
    (hcount : 3023463123235320 ≤ twinPrimeCount x0) :
    brunConstant < (227945721:ℝ)/10^8 := by
  have h : (3023463123235320:ℝ) ≤ (twinPrimeCount x0:ℝ) := by exact_mod_cast hcount
  linarith only [brun_tail_sixteen_nine_rungs,hprefix,h]

/-- Finite table enclosures are explicit hypotheses. The increment uses lower-member cutoffs. -/
theorem brun_ceiling_sixteen_nine_rungs
    (hbase : brunPrefix (10^16) ∈ Icc ((183048442:ℝ)/10^8) (183048443/10^8))
    (hinc : brunPrefix x0 - brunPrefix (10^16) ∈
      Icc ((100185662:ℝ)/10^10) (100185666/10^10))
    (hcount : twinPrimeCount x0 = 3023463123235320) :
    brunConstant < (227945721:ℝ)/100000000 := by
  have h := brun_ceiling_sixteen_nine_rungs_of_prefix
    (by linarith only [hbase.2,hinc.2]) hcount.ge
  norm_num at h ⊢
  exact h

theorem brun_from_finite_enclosure_nine_rungs
    (hprefix : brunPrefix x0 ≤ (1840518:ℝ)/10^6) :
    brunConstant < (227983515:ℝ)/100000000 := by
  have h : 0 ≤ (twinPrimeCount x0:ℝ) := by positivity
  linarith only [brun_tail_sixteen_nine_rungs,hprefix,h]

end TwinBrunSieve.MasterCoordinator
