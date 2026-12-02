import V6PiLiSharp
import V6FourthOrderStripCaps
import V6BT24399
import V6MertensB3602000
open JacobsthalFormal JacobsthalFormal.V6Transfer
open scoped BigOperators
noncomputable section

example {s : ℂ} (hs : s.re=2) : Real.pi^2/15≤‖riemannZeta s‖ :=
  zeta_norm_lower_two_squarefree hs

example (t : ℝ) : adaptiveCutoff t=⌊2*(|t|+5)/7⌋₊+1 := rfl

example (t : ℝ) {w : ℂ} (hw : w∈Metric.closedBall ((2:ℂ)+Complex.I*t) (3/2)) :
    ‖zetaPoleRemoved w‖≤adaptiveOuterBoundAt (⌊2*(|t|+5)/7⌋₊+1) t :=
  zetaPoleRemoved_disk_upper_adaptive t hw

example {u : ℝ} (hu : 2≤u) : adaptiveEnvelope (Real.exp u)≤(7/5:ℝ)*u :=
  adaptiveEnvelope_exp_le hu

example : bAdaptive≤(1413864/10^6:ℝ) ∧ cAdaptive≤(67248021/10^6:ℝ) ∧
    dAdaptive≤(2086232:ℝ) ∧ eAdaptive≤(8320704:ℝ) ∧
    aAdaptive≤(7448344/10^6:ℝ)*(10:ℝ)^107 ∧
    CAdaptive≤(6703509/10^6:ℝ)*(10:ℝ)^108 := displayed_adaptive_constants

example {x : ℝ} (hx : 2*Real.exp 1≤x) :
    |supportPrimeError mertensPrimeConstant x|≤9*CAdaptive/(Real.log x)^3 :=
  harmonic_CAdaptive_unconditional hx

example {t : ℝ} (ht : t∈Set.Icc (141347251417/10^10:ℝ) (141347251418/10^10:ℝ)) :
    zetaCriticalStripZeroCount t≤10 := fourth_strip_cap_gamma1 ht
example {t : ℝ} (ht : t∈Set.Icc (210220396387/10^10:ℝ) (210220396388/10^10:ℝ)) :
    zetaCriticalStripZeroCount t≤11 := fourth_strip_cap_gamma2 ht
example {t : ℝ} (ht : t∈Set.Icc (250108575801/10^10:ℝ) (250108575802/10^10:ℝ)) :
    zetaCriticalStripZeroCount t≤12 := fourth_strip_cap_gamma3 ht

example {x : ℝ} (hx : Real.exp 4≤x) :
    |primeCountingReal x-offsetLogIntegral x|≤67*CAdaptive*x/(Real.log x)^4 :=
  primeCountingReal_sub_offsetLogIntegral_bound_67 hx
example {x : ℝ} (hx : Real.exp 4≤x) :
    |primeCountingReal x-offsetLogIntegral x|≤11590*CAdaptive*x/(Real.log x)^4 :=
  primeCountingReal_sub_offsetLogIntegral_bound_11590 hx

example {x y : ℝ} (hy : (10:ℝ)^16≤y) (hyu : y≤(10:ℝ)^48) :
    BrunTitchmarsh.intervalPrimeCount x y<2*y/(Real.log y+24399/10000) :=
  primeCounting_24399 hy hyu

example : (∑' k : ℕ,if Nat.Prime (k+3602001) then 1/((k+3602001:ℕ):ℝ)^2 else 0)<322770/10^13 :=
  reciprocal_square_tail_3602000
example : (∑' k : ℕ,if Nat.Prime (k+3002000) then 1/((k+3002000:ℕ):ℝ)^2 else 0)<359712/10^13 :=
  reciprocal_square_tail_3001999
example : (261497205362/10^12:ℝ)≤mertensPrimeConstant ∧
    mertensPrimeConstant≤(261497214631/10^12:ℝ) := mertens_B_3602000

#check zeta_norm_lower_two_squarefree
#check zetaPoleRemoved_disk_upper_adaptive
#check adaptiveEnvelope_exp_le
#check displayed_adaptive_constants
#check harmonic_CAdaptive_unconditional
#check fourth_strip_cap_gamma1
#check fourth_strip_cap_gamma2
#check fourth_strip_cap_gamma3
#check primeCountingReal_sub_offsetLogIntegral_bound_67
#check primeCountingReal_sub_offsetLogIntegral_bound_11590
#check primeCounting_24399
#check reciprocal_square_tail_3602000
#check reciprocal_square_tail_3001999
#check mertens_B_3602000
end
