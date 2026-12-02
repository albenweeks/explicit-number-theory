import V8ChebyshevSqrtPerron
import V8ElementaryPrimePowerGap
import V8StieltjesSharp
open JacobsthalFormal JacobsthalFormal.V8Transfer
noncomputable section
set_option autoImplicit false

example : CSharp=14*Real.sqrt V6Transfer.aAdaptive+1280 := rfl
example : CSharp≤(1179662/10^6:ℝ)*(10:ℝ)^55 := CSharp_upper_precise
example : CSharp≤(118/100:ℝ)*(10:ℝ)^55 := CSharp_upper

example {x : ℝ} (hx : 2*Real.exp 1≤x) :
    |primeThetaSummatory x/x-1|≤CSharp/(Real.log (x/2))^3 :=
  primeTheta_log_cube_CSharp hx
example {x : ℝ} (hx : Real.exp 4≤x) :
    |primeThetaSummatory x/x-1|≤CSharp/(Real.log (x/2))^3 :=
  primeTheta_log_cube_CSharp_exp_four hx
example {x : ℝ} (hx : 2*Real.exp 1≤x) :
    |mertensWeightedRemainder x-mertensWeightedConstant|≤6*CSharp/(Real.log x)^2 :=
  weighted_CSharp_unconditional hx
example {x : ℝ} (hx : Real.exp 4≤x) :
    |mertensWeightedRemainder x-mertensWeightedConstant|≤6*CSharp/(Real.log x)^2 :=
  weighted_CSharp_exp_four hx
example {x : ℝ} (hx : 2*Real.exp 1≤x) :
    |supportPrimeError mertensPrimeConstant x|≤9*CSharp/(Real.log x)^3 :=
  harmonic_CSharp_unconditional hx
example {x : ℝ} (hx : Real.exp 4≤x) :
    |supportPrimeError mertensPrimeConstant x|≤9*CSharp/(Real.log x)^3 :=
  harmonic_CSharp_exp_four hx
example {x : ℝ} (hx : Real.exp 4≤x) :
    |primeCountingReal x-offsetLogIntegral x|≤67*CSharp*x/(Real.log x)^4 :=
  primeCountingReal_sub_offsetLogIntegral_bound_67 hx

example {x : ℝ} (hx : 0<x) :
    0≤mangoldtSummatory x-primeThetaSummatory x ∧
    mangoldtSummatory x-primeThetaSummatory x<2*Real.sqrt x := prime_power_gap hx

example (N : ℕ) : zetaApproxSecondOrder N=zetaEulerApprox2 N := rfl
example {N : ℕ} (hN : 1≤N) :
    ‖iteratedDeriv 2 zetaPoleRemoved 1-iteratedDeriv 2 (zetaApproxSecondOrder N) 1‖≤
      5/(6*(N:ℝ)^(3/2:ℝ)) := zetaPoleRemoved_second_deriv_one_approx2_error_sharp hN

#check CSharp_upper_precise
#check primeTheta_log_cube_CSharp
#check weighted_CSharp_unconditional
#check harmonic_CSharp_unconditional
#check primeCountingReal_sub_offsetLogIntegral_bound_67
#check prime_power_gap
#check zetaPoleRemoved_second_deriv_one_approx2_error_sharp
end
