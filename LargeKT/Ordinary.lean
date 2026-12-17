module

public import LargeKT.Approximation
public import LargeKT.Ehrhard
public import LargeKT.LocalBridge
public import LargeKT.UnitStrict

/-!
# Erdős matching for large uniformity and matching size

The same threshold applies to k and t, with no constraint on their relative
rates of growth. The ground size is arbitrary above kt.
-/

@[expose] public section

namespace LargeKT

theorem price_approximation_verified : PriceApproximation :=
  price_approximation local_bridge gaussian_sum_inequality

theorem scalar_stability_verified : ScalarStability :=
  Canonical.scalar_stability scalar_characteristic_approximation

theorem endpoint_dichotomy : EndpointDichotomy :=
  dichotomy_of_scalar_stability price_approximation_verified scalar_stability_verified

theorem existence : LargeParameterEMC :=
  existence_of_dichotomy endpoint_dichotomy

end LargeKT
