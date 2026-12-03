import Cloud.Route.Crop.Part0386Block0006
import Cloud.Route.Crop.Target0386
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0386Block0006
theorem linksP386L1978S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1978S2O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1978S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0386Block0006
