import Cloud.Route.Crop.Part0620Block0000
import Cloud.Route.Crop.Target0620
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0620Block0000
theorem linksP620L105S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P620L105S0O0.localLedger k = some b → Target0620.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P620L105S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0620Block0000
