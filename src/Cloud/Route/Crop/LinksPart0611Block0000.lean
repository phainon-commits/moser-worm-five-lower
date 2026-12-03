import Cloud.Route.Crop.Part0611Block0000
import Cloud.Route.Crop.Target0611
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0611Block0000
theorem linksP611L246S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P611L246S0O0.localLedger k = some b → Target0611.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P611L246S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0611Block0000
