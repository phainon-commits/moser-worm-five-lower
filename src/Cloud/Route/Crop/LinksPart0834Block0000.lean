import Cloud.Route.Crop.Part0834Block0000
import Cloud.Route.Crop.Target0834
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0834Block0000
theorem linksP834L420S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P834L420S0O0.localLedger k = some b → Target0834.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P834L420S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0834Block0000
