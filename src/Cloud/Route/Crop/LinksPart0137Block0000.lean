import Cloud.Route.Crop.Part0137Block0000
import Cloud.Route.Crop.Target0137
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0137Block0000
theorem linksP137L131S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P137L131S0O0.localLedger k = some b → Target0137.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P137L131S0O0.localLedger at h
  simp at h
theorem linksP137L131S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P137L131S1O0.localLedger k = some b → Target0137.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P137L131S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0137Block0000
