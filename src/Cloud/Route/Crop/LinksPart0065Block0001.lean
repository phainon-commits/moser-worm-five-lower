import Cloud.Route.Crop.Part0065Block0001
import Cloud.Route.Crop.Target0065
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0065Block0001
theorem linksP65L444S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P65L444S1O0.localLedger k = some b → Target0065.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P65L444S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0065Block0001
