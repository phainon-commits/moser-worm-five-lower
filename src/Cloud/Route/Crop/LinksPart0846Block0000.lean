import Cloud.Route.Crop.Part0846Block0000
import Cloud.Route.Crop.Target0846
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0846Block0000
theorem linksP846L561S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P846L561S0O0.localLedger k = some b → Target0846.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P846L561S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0846Block0000
