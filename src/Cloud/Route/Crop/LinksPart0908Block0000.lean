import Cloud.Route.Crop.Part0908Block0000
import Cloud.Route.Crop.Target0908
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0908Block0000
theorem linksP908L40S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P908L40S0O0.localLedger k = some b → Target0908.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P908L40S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0908Block0000
