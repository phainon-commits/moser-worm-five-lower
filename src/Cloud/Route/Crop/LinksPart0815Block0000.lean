import Cloud.Route.Crop.Part0815Block0000
import Cloud.Route.Crop.Target0815
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0815Block0000
theorem linksP815L28S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P815L28S8O0.localLedger k = some b → Target0815.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P815L28S8O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0815Block0000
