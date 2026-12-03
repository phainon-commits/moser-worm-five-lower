import Cloud.Route.Crop.Part0751Block0000
import Cloud.Route.Crop.Target0751
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0751Block0000
theorem linksP751L252S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P751L252S0O0.localLedger k = some b → Target0751.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P751L252S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0751Block0000
