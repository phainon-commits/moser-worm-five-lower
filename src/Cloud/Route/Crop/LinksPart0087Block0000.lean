import Cloud.Route.Crop.Part0087Block0000
import Cloud.Route.Crop.Target0087
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0087Block0000
theorem linksP87L17S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P87L17S0O0.localLedger k = some b → Target0087.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P87L17S0O0.localLedger at h
  simp at h
theorem linksP87L17S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P87L17S1O0.localLedger k = some b → Target0087.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P87L17S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0087Block0000
