import Cloud.Route.Crop.Part0928Block0000
import Cloud.Route.Crop.Target0928
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0928Block0000
theorem linksP928L93S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P928L93S0O0.localLedger k = some b → Target0928.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P928L93S0O0.localLedger at h
  simp at h
theorem linksP928L93S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P928L93S1O0.localLedger k = some b → Target0928.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P928L93S1O0.localLedger at h
  simp at h
theorem linksP928L93S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P928L93S2O0.localLedger k = some b → Target0928.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P928L93S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0928Block0000
