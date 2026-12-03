import Cloud.Route.Crop.Part0705Block0000
import Cloud.Route.Crop.Target0705
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0705Block0000
theorem linksP705L116S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P705L116S0O0.localLedger k = some b → Target0705.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P705L116S0O0.localLedger at h
  simp at h
theorem linksP705L116S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P705L116S1O0.localLedger k = some b → Target0705.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P705L116S1O0.localLedger at h
  simp at h
theorem linksP705L116S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P705L116S2O0.localLedger k = some b → Target0705.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P705L116S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0705Block0000
