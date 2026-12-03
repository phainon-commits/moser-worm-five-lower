import Cloud.Route.Crop.Part0464Block0000
import Cloud.Route.Crop.Target0464
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0464Block0000
theorem linksP464L5S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P464L5S0O0.localLedger k = some b → Target0464.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P464L5S0O0.localLedger at h
  simp at h
theorem linksP464L5S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P464L5S1O0.localLedger k = some b → Target0464.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P464L5S1O0.localLedger at h
  simp at h
theorem linksP464L5S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P464L5S2O0.localLedger k = some b → Target0464.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P464L5S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0464Block0000
