import Cloud.Route.Crop.Part0496Block0000
import Cloud.Route.Crop.Target0496
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0496Block0000
theorem linksP496L41S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P496L41S0O0.localLedger k = some b → Target0496.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P496L41S0O0.localLedger at h
  simp at h
theorem linksP496L41S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P496L41S1O0.localLedger k = some b → Target0496.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P496L41S1O0.localLedger at h
  simp at h
theorem linksP496L41S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P496L41S2O0.localLedger k = some b → Target0496.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P496L41S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0496Block0000
