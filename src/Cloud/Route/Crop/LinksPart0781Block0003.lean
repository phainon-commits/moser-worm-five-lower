import Cloud.Route.Crop.Part0781Block0003
import Cloud.Route.Crop.Target0781
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0781Block0003
theorem linksP781L822S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L822S1O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L822S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP781L822S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L822S4O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L822S4O0.localLedger at h
  simp at h
theorem linksP781L822S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L822S5O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L822S5O0.localLedger at h
  simp at h
theorem linksP781L822S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L822S6O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L822S6O0.localLedger at h
  simp at h
theorem linksP781L822S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L822S7O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L822S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0781Block0003
