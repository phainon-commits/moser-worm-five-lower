import Cloud.Route.Crop.Part0097Block0000
import Cloud.Route.Crop.Target0097
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0097Block0000
theorem linksP97L105S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L105S0O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L105S0O0.localLedger at h
  simp at h
theorem linksP97L105S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L105S1O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L105S1O0.localLedger at h
  simp at h
theorem linksP97L105S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L105S2O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L105S2O0.localLedger at h
  simp at h
theorem linksP97L105S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L105S5O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L105S5O0.localLedger at h
  simp at h
theorem linksP97L112S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L112S0O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L112S0O0.localLedger at h
  simp at h
theorem linksP97L112S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L112S1O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L112S1O0.localLedger at h
  simp at h
theorem linksP97L112S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L112S2O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L112S2O0.localLedger at h
  simp at h
theorem linksP97L112S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L112S3O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L112S3O0.localLedger at h
  simp at h
theorem linksP97L112S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L112S5O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L112S5O0.localLedger at h
  simp at h
theorem linksP97L112S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L112S7O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L112S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP97L112S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L112S9O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L112S9O0.localLedger at h
  simp at h
theorem linksP97L155S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L155S0O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L155S0O0.localLedger at h
  simp at h
theorem linksP97L155S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L155S1O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L155S1O0.localLedger at h
  simp at h
theorem linksP97L155S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L155S2O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L155S2O0.localLedger at h
  simp at h
theorem linksP97L155S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L155S7O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L155S7O0.localLedger at h
  simp at h
theorem linksP97L174S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L174S0O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L174S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0097Block0000
