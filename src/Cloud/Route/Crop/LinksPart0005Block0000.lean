import Cloud.Route.Crop.Part0005Block0000
import Cloud.Route.Crop.Target0005
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0005Block0000
theorem linksP5L73S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L73S0O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L73S0O0.localLedger at h
  simp at h
theorem linksP5L73S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L73S1O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L73S1O0.localLedger at h
  simp at h
theorem linksP5L73S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L73S2O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L73S2O0.localLedger at h
  simp at h
theorem linksP5L73S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L73S3O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L73S3O0.localLedger at h
  simp at h
theorem linksP5L73S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L73S4O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L73S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP5L80S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L80S0O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L80S0O0.localLedger at h
  simp at h
theorem linksP5L80S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L80S1O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L80S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP5L98S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S0O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP5L98S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S1O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S1O0.localLedger at h
  simp at h
theorem linksP5L98S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S2O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S2O0.localLedger at h
  simp at h
theorem linksP5L98S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S3O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S3O0.localLedger at h
  simp at h
theorem linksP5L98S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S4O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S4O0.localLedger at h
  simp at h
theorem linksP5L98S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S5O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S5O0.localLedger at h
  simp at h
theorem linksP5L98S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S6O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S6O0.localLedger at h
  simp at h
theorem linksP5L98S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S7O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S7O0.localLedger at h
  simp at h
theorem linksP5L98S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S8O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S8O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0005Block0000
