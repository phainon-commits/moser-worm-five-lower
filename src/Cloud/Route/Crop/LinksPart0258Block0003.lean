import Cloud.Route.Crop.Part0258Block0003
import Cloud.Route.Crop.Target0258
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0258Block0003
theorem linksP258L1495S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S3O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP258L1495S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S4O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP258L1495S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S5O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP258L1495S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S6O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP258L1495S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S7O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP258L1495S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S8O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP258L1495S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S9O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S9O0.localLedger at h
  simp at h
theorem linksP258L1495S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S10O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP258L1495S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S11O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S11O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0258Block0003
