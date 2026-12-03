import Cloud.Route.Crop.Part0334Block0006
import Cloud.Route.Crop.Target0334
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0334Block0006
theorem linksP334L1814S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1814S14O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1814S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP334L1815S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1815S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1815S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP334L1817S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1817S2O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1817S2O0.localLedger at h
  simp at h
theorem linksP334L1817S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1817S3O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1817S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP334L1817S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1817S5O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1817S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP334L1817S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1817S6O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1817S6O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0334Block0006
