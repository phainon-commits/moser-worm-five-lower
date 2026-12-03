import Cloud.Route.Crop.Part0384Block0001
import Cloud.Route.Crop.Target0384
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0384Block0001
theorem linksP384L988S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S1O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP384L988S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S2O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP384L988S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S3O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP384L988S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S4O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S4O0.localLedger at h
  simp at h
theorem linksP384L988S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S5O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S5O0.localLedger at h
  simp at h
theorem linksP384L988S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S6O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S6O0.localLedger at h
  simp at h
theorem linksP384L988S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S7O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP384L988S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L988S8O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L988S8O0.localLedger at h
  simp at h
theorem linksP384L1001S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L1001S0O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L1001S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP384L1001S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L1001S1O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L1001S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP384L1227S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P384L1227S0O0.localLedger k = some b → Target0384.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P384L1227S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0384Block0001
