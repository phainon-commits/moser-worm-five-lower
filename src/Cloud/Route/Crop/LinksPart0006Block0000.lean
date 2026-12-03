import Cloud.Route.Crop.Part0006Block0000
import Cloud.Route.Crop.Target0006
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0006Block0000
theorem linksP6L27S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L27S1O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L27S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP6L32S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L32S0O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L32S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP6L32S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L32S1O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L32S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP6L32S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L32S2O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L32S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP6L32S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L32S3O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L32S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP6L32S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L32S5O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L32S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP6L32S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L32S6O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L32S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP6L75S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L75S0O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L75S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP6L75S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L75S1O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L75S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0006Block0000
