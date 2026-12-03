import Cloud.Route.Crop.Part0816Block0001
import Cloud.Route.Crop.Target0816
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0816Block0001
theorem linksP816L2260S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2260S0O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2260S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP816L2368S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2368S2O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2368S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP816L2368S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2368S3O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2368S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP816L2408S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2408S1O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2408S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP816L2426S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2426S0O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2426S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP816L2426S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2426S1O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2426S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0816Block0001
