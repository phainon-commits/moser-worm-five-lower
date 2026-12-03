import Cloud.Route.Crop.Part0641Block0001
import Cloud.Route.Crop.Target0641
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0641Block0001
theorem linksP641L1039S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L1039S3O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L1039S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP641L1042S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L1042S0O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L1042S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP641L1042S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L1042S1O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L1042S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP641L1042S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L1042S2O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L1042S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP641L1102S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L1102S1O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L1102S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0641Block0001
