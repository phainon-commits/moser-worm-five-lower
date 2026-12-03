import Cloud.Route.Crop.Part0266Block0000
import Cloud.Route.Crop.Target0266
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0266Block0000
theorem linksP266L683S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P266L683S0O0.localLedger k = some b → Target0266.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P266L683S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP266L683S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P266L683S1O0.localLedger k = some b → Target0266.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P266L683S1O0.localLedger at h
  simp at h
theorem linksP266L683S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P266L683S2O0.localLedger k = some b → Target0266.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P266L683S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP266L683S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P266L683S3O0.localLedger k = some b → Target0266.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P266L683S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP266L683S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P266L683S4O0.localLedger k = some b → Target0266.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P266L683S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP266L683S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P266L683S5O0.localLedger k = some b → Target0266.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P266L683S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP266L683S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P266L683S6O0.localLedger k = some b → Target0266.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P266L683S6O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0266Block0000
