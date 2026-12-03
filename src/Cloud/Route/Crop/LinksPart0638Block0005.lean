import Cloud.Route.Crop.Part0638Block0005
import Cloud.Route.Crop.Target0638
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0638Block0005
theorem linksP638L3492S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3492S0O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3492S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP638L3492S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3492S1O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3492S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP638L3492S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3492S2O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3492S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP638L3492S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3492S3O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3492S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP638L3512S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3512S0O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3512S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP638L3535S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3535S0O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3535S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0638Block0005
