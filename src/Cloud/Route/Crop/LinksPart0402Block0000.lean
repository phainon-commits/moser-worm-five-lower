import Cloud.Route.Crop.Part0402Block0000
import Cloud.Route.Crop.Target0402
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0402Block0000
theorem linksP402L596S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P402L596S0O0.localLedger k = some b → Target0402.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P402L596S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP402L596S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P402L596S1O0.localLedger k = some b → Target0402.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P402L596S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP402L598S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P402L598S1O0.localLedger k = some b → Target0402.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P402L598S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP402L598S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P402L598S2O0.localLedger k = some b → Target0402.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P402L598S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP402L598S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P402L598S3O0.localLedger k = some b → Target0402.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P402L598S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP402L598S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P402L598S4O0.localLedger k = some b → Target0402.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P402L598S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP402L598S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P402L598S5O0.localLedger k = some b → Target0402.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P402L598S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0402Block0000
