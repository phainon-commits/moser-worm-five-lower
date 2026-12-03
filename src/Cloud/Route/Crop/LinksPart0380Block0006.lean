import Cloud.Route.Crop.Part0380Block0006
import Cloud.Route.Crop.Target0380
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0380Block0006
theorem linksP380L2096S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2096S3O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2096S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP380L2096S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2096S4O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2096S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP380L2113S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2113S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2113S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP380L2113S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2113S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2113S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP380L2113S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2113S2O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2113S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP380L2113S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2113S3O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2113S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP380L2113S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2113S4O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2113S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP380L2113S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2113S5O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2113S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP380L2304S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2304S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2304S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0380Block0006
