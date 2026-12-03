import Cloud.Route.Crop.Part0398Block0004
import Cloud.Route.Crop.Target0398
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0398Block0004
theorem linksP398L2588S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L2588S2O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L2588S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP398L2588S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L2588S3O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L2588S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP398L2833S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L2833S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L2833S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP398L3853S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L3853S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L3853S0O0.localLedger at h
  simp at h
theorem linksP398L3853S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L3853S1O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L3853S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP398L3853S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L3853S2O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L3853S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP398L3853S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L3853S3O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L3853S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP398L3860S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L3860S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L3860S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP398L3860S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L3860S2O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L3860S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP398L3860S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L3860S4O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L3860S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0398Block0004
