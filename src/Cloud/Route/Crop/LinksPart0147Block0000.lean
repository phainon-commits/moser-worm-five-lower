import Cloud.Route.Crop.Part0147Block0000
import Cloud.Route.Crop.Target0147
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0147Block0000
theorem linksP147L265S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P147L265S0O0.localLedger k = some b → Target0147.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P147L265S0O0.localLedger at h
  simp at h
theorem linksP147L415S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P147L415S0O0.localLedger k = some b → Target0147.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P147L415S0O0.localLedger at h
  simp at h
theorem linksP147L415S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P147L415S1O0.localLedger k = some b → Target0147.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P147L415S1O0.localLedger at h
  simp at h
theorem linksP147L508S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P147L508S0O0.localLedger k = some b → Target0147.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P147L508S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP147L508S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P147L508S1O0.localLedger k = some b → Target0147.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P147L508S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP147L508S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P147L508S2O0.localLedger k = some b → Target0147.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P147L508S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP147L508S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P147L508S3O0.localLedger k = some b → Target0147.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P147L508S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP147L508S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P147L508S4O0.localLedger k = some b → Target0147.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P147L508S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0147Block0000
