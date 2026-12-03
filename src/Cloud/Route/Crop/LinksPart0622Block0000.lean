import Cloud.Route.Crop.Part0622Block0000
import Cloud.Route.Crop.Target0622
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0622Block0000
theorem linksP622L407S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L407S0O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L407S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP622L427S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L427S0O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L427S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP622L427S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L427S1O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L427S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP622L427S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L427S2O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L427S2O0.localLedger at h
  simp at h
theorem linksP622L427S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L427S3O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L427S3O0.localLedger at h
  simp at h
theorem linksP622L817S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L817S1O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L817S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP622L817S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L817S8O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L817S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP622L915S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L915S0O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L915S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP622L915S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L915S1O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L915S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP622L915S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L915S9O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L915S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0622Block0000
