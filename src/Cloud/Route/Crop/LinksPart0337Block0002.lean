import Cloud.Route.Crop.Part0337Block0002
import Cloud.Route.Crop.Target0337
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0337Block0002
theorem linksP337L38S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S13O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP337L38S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S14O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP337L38S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S15O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP337L38S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S16O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP337L38S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S17O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP337L65S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L65S0O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L65S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP337L164S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L164S1O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L164S1O0.localLedger at h
  simp at h
theorem linksP337L164S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L164S2O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L164S2O0.localLedger at h
  simp at h
theorem linksP337L164S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L164S3O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L164S3O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0337Block0002
