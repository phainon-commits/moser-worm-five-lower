import Cloud.Route.Crop.Part0257Block0000
import Cloud.Route.Crop.Target0257
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0257Block0000
theorem linksP257L682S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P257L682S0O0.localLedger k = some b → Target0257.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P257L682S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP257L682S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P257L682S1O0.localLedger k = some b → Target0257.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P257L682S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP257L682S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P257L682S2O0.localLedger k = some b → Target0257.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P257L682S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP257L682S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P257L682S3O0.localLedger k = some b → Target0257.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P257L682S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP257L682S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P257L682S4O0.localLedger k = some b → Target0257.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P257L682S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP257L936S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P257L936S0O0.localLedger k = some b → Target0257.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P257L936S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP257L936S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P257L936S1O0.localLedger k = some b → Target0257.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P257L936S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP257L936S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P257L936S3O0.localLedger k = some b → Target0257.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P257L936S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0257Block0000
