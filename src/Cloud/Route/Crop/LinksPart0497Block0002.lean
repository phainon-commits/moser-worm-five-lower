import Cloud.Route.Crop.Part0497Block0002
import Cloud.Route.Crop.Target0497
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0497Block0002
theorem linksP497L435S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L435S12O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L435S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP497L435S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L435S13O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L435S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP497L664S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L664S0O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L664S0O0.localLedger at h
  simp at h
theorem linksP497L664S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L664S1O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L664S1O0.localLedger at h
  simp at h
theorem linksP497L664S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L664S2O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L664S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP497L664S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L664S3O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L664S3O0.localLedger at h
  simp at h
theorem linksP497L664S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L664S4O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L664S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP497L1102S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L1102S0O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L1102S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0497Block0002
