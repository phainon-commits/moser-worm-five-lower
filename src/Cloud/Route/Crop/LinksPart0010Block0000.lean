import Cloud.Route.Crop.Part0010Block0000
import Cloud.Route.Crop.Target0010
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0010Block0000
theorem linksP10L198S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L198S0O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L198S0O0.localLedger at h
  simp at h
theorem linksP10L198S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L198S1O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L198S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP10L198S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L198S2O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L198S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP10L198S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L198S3O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L198S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP10L198S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L198S4O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L198S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP10L236S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L236S0O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L236S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP10L236S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L236S1O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L236S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP10L236S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L236S2O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L236S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP10L237S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P10L237S2O0.localLedger k = some b → Target0010.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P10L237S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0010Block0000
