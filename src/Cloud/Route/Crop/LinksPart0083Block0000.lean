import Cloud.Route.Crop.Part0083Block0000
import Cloud.Route.Crop.Target0083
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0083Block0000
theorem linksP83L125S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P83L125S11O0.localLedger k = some b → Target0083.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P83L125S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP83L194S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P83L194S0O0.localLedger k = some b → Target0083.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P83L194S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP83L194S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P83L194S1O0.localLedger k = some b → Target0083.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P83L194S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0083Block0000
