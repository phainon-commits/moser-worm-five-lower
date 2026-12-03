import Cloud.Route.Crop.Part0655Block0004
import Cloud.Route.Crop.Target0655
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0655Block0004
theorem linksP655L3908S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3908S5O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3908S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP655L3936S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3936S0O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3936S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP655L3936S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3936S7O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3936S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0655Block0004
