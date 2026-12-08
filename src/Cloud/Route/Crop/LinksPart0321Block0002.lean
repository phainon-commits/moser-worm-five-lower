import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0321Block0002
import Cloud.Route.Crop.Target0321
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0321Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((321,249,4,0),[(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-4305441243766195,-2380610689363388),(-2719696793371279,0),(-4305441243766195,0)]),((321,251,0,0),[(60131020892241743,61310060517579817),(212227132560853208,213111412279856763),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-7534312488992190,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((321,310,0,0),[(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(-6264071853804371,-4305441243766195),(-4138970187140072,0),(-2373538957084507,0)]),((321,310,1,0),[(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(-7970394239470624,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((321,310,2,0),[(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8366768652754458,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((321,310,3,0),[(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-4994312563344726,0),(-7671227682271776,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((321,310,4,0),[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,-1060474493759946),(-5439393586742557,0),(-4305441243766195,0)]),((321,315,0,0),[(61310060517579817,63668139768255964),(198078657056796327,212227132560853208),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-10447822953335253,0),(-8610882487532389,-3662508081538722),(-10651980852219153,0),(-7143638551972696,0)]),((321,315,1,0),[(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,-138441373121309),(-10878787173485114,0),(-8610882487532389,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0321.rows batchQueries = true := by native_decide
theorem linksP321L249S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L249S4O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L249S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP321L251S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L251S0O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L251S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP321L310S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L310S0O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L310S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP321L310S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L310S1O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L310S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP321L310S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L310S2O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L310S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP321L310S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L310S3O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L310S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP321L310S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L310S4O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L310S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP321L315S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L315S0O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L315S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP321L315S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L315S1O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L315S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0321Block0002
