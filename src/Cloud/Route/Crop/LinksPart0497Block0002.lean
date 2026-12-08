import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0497Block0002
import Cloud.Route.Crop.Target0497
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0497Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((497,435,12,0),[(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444833195037143,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,435,13,0),[(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14770942807222713,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,664,2,0),[(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,215764251436867428),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-14999792681855589,-12916323731298583),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292)]),((497,664,4,0),[(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,215764251436867428),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-9100260916865035),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292)]),((497,1102,0,0),[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(223722768907899423,224607048626902978),(13598483966856391,16318180760227669),(-11032693187150874,-10763603109415486),(8159090380113834,10878787173485113),(-14398517455893324,-12916323731298583),(0,2719696793371278),(-4305441243766195,-4036351166030808)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0497.rows batchQueries = true := by native_decide
theorem linksP497L435S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L435S12O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L435S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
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
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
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
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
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
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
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
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0497Block0002
