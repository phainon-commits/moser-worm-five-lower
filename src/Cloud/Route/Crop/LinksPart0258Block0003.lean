import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0258Block0003
import Cloud.Route.Crop.Target0258
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0258Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((258,1495,3,0),[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-6919063133818150,-4305441243766195),(-21757574346970227,-19037877553598949),(-12483330369300614,-9513287840131034),(-8159090380113836,-5439393586742557),(0,2093268783346165)]),((258,1495,4,0),[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8409843961894391,-4305441243766195),(-19037877553598949,-16318180760227671),(-12549801338072782,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3252748249586404)]),((258,1495,5,0),[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-4305441243766195,-400527813004180),(-21757574346970227,-19037877553598949),(-11349026385265347,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,1495,6,0),[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-4305441243766195,-400529254156060),(-19037877553598949,-16318180760227671),(-11408458768251889,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,1495,7,0),[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-4305441243766195,-312827235876558),(-21757574346970227,-19037877553598949),(-11232925748599557,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,1495,8,0),[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-4305441243766195,-312828677028439),(-19037877553598949,-16318180760227671),(-11236246162532824,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,1495,10,0),[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6982450037565494,-4305441243766195),(-19037877553598949,-16318180760227671),(-12543460269797444,-9754073334640353),(-8159090380113836,-5439393586742557),(0,2054042790879738)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0258.rows batchQueries = true := by native_decide
theorem linksP258L1495S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S3O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP258L1495S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S4O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP258L1495S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S5O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP258L1495S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S6O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP258L1495S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S7O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP258L1495S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S8O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP258L1495S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S9O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S9O0.localLedger at h
  simp at h
theorem linksP258L1495S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S10O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP258L1495S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L1495S11O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L1495S11O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0258Block0003
