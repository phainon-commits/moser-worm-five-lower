import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0143Block0001
import Cloud.Route.Crop.Target0143
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0143Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((143,1173,2,0),[(0,4716158501352293),(106113566280426603,113187804032455044),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,10675296527922005),(-21757574346970227,-16318180760227671),(10108834487367284,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]),((143,1173,3,0),[(0,4716158501352293),(106113566280426603,113187804032455044),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,11464757366473723),(-21757574346970227,-16318180760227671),(12916323731298582,16939286236069173),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]),((143,1268,0,0),[(4716158501352293,5895198126690366),(106113566280426603,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,7427086465608111),(-16318180760227671,-13598483966856393),(5119208549938785,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((143,1268,1,0),[(4716158501352293,9432317002704587),(84890853024341283,91965090776369723),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,5604504195993244),(-21757574346970227,-16318180760227671),(8610882487532388,10598947904159119),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((143,1331,0,0),[(4716158501352293,5895198126690366),(106113566280426603,113187804032455044),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4360458657966032,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((143,1331,3,0),[(4716158501352293,9432317002704587),(84890853024341283,91965090776369723),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,16253039974641443),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((143,1331,4,0),[(4716158501352293,9432317002704587),(91965090776369723,99039328528398163),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(4880076056636696,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,16173415612653592),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((143,1689,0,0),[(0,4716158501352293),(91965090776369723,99039328528398163),(223722768907899423,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-13598483966856393,-10878787173485114),(12916323731298582,15920414914802964),(-5226951946848057,0),(3767261088295419,4305441243766194)]),((143,1689,2,0),[(0,4716158501352293),(106113566280426603,113187804032455044),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8650840585154240,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]),((143,1689,3,0),[(0,4716158501352293),(106113566280426603,113187804032455044),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-15092435689358272,-10878787173485114),(9777045295619644,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]),((143,1844,0,0),[(0,1179039625338073),(84890853024341283,91965090776369723),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12247802196852303),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((143,1844,3,0),[(0,4716158501352293),(106113566280426603,113187804032455044),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12107893010540441),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((143,1844,4,0),[(0,4716158501352293),(99039328528398163,106113566280426603),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12907031183971452),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((143,1844,5,0),[(0,4716158501352293),(106113566280426603,113187804032455044),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12513717777282349),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((143,1844,6,0),[(0,4716158501352293),(99039328528398163,106113566280426603),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,10935125403383668),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0143.rows batchQueries = true := by native_decide
theorem linksP143L1173S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1173S2O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1173S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP143L1173S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1173S3O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1173S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP143L1268S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1268S0O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1268S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP143L1268S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1268S1O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1268S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP143L1331S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1331S0O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1331S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP143L1331S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1331S3O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1331S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP143L1331S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1331S4O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1331S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP143L1689S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1689S0O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1689S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP143L1689S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1689S1O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1689S1O0.localLedger at h
  simp at h
theorem linksP143L1689S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1689S2O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1689S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP143L1689S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1689S3O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1689S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP143L1844S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1844S0O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1844S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP143L1844S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1844S3O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1844S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP143L1844S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1844S4O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1844S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP143L1844S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1844S5O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1844S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP143L1844S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P143L1844S6O0.localLedger k = some b → Target0143.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P143L1844S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0143Block0001
