import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0896Block0000
import Cloud.Route.Crop.Target0896
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0896Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((896,722,0,0),[(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(222838489188895868,226375608064910089),(-12238635570170754,-10878787173485114),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-6458161865649292,-4814999402309163),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((896,780,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-7666583570336032,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]),((896,1025,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-5106226653796912),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]),((896,2373,2,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4944976169858837),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((896,2814,3,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-683357472482749),(-2719696793371279,0),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0896.rows batchQueries = true := by native_decide
theorem linksP896L722S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P896L722S0O0.localLedger k = some b → Target0896.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P896L722S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP896L780S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P896L780S0O0.localLedger k = some b → Target0896.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P896L780S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP896L1025S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P896L1025S1O0.localLedger k = some b → Target0896.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P896L1025S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP896L2373S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P896L2373S2O0.localLedger k = some b → Target0896.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P896L2373S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP896L2814S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P896L2814S3O0.localLedger k = some b → Target0896.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P896L2814S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0896Block0000
