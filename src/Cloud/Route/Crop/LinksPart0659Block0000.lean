import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0659Block0000
import Cloud.Route.Crop.Target0659
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0659Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((659,937,1,0),[(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,0),(-7494850147617319,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]),((659,937,2,0),[(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8374021249594376,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-1408958709470233),(0,2719696793371278),(2152720621883097,4305441243766194)]),((659,937,3,0),[(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,0),(-8374703635009915,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-1408960150622114),(0,2719696793371278),(2152720621883097,4305441243766194)]),((659,939,0,0),[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-179883136604402),(0,1359848396685639),(0,4305441243766194)]),((659,939,1,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-171258563174002),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]),((659,976,4,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-196867832095082),(0,2719696793371278),(2152720621883097,4305441243766194)]),((659,976,5,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8020628470578225,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0659.rows batchQueries = true := by native_decide
theorem linksP659L632S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L632S0O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L632S0O0.localLedger at h
  simp at h
theorem linksP659L662S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L662S0O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L662S0O0.localLedger at h
  simp at h
theorem linksP659L937S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L937S1O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L937S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP659L937S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L937S2O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L937S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP659L937S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L937S3O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L937S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP659L939S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L939S0O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L939S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP659L939S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L939S1O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L939S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP659L976S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L976S4O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L976S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP659L976S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P659L976S5O0.localLedger k = some b → Target0659.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P659L976S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0659Block0000
