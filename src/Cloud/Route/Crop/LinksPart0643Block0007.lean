import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0643Block0007
import Cloud.Route.Crop.Target0643
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0643Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((643,3804,5,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-3142358177248118),(-5439393586742557,-2719696793371279),(2152720621883097,3546501119745182)]),((643,3804,6,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2702548166854162),(-5439393586742557,-2719696793371279),(2152720621883097,4114621205538715)]),((643,3804,7,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-2878654764955036),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((643,3804,8,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2462300942572306),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((643,3805,0,0),[(61310060517579817,66026219018932111),(335584153361849134,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2287265660750792,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-3061441822599167),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((643,3805,1,0),[(61310060517579817,66026219018932111),(335584153361849134,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2287265660750792,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-3436398557207108),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((643,3805,2,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2461382928824263),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,3805,3,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-12238635570170754,-11558711371827934),(-2514921000618504,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-3617494423119169),(-5439393586742557,-2719696793371279),(2152720621883097,3071364873874131)]),((643,3805,4,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-3219356039933286),(-5439393586742557,-2719696793371279),(2152720621883097,3631470714058766)]),((643,3805,5,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-3394055353222600),(-5439393586742557,-2719696793371279),(2152720621883097,4067906267323927)]),((643,3805,6,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2970386243893140),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((643,3805,8,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2206657892748307),(-1359848396685640,0),(0,2152720621883097)]),((643,3805,9,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2437136269006440),(-2719696793371279,-1359848396685640),(2152720621883097,4197539320150040)]),((643,3805,10,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(2152720621883097,4277387781255349)]),((643,3805,11,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2331339868288074),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]),((643,3805,18,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,-2427727708952908),(-2719696793371279,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0643.rows batchQueries = true := by native_decide
theorem linksP643L3804S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3804S5O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3804S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP643L3804S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3804S6O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3804S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP643L3804S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3804S7O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3804S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP643L3804S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3804S8O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3804S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP643L3805S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3805S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3805S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP643L3805S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3805S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3805S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP643L3805S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3805S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3805S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP643L3805S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3805S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3805S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP643L3805S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3805S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3805S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP643L3805S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3805S5O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3805S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP643L3805S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3805S6O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3805S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP643L3805S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3805S8O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3805S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP643L3805S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3805S9O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3805S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP643L3805S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3805S10O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3805S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP643L3805S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3805S11O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3805S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP643L3805S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3805S18O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3805S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0643Block0007
