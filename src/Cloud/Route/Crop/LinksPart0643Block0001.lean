import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0643Block0001
import Cloud.Route.Crop.Target0643
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0643Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((643,2016,5,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-16318180760227671,-13598483966856393),(-6513484083471911,-4738766070696737),(-8159090380113836,-5439393586742557),(0,1601627024984786)]),((643,2016,6,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-20156079907958471,-19037877553598949),(-6458161865649292,-5919981710178518),(-16318180760227671,-15563354404250282),(-6316672456300178,-5912730554490480),(-6984021613691461,-6169120120988712),(32865468640698,395632220065244)]),((643,2016,7,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-7486857519286632,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((643,2016,8,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-4924047041670521,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2009862838823203),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((643,2016,12,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(-5067288891706638,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-2839996586329628),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((643,2016,13,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-10878787173485114),(-5198742839934089,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-2839998027481509),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((643,2052,0,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-13598483966856393,-10878787173485114),(-6530242518117312,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((643,2052,1,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-7435533056781237,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((643,2052,2,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4974993922383158,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-2703367461698373),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((643,2052,3,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-5114939858067979,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-2703368902850254),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((643,2104,0,0),[(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4084918344700341)]),((643,2104,1,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6388703389028312,-4305441243766195),(-13598483966856393,-10878787173485114),(-7234571632768860,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4143016941621242)]),((643,2104,3,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8273422363133965,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((643,2282,0,0),[(70742377520284405,73100456770960552),(332489174345336692,339563412097365133),(221954209469892313,222838489188895868),(-16318180760227671,-13598483966856393),(-6307571582173188,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0643.rows batchQueries = true := by native_decide
theorem linksP643L2016S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2016S5O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2016S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP643L2016S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2016S6O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2016S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP643L2016S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2016S7O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2016S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP643L2016S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2016S8O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2016S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP643L2016S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2016S9O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2016S9O0.localLedger at h
  simp at h
theorem linksP643L2016S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2016S12O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2016S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP643L2016S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2016S13O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2016S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP643L2052S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2052S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2052S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP643L2052S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2052S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2052S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP643L2052S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2052S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2052S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP643L2052S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2052S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2052S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP643L2104S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2104S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2104S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP643L2104S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2104S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2104S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP643L2104S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2104S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2104S2O0.localLedger at h
  simp at h
theorem linksP643L2104S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2104S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2104S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP643L2282S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2282S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2282S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0643Block0001
