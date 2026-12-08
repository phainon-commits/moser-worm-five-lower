import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0643Block0014
import Cloud.Route.Crop.Target0643
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0643Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((643,4506,0,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(217532810874874538,219301370312881648),(-19037877553598949,-16318180760227671),(-538180155470775,0),(-19037877553598949,-16318180760227671),(-3558059157828866,0),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]),((643,4506,1,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(215764251436867428,219301370312881648),(-19037877553598949,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4143055852722022,0),(-4079545190056918,-2719696793371279),(4305441243766194,5970084796464970)]),((643,4506,2,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-3040788674996017,0),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]),((643,4506,4,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-3535368942042263,0),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]),((643,4506,5,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2641311461712910,0),(-4079545190056918,-2719696793371279),(4305441243766194,6438462760591203)]),((643,4538,0,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(218417090593878093,219301370312881648),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4293270716133189,0),(-4079545190056918,-2719696793371279),(4305441243766194,4843621399236968)]),((643,4573,0,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-13598483966856393,-10878787173485114),(-2152720621883098,-318323068573831),(-2719696793371279,0),(4305441243766194,6271963601503405)]),((643,4573,1,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-2719696793371279,0),(4305441243766194,6271407316877432)]),((643,4683,1,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1076360310941549,-538180155470775),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,5996487419496407)]),((643,4699,0,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(-4223719285215900,0),(-6799241983428197,-5439393586742557),(4305441243766194,4843621399236968)]),((643,4699,1,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-3038274585540034,-38323110813131),(-6799241983428197,-5439393586742557),(4305441243766194,6430497514146250)]),((643,4829,6,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-3767426100185767,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((643,4863,0,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-16318180760227671,-14958332363542032),(-1729932776928721,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-1177315882492447),(-8159090380113836,-5439393586742557),(4305441243766194,4843621399236968)]),((643,4863,1,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-1989603125683500,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((643,5006,0,0),[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(-538180155470775,0),(-19037877553598949,-16318180760227671),(-2152720621883098,-250545695621756),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0643.rows batchQueries = true := by native_decide
theorem linksP643L4506S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4506S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4506S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP643L4506S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4506S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4506S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP643L4506S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4506S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4506S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP643L4506S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4506S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4506S3O0.localLedger at h
  simp at h
theorem linksP643L4506S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4506S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4506S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP643L4506S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4506S5O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4506S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP643L4538S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4538S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4538S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP643L4573S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4573S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4573S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP643L4573S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4573S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4573S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP643L4683S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4683S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4683S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP643L4699S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4699S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4699S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP643L4699S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4699S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4699S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP643L4829S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4829S6O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4829S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP643L4863S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4863S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4863S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP643L4863S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4863S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4863S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP643L5006S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L5006S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L5006S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0643Block0014
