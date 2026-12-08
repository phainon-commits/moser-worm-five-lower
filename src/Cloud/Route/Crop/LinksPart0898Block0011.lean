import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0011
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,2261,16,0),[(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-16629468845895579,-10878787173485114),(-14069428262194286,-9538020168132672),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2261,17,0),[(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-16348081779449649,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2261,18,0),[(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-16530876042853184,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2261,19,0),[(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-16031075923694831,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((898,2447,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-46103889817347),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2447,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-4305441243766195,-292685697191076),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2447,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-4305441243766195,-354017518356459),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2447,4,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-4089836996069370,-441400321494373),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]),((898,2447,5,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-4305441243766195,-730494668198600),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]),((898,2447,9,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,-473715990692563),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((898,2447,12,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-7457927836432284,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((898,2453,0,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(-1614540466412324,-1076360310941549),(-20082121434589823,-16318180760227671),(-8204203117725191,-5987011845880418),(-8159090380113836,-5439393586742557),(2152720621883097,4221615203469992)]),((898,2453,1,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(-8439789656824673,-5297617388169171),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2453,2,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(-2152720621883098,-1614540466412324),(-20094944083448872,-16318180760227671),(-8610882487532389,-6309077585888579),(-8159090380113836,-5439393586742557),(2152720621883097,3729786815940056)]),((898,2453,3,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(-8610882487532389,-5648569576475257),(-8159090380113836,-5439393586742557),(2152720621883097,4232833129709817)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L2261S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S16O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L2261S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S17O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L2261S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S18O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L2261S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2261S19O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2261S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L2447S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2447S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2447S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L2447S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2447S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2447S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L2447S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2447S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2447S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L2447S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2447S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2447S3O0.localLedger at h
  simp at h
theorem linksP898L2447S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2447S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2447S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP898L2447S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2447S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2447S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP898L2447S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2447S9O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2447S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP898L2447S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2447S12O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2447S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP898L2453S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2453S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2453S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP898L2453S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2453S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2453S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP898L2453S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2453S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2453S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP898L2453S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2453S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2453S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0011
