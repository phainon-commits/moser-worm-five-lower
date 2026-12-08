import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0523Block0001
import Cloud.Route.Crop.Target0523
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0523Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((523,329,0,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(1076360310941548,1614540466412322),(-16318180760227671,-13598483966856393),(-2789170762374977,0),(-2719696793371279,0),(0,3898600464948352)]),((523,329,1,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(-3210197519731067,0),(-2719696793371279,0),(0,3840393061060454)]),((523,329,2,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,538180155470774),(-16318180760227671,-13598483966856393),(-3630392732451959,0),(-2719696793371279,0),(0,3782184936596616)]),((523,329,3,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(1076360310941548,1614540466412322),(-16318180760227671,-13598483966856393),(-2789201026564473,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((523,329,4,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(-3210232107376205,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((523,329,5,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,538180155470774),(-16318180760227671,-13598483966856393),(-3630401379363243,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((523,329,6,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-3624373041046030,0),(-5439393586742557,0),(0,4305441243766194)]),((523,329,10,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-4139403973856180,0),(-5439393586742557,0),(0,4305441243766194)]),((523,333,3,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(2152720621883097,4292173999551931)]),((523,345,0,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-10878787173485114,-8159090380113836),(-2165073455229020,0),(-2719696793371279,0),(0,3501076733039613)]),((523,345,1,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-10878787173485114,-8159090380113836),(-2165121013241085,0),(-5439393586742557,-2719696793371279),(0,4120341857929387)]),((523,345,2,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(0,538180155470774),(-10878787173485114,-8159090380113836),(-2565756912636322,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((523,345,3,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-10878787173485114,-8159090380113836),(-3262984751395432,0),(-5439393586742557,0),(0,4305441243766194)]),((523,345,4,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,-8159090380113836),(-4112262760485854,0),(-5439393586742557,0),(0,4305441243766194)]),((523,354,7,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,0),(0,4228532732497633)]),((523,365,0,0),[(58951981266903670,60131020892241743),(318340698841279812,325414936593308252),(0,7074237752028440),(-9518938776799475,-8839014578456656),(0,538180155470774),(-13598483966856393,-10878787173485114),(-2152720621883098,-839280017917659),(-5439393586742557,-2719696793371279),(0,3661119531701612)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0523.rows batchQueries = true := by native_decide
theorem linksP523L329S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L329S0O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L329S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP523L329S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L329S1O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L329S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP523L329S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L329S2O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L329S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP523L329S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L329S3O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L329S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP523L329S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L329S4O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L329S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP523L329S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L329S5O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L329S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP523L329S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L329S6O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L329S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP523L329S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L329S10O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L329S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP523L333S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L333S3O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L333S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP523L345S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L345S0O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L345S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP523L345S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L345S1O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L345S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP523L345S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L345S2O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L345S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP523L345S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L345S3O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L345S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP523L345S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L345S4O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L345S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP523L354S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L354S7O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L354S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP523L365S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L365S0O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L365S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0523Block0001
