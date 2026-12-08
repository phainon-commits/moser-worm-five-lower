import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0525Block0007
import Cloud.Route.Crop.Target0525
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0525Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((525,1884,7,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-10878787173485114),(8868341388726143,12791084029980962),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]),((525,1884,8,0),[(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,17685594380071100),(-21757574346970227,-18091887084382550),(6458161865649291,7534522176590839),(-19807056701444781,-16318180760227671),(8610882487532388,11120724148347159),(-10878787173485114,-8159090380113836),(-2129848820959519,-1076360310941549)]),((525,1908,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(14148475504056880,17685594380071100),(-21757574346970227,-16731892230637029),(8072702332061613,8610882487532388),(-21344752787847236,-16318180760227671),(9603116278010596,12544422959253791),(-8159090380113836,-5439393586742557),(-1865210821671765,0)]),((525,1908,1,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(9105867718257126,12404458288594520),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1908,2,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8661946101547365,11900496843380477),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1908,3,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,11396512339736341),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((525,1908,7,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12900275063954456),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1908,14,0),[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12252829655188329),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1908,16,0),[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12136213086149227),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,2102,0,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-14958332363542032,-13598483966856393),(1076360310941548,1614540466412322),(-19037877553598949,-16318180760227671),(0,1918996771589496),(-2719696793371279,0),(-1699092847256428,0)]),((525,2102,1,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-14958332363542032,-13598483966856393),(1614540466412322,2152720621883097),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-2468375397749704,0)]),((525,2102,2,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-14958332363542032,-13598483966856393),(1076360310941548,1614540466412322),(-19037877553598949,-16318180760227671),(0,2046300202400363),(-5439393586742557,-2719696793371279),(-2603592193537816,0)]),((525,2103,0,0),[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(-14278408165199213,-13938446066027803),(1076360310941548,1614540466412322),(-20985557210783211,-16318180760227671),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-4127559146548225,0)]),((525,2103,1,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-14958332363542032,-13598483966856393),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(0,2006007757542174),(-5439393586742557,0),(-3072165433743893,0)]),((525,2103,2,0),[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-14958332363542032,-13598483966856393),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-3689221993376404,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0525.rows batchQueries = true := by native_decide
theorem linksP525L1884S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1884S7O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1884S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP525L1884S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1884S8O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1884S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP525L1908S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1908S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1908S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP525L1908S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1908S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1908S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP525L1908S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1908S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1908S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP525L1908S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1908S3O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1908S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP525L1908S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1908S7O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1908S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP525L1908S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1908S11O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1908S11O0.localLedger at h
  simp at h
theorem linksP525L1908S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1908S14O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1908S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP525L1908S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1908S16O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1908S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP525L2102S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L2102S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L2102S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP525L2102S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L2102S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L2102S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP525L2102S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L2102S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L2102S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP525L2103S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L2103S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L2103S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP525L2103S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L2103S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L2103S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP525L2103S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L2103S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L2103S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0525Block0007
