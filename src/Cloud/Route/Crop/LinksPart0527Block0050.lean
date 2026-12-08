import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0050
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0050
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,4306,23,0),[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12768442813358305),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4317,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-10878787173485114,-5439393586742557),(9793625027431831,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4317,1,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8072702332061613),(-10878787173485114,-5439393586742557),(9441723840612266,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4317,2,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-10878787173485114,-5439393586742557),(9089823374368641,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4317,3,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-10878787173485114,-5714975693412790),(10033808841030933,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4346,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9149062643003162,9687242798473936),(-19451781057496419,-16318180760227671),(11183999362823743,12916323731298582),(-7842855180327253,-5439393586742557),(1468792453255567,4305441243766194)]),((527,4346,1,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9149062643003162),(-19535865784555218,-16318180760227671),(10769650903283088,12916323731298582),(-7852363900436498,-5439393586742557),(1325987992815261,4305441243766194)]),((527,4346,2,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-21504050510986883,-16318180760227671),(11223833521383850,12916323731298582),(-8159090380113836,-5439393586742557),(1022002223727156,4305441243766194)]),((527,4346,3,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-21757574346970227,-16318180760227671),(10806477377868052,12916323731298582),(-8159090380113836,-5439393586742557),(859994414475743,4305441243766194)]),((527,4346,4,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9149062643003162,9687242798473936),(-21757574346970227,-16318180760227671),(10413984707175041,12916323731298582),(-8159090380113836,-5439393586742557),(738846143347595,4305441243766194)]),((527,4346,5,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(10020808930490551,12916323731298582),(-8159090380113836,-5439393586742557),(615894270640679,4305441243766194)]),((527,4346,9,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16800109154912736),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4346,10,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16800101949153332),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4346,17,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,16927612185259088),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4346,18,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,16927610744107207),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4346,19,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15885014460004011),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L4306S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4306S23O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4306S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L4317S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4317S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4317S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L4317S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4317S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4317S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L4317S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4317S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4317S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L4317S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4317S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4317S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L4346S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4346S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4346S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L4346S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4346S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4346S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L4346S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4346S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4346S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L4346S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4346S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4346S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L4346S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4346S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4346S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L4346S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4346S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4346S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L4346S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4346S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4346S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L4346S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4346S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4346S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L4346S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4346S17O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4346S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L4346S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4346S18O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4346S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L4346S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4346S19O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4346S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0050
