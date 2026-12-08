import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0046
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0046
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,3901,11,0),[(9432317002704587,14148475504056880),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(12084656598191029,12916323731298582),(-14958332363542032,-13698969362606192),(16145404664123228,16470015478352809),(-7821623410243978,-6799241983428197),(2734636134055191,4305441243766194)]),((527,3923,0,0),[(11790396253380733,12969435878718806),(314803579965265592,318340698841279812),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(8728815548814563,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,14814774000524103),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((527,3923,1,0),[(11790396253380733,12969435878718806),(311266461089251372,314803579965265592),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,14491583441473010),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((527,3923,9,0),[(11790396253380733,14148475504056880),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9114693332374892,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14900376260513341),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((527,3930,0,0),[(11790396253380733,12969435878718806),(311266461089251372,314803579965265592),(9727076909039105,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,14627256361831382),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((527,3930,1,0),[(11790396253380733,12969435878718806),(311266461089251372,314803579965265592),(9727076909039105,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,14638745224624790),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((527,3930,3,0),[(11790396253380733,14148475504056880),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14865567398561439),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((527,3991,0,0),[(9432317002704587,11790396253380733),(314803579965265592,318340698841279812),(10611356628042660,12379916066049770),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(12916323731298582,14199208312512237),(-8159090380113836,-6799241983428197),(2152720621883097,2421810699618484)]),((527,4198,1,0),[(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3767261088295419,4305441243766194),(-20757370266015484,-16318180760227671),(8610882487532388,10617567586458519),(-8159090380113836,-5439393586742557),(97201370901522,4305441243766194)]),((527,4198,2,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,11724978955822892),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4198,3,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12145643263480971),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4222,1,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(5327540745245302,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L3901S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3901S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3901S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L3923S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3923S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3923S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L3923S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3923S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3923S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L3923S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3923S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3923S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L3930S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3930S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3930S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L3930S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3930S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3930S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L3930S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3930S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3930S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L3991S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3991S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3991S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L4198S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4198S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4198S0O0.localLedger at h
  simp at h
theorem linksP527L4198S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4198S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4198S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L4198S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4198S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4198S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L4198S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4198S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4198S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L4198S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4198S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4198S4O0.localLedger at h
  simp at h
theorem linksP527L4198S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4198S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4198S5O0.localLedger at h
  simp at h
theorem linksP527L4222S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4222S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4222S0O0.localLedger at h
  simp at h
theorem linksP527L4222S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4222S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4222S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0046
