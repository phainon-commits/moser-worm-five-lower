import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0045
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0045
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,3422,23,0),[(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,16272878150856025),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,26,0),[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,6596423094785506),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,27,0),[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,15418100706188628),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,29,0),[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,13346675461899121),(-10878787173485114,0),(954676651889699,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,30,0),[(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,16272878150856025),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,35,0),[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,15930331480894464),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,36,0),[(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14678069935995048),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,38,0),[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,15418100706188628),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,40,0),[(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,9736215301109934),(-10878787173485114,0),(2457599184561331,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,41,0),[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14433541770051400),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,42,0),[(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14433541770051400),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3901,1,0),[(9432317002704587,14148475504056880),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(11839963420357033,12738262210671459),(-17678029156913310,-16318180760227671),(13389489201972695,15069044353181679),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((527,3901,3,0),[(9432317002704587,14148475504056880),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(11248494512367390,12916323731298582),(-17678029156913310,-16318180760227671),(16145404664123228,16565765609310408),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((527,3901,5,0),[(9432317002704587,14148475504056880),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(11839963420357033,12740704242533405),(-16318180760227671,-14958332363542032),(12976069564819190,15069044353181679),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((527,3901,7,0),[(9432317002704587,14148475504056880),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(11839963420357033,12740704242533405),(-14958332363542032,-13598483966856393),(12968059642665934,15069044353181679),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((527,3901,9,0),[(9432317002704587,14148475504056880),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(11423299029744000,12916323731298582),(-16318180760227671,-14958332363542032),(16145404664123228,16601049330807020),(-8159090380113836,-6799241983428197),(2157717095453687,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L3422S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S23O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L3422S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S26O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L3422S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S27O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L3422S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S29O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L3422S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S30O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L3422S35O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S35O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S35O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L3422S36O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S36O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S36O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L3422S38O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S38O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S38O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L3422S40O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S40O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S40O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L3422S41O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S41O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S41O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L3422S42O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S42O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S42O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L3901S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3901S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3901S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L3901S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3901S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3901S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L3901S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3901S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3901S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L3901S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3901S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3901S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L3901S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3901S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3901S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0045
