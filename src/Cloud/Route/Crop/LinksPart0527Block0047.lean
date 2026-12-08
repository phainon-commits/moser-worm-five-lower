import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0047
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0047
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,4222,2,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(5126939609203114,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4222,3,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4897490215387842,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4222,6,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4439501515169997,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4239,0,0),[(14148475504056880,15327515129394953),(318340698841279812,325414936593308252),(9727076909039105,10611356628042660),(-21757574346970227,-19037877553598949),(5100369812553509,6458161865649291),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,2322620178833545)]),((527,4239,1,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(8610882487532388,11453720304794933),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,4239,4,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,12789505968671532),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,4239,5,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,12213442974287198),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,4239,6,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,11476552474041791),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,4239,8,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,11490912831957610),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,4239,10,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,12844085993275560),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,4239,15,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,12883321353229212),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,4239,16,0),[(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(8610882487532388,11892637521598760),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,4239,17,0),[(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,11935446938216693),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,4239,18,0),[(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,11672113901956966),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,4239,19,0),[(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(5142996923458526,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,10538926090053346),(-6799241983428197,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L4222S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4222S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4222S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L4222S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4222S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4222S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L4222S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4222S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4222S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L4239S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4239S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4239S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L4239S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4239S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4239S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L4239S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4239S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4239S3O0.localLedger at h
  simp at h
theorem linksP527L4239S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4239S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4239S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L4239S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4239S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4239S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L4239S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4239S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4239S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L4239S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4239S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4239S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L4239S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4239S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4239S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L4239S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4239S15O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4239S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L4239S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4239S16O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4239S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L4239S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4239S17O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4239S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L4239S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4239S18O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4239S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L4239S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4239S19O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4239S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0047
