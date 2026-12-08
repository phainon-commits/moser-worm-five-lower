import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0046
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0046
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,6187,3,0),[(66026219018932111,70742377520284405),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4939238944221537),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]),((113,6626,1,0),[(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8072702332061615,-7534522176590841),(13598483966856391,14278408165199210),(-13191729296863424,-12916323731298583),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]),((113,6626,2,0),[(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8072702332061615,-7534522176590841),(13598483966856391,14278408165199210),(-13191729296863424,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]),((113,6652,3,0),[(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(20397725950284586,21278926013965768),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-12981871642291125,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,-399524050719231)]),((113,6652,4,0),[(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13608029796626567,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,0)]),((113,6655,0,0),[(74279496396298625,75458536021636699),(84890853024341283,86659412462348393),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,5779355685913965),(-2152720621883098,-246164593904250)]),((113,6683,5,0),[(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(15638256561884849,16318180760227669),(-13545191971745792,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L6187S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6187S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6187S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L6626S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6626S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6626S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L6626S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6626S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6626S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L6652S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6652S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6652S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L6652S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6652S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6652S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L6655S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6655S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6655S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L6655S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6655S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6655S2O0.localLedger at h
  simp at h
theorem linksP113L6683S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6683S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6683S4O0.localLedger at h
  simp at h
theorem linksP113L6683S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6683S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6683S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L6700S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6700S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6700S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0046
