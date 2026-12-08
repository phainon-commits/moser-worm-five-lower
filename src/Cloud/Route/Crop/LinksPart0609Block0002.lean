import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0609Block0002
import Cloud.Route.Crop.Target0609
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0609Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((609,1437,2,0),[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-5925148239671037,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((609,1485,0,0),[(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(0,14148475504056880),(10878787173485113,16318180760227669),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-7575404773144199,0)]),((609,1485,1,0),[(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-7471992037636607,0)]),((609,1707,0,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8271524366107006,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((609,1707,1,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8170876480482649,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((609,1800,0,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(0,4541108487371000),(-7487951353564127,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((609,1800,1,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3767261088295421),(0,4332195507856537),(-7942059031767090,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((609,1803,0,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3767261088295421),(0,679924198342819),(-8505284245197627,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((609,1803,2,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-2208395201340561),(-2719696793371279,0),(-4305441243766195,0)]),((609,1803,3,0),[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-843712280526932),(-2719696793371279,0),(-4305441243766195,0)]),((609,1811,2,0),[(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(0,7074237752028440),(6459279884256785,6799241983428195),(-3767261088295421,-3498171010560034),(0,2719696793371278),(-6458161865649292,-4513810188445670),(-2719696793371279,0),(-2152720621883098,0)]),((609,1811,3,0),[(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(6119317785085375,6459279884256785),(-3767261088295421,-3498171010560034),(0,2719696793371278),(-6458161865649292,-4749977511753098),(-2719696793371279,0),(-2152720621883098,0)]),((609,1821,0,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8385464716103539,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((609,1821,2,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(0,4736994174459345),(-8465164738565129,-4305441243766195),(-4344541856018996,0),(-2576902060706168,0)]),((609,1821,3,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(0,4888105434340343),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]),((609,1821,4,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(0,4737838689461470),(-8610882487532389,-4726641659923915),(-5439393586742557,0),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0609.rows batchQueries = true := by native_decide
theorem linksP609L1437S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1437S2O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1437S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP609L1485S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1485S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1485S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP609L1485S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1485S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1485S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP609L1707S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1707S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1707S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP609L1707S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1707S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1707S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP609L1800S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1800S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1800S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP609L1800S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1800S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1800S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP609L1803S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1803S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1803S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP609L1803S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1803S2O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1803S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP609L1803S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1803S3O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1803S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP609L1811S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1811S2O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1811S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP609L1811S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1811S3O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1811S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP609L1821S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1821S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1821S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP609L1821S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1821S2O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1821S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP609L1821S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1821S3O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1821S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP609L1821S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1821S4O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1821S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0609Block0002
