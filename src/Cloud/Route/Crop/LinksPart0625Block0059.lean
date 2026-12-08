import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0059
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0059
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,9610,0,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-4036351166030808),(0,1359848396685639),(-7981583342672834,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]),((625,9616,0,0),[(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-4036351166030808),(0,1359848396685639),(-6458161865649292,-4673326966671192),(0,2719696793371278),(-2152720621883098,0)]),((625,9629,0,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4726641659923915),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,9629,3,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4726678409296874),(0,2719696793371278),(-2152720621883098,0)]),((625,9629,4,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4805561298642075),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,9629,7,0),[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-7845645250368402,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]),((625,9629,9,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-7627601853113393,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]),((625,9629,11,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-1618631896601796),(0,5439393586742556),(-4305441243766195,0)]),((625,9629,12,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1458148105464284),(0,5439393586742556),(-4305441243766195,0)]),((625,9629,13,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-587546092570218),(0,5439393586742556),(-4305441243766195,0)]),((625,9629,14,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,5439393586742556),(-4305441243766195,0)]),((625,9629,15,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-587553298329622),(0,5439393586742556),(-4305441243766195,0)]),((625,9629,16,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373022146171638),(0,5439393586742556),(-4305441243766195,0)]),((625,9645,0,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-8610882487532389,-5239294692130813),(2719696793371278,5439393586742556),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L9610S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9610S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9610S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L9616S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9616S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9616S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L9629S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9629S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9629S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L9629S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9629S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9629S1O0.localLedger at h
  simp at h
theorem linksP625L9629S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9629S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9629S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L9629S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9629S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9629S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L9629S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9629S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9629S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L9629S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9629S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9629S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L9629S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9629S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9629S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L9629S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9629S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9629S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L9629S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9629S13O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9629S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L9629S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9629S14O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9629S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L9629S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9629S15O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9629S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L9629S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9629S16O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9629S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L9645S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L9645S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9645S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9645S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0059
