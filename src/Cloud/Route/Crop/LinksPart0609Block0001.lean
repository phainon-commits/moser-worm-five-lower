import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0609Block0001
import Cloud.Route.Crop.Target0609
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0609Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((609,835,1,0),[(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(802035609287276,5439393586742556),(-7534522176590841,-6996342021120067),(0,4664589262818154),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]),((609,835,2,0),[(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-8072702332061615,-7534522176590841),(0,5101705039771033),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]),((609,847,2,0),[(66026219018932111,70742377520284405),(332489174345336692,336026293221350912),(0,14148475504056880),(8159090380113834,10878787173485113),(-8087266612968561,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8001614633239437,-4305441243766195)]),((609,926,0,0),[(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-6189071787913905),(0,2719696793371278),(-8576159374117392,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]),((609,1096,0,0),[(58951981266903670,61310060517579817),(331604894626333137,332489174345336692),(0,7074237752028440),(10198862975142293,10878787173485113),(-5650891632443131,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-4766239469575578),(-2719696793371279,0),(-2152720621883098,0)]),((609,1096,1,0),[(58951981266903670,61310060517579817),(331604894626333137,332489174345336692),(0,7074237752028440),(10198862975142293,10878787173485113),(-5650891632443131,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-4766239469575578),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((609,1096,2,0),[(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(0,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-6458161865649292,-4370845039570659),(-2719696793371279,0),(-4305441243766195,0)]),((609,1134,0,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(0,3537118876014220),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,5200523383082766),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]),((609,1140,0,0),[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,5424824982379969),(-6458161865649292,-5554053792103528),(-2719696793371279,0),(-2152720621883098,0)]),((609,1183,1,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4608264723862467),(-2719696793371279,0),(-2152720621883098,0)]),((609,1198,0,0),[(61310060517579817,63668139768255964),(332931314204838469,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-1359848396685640,0),(-1076360310941549,0)]),((609,1198,1,0),[(61310060517579817,63668139768255964),(332489174345336692,332931314204838469),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4747601772877667),(-1359848396685640,0),(-1076360310941549,0)]),((609,1219,1,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-5342213833119245),(-2719696793371279,0),(-2152720621883098,0)]),((609,1242,0,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(6799241983428195,8159090380113834),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4608263282710586),(-339962099171410,0),(-2152720621883098,-1076360310941549)]),((609,1250,0,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(6799241983428195,8159090380113834),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4673812634855008),(-339962099171410,0),(-2152720621883098,-1076360310941549)]),((609,1367,0,0),[(61310060517579817,63668139768255964),(336026293221350912,336468433080852689),(1768559438007110,3537118876014220),(4079545190056917,5439393586742556),(-5185629798971067,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-169981049585705,0),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0609.rows batchQueries = true := by native_decide
theorem linksP609L835S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L835S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L835S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP609L835S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L835S2O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L835S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP609L847S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L847S2O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L847S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP609L926S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L926S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L926S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP609L1096S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1096S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1096S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP609L1096S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1096S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1096S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP609L1096S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1096S2O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1096S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP609L1134S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1134S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1134S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP609L1140S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1140S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1140S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP609L1183S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1183S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1183S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP609L1198S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1198S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1198S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP609L1198S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1198S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1198S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP609L1219S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1219S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1219S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP609L1242S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1242S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1242S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP609L1250S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1250S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1250S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP609L1367S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1367S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1367S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0609Block0001
