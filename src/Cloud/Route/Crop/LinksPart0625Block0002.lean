import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0002
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,1424,0,0),[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-10322942819411882,-8610882487532389),(6799241983428195,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]),((625,1424,7,0),[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-11986073883211801,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,1424,10,0),[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-12773810383538190,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1424,16,0),[(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-11458925745388233,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,1424,19,0),[(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-12243590430480786,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1424,20,0),[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11763462755070728,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1424,22,0),[(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-11678935594384537,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-13035875926718789),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1424,23,0),[(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11015156890777833,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,1424,24,0),[(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-12333137843743600,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1428,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4967438683648280),(2719696793371278,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]),((625,1428,1,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-5802388760740201),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]),((625,1428,2,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6240045690224304),(0,2719696793371278),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]),((625,1433,1,0),[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(7479166181771014,7819128280942424),(-13185413809033971,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2226802313737550)]),((625,1440,1,0),[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13605127316738719,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,1440,2,0),[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13591055909774992,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L1424S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1424S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1424S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L1424S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1424S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1424S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L1424S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1424S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1424S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L1424S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1424S16O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1424S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L1424S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1424S19O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1424S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L1424S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1424S20O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1424S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L1424S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1424S21O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1424S21O0.localLedger at h
  simp at h
theorem linksP625L1424S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1424S22O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1424S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L1424S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1424S23O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1424S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L1424S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1424S24O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1424S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L1428S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1428S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1428S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L1428S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1428S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1428S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L1428S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1428S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1428S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L1433S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1433S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1433S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L1440S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1440S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1440S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L1440S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1440S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1440S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0002
