import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0003
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,1440,3,0),[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13605127316738719,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1440,4,0),[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13591055909774992,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1440,5,0),[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13605127316738719,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1440,6,0),[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13576031901418084,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1440,7,0),[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-13576985223387206,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1440,8,0),[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13591055909774992,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1440,9,0),[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13605127316738719,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1446,1,0),[(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-13313595982204130,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1480,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-7844102497280050,-4305441243766195),(0,2719696793371278),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]),((625,1480,1,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8330519359497738,-4305441243766195),(0,2719696793371278),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]),((625,1480,2,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4675384931556916),(0,2719696793371278),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]),((625,1480,3,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-5476500365368327),(0,2719696793371278),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-4305441243766195,0)]),((625,1504,4,0),[(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8385894179364005,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-11513685193401415),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,1515,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-10615349653714032,-8610882487532389),(2719696793371278,5439393586742556),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]),((625,1515,1,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-11003773952647661,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-4305441243766195,0)]),((625,1515,5,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-12468839587139587,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L1440S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1440S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1440S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L1440S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1440S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1440S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L1440S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1440S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1440S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L1440S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1440S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1440S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L1440S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1440S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1440S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L1440S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1440S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1440S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L1440S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1440S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1440S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L1446S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1446S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1446S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L1480S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1480S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1480S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L1480S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1480S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1480S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L1480S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1480S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1480S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L1480S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1480S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1480S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L1504S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1504S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1504S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L1515S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1515S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1515S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L1515S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1515S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1515S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L1515S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1515S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1515S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0003
