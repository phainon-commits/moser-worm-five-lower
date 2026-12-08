import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part1008Block0001
import Cloud.Route.Crop.Target1008
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart1008Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((1008,2515,3,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-8228598936762672,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4678750741774427),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((1008,2965,0,0),[(71921417145622478,73100456770960552),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(16318180760227669,17678029156913308),(-4305441243766195,-3767261088295421),(10878787173485113,13598483966856391),(-8440064916833898,-4305441243766195),(0,2719696793371278),(-7837647578006132,-4305441243766195)]),((1008,3042,0,0),[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(16318180760227669,19037877553598947),(-11319383332230024,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-9687507249844056),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292)]),((1008,3042,1,0),[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(16318180760227669,19037877553598947),(-11319383332230024,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-9701385542455761),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292)]),((1008,3042,2,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-11995733203692585,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]),((1008,3042,3,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,19037877553598947),(-11636147074468875,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]),((1008,3042,4,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-11995733203692585,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8789343927806422),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]),((1008,3043,0,0),[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(16318180760227669,19037877553598947),(-12052520352401995,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-10159437653356359),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]),((1008,3043,1,0),[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(16318180760227669,19037877553598947),(-12052520352401995,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-9603175365237707),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]),((1008,3043,2,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-12390796889340869,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8684638479061790),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]),((1008,3043,3,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,19037877553598947),(-12218309023612579,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]),((1008,3043,4,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-12390796889340869,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]),((1008,3043,6,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-12297921856385384,-10763603109415486),(16318180760227669,21484795280708068),(-12916323731298583,-9179490403237558),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]),((1008,3044,0,0),[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-10267099625184368,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292)]),((1008,3044,3,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(16318180760227669,19037877553598947),(-10323895420805063,-8610882487532389),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target1008.rows batchQueries = true := by native_decide
theorem linksP1008L2515S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L2515S3O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L2515S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP1008L2965S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L2965S0O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L2965S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP1008L3042S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3042S0O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3042S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP1008L3042S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3042S1O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3042S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP1008L3042S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3042S2O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3042S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP1008L3042S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3042S3O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3042S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP1008L3042S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3042S4O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3042S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP1008L3043S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3043S0O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3043S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP1008L3043S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3043S1O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3043S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP1008L3043S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3043S2O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3043S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP1008L3043S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3043S3O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3043S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP1008L3043S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3043S4O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3043S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP1008L3043S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3043S5O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3043S5O0.localLedger at h
  simp at h
theorem linksP1008L3043S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3043S6O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3043S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP1008L3044S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3044S0O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3044S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP1008L3044S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L3044S3O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L3044S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart1008Block0001
