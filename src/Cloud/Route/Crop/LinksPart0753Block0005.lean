import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0753Block0005
import Cloud.Route.Crop.Target0753
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0753Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((753,547,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(-7428828097656008,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((753,547,1,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(-7812720694500592,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((753,547,5,0),[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-1712074743398300),(10878787173485113,16318180760227669),(-10425077253201241,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((753,547,7,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-418612827955819),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((753,547,8,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-372166664566792),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]),((753,1172,0,0),[(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(213995691998860318,215764251436867428),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17030497459178322,-12916323731298583),(0,1359848396685639),(-8610882487532389,-4305441243766195)]),((753,1172,1,0),[(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(212227132560853208,215764251436867428),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-5847728119484805)]),((753,1172,5,0),[(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(212227132560853208,215764251436867428),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-5546850915003497)]),((753,1172,6,0),[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(212227132560853208,215764251436867428),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-16138796982749951,-12916323731298583),(0,2719696793371278),(-8610882487532389,-5920494760248067)]),((753,1280,0,0),[(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(223722768907899423,224607048626902978),(13598483966856391,16318180760227669),(-11301783264886261,-10763603109415486),(8159090380113834,10878787173485113),(-15658955375988223,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3767261088295421)]),((753,1280,1,0),[(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(222838489188895868,224607048626902978),(11580109324737458,16318180760227669),(-11700875690617205,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-10556413026974469),(0,2719696793371278),(-4305441243766195,-3229080932824647)]),((753,1280,2,0),[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8768620163761114),(0,2719696793371278),(-4305441243766195,-3229080932824647)]),((753,1290,0,0),[(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(223722768907899423,224607048626902978),(10878787173485113,13598483966856391),(-11301361727961138,-10763603109415486),(5439393586742556,8159090380113834),(-14943689359713599,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3767261088295421)]),((753,1290,1,0),[(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(222838489188895868,224607048626902978),(11091522087787347,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-16298056515364758,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3229080932824647)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0753.rows batchQueries = true := by native_decide
theorem linksP753L547S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L547S0O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L547S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP753L547S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L547S1O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L547S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP753L547S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L547S5O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L547S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP753L547S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L547S6O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L547S6O0.localLedger at h
  simp at h
theorem linksP753L547S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L547S7O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L547S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP753L547S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L547S8O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L547S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP753L1172S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1172S0O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1172S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP753L1172S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1172S1O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1172S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP753L1172S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1172S5O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1172S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP753L1172S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1172S6O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1172S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP753L1280S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1280S0O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1280S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP753L1280S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1280S1O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1280S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP753L1280S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1280S2O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1280S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP753L1290S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1290S0O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1290S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP753L1290S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1290S1O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1290S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP753L1290S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1290S2O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1290S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0753Block0005
