import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part1008Block0000
import Cloud.Route.Crop.Target1008
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart1008Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((1008,839,1,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-12847484229410389,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]),((1008,1652,0,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(223722768907899423,224607048626902978),(13598483966856391,16318180760227669),(-11301783264886261,-10763603109415486),(5439393586742556,8159090380113834),(-12181894718465512,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3767261088295421)]),((1008,1652,2,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11115845128654851,-10763603109415486),(5439393586742556,10878787173485113),(-12682680585510304,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]),((1008,1658,0,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(223722768907899423,224607048626902978),(13598483966856391,16318180760227669),(-11301783264886261,-10763603109415486),(5439393586742556,8159090380113834),(-11580797474760521,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3767261088295421)]),((1008,1658,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(223722768907899423,224607048626902978),(10878787173485113,13598483966856391),(-11301783264886261,-10763603109415486),(5439393586742556,8159090380113834),(-12396313618740413,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3767261088295421)]),((1008,1658,3,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12065243561781272,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]),((1008,1691,0,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(223722768907899423,224607048626902978),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-10884084847798782,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2690900777353873)]),((1008,1691,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(223722768907899423,224607048626902978),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12058619307161365,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2690900777353873)]),((1008,1691,3,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(5891358272098830,10878787173485113),(-11368243425019322,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]),((1008,2091,0,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(225933468205408311,226375608064910089),(12750851392925825,13598483966856391),(-9956332876209325,-9687242798473938),(9518938776799473,10878787173485113),(-10658823441348995,-9532713846907719),(2719696793371278,3399620991714097),(-3229080932824647,-2690900777353873)]),((1008,2308,3,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4509841256166061),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((1008,2308,4,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4614368722653419),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((1008,2308,5,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4637117305091193),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((1008,2308,6,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4741644051002612),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((1008,2308,7,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-7524002488437243,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6052890501229594),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((1008,2308,8,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-7026683312241616,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6515500975529032),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target1008.rows batchQueries = true := by native_decide
theorem linksP1008L839S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L839S1O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L839S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP1008L1652S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L1652S0O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L1652S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP1008L1652S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L1652S2O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L1652S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP1008L1658S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L1658S0O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L1658S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP1008L1658S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L1658S1O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L1658S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP1008L1658S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L1658S3O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L1658S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP1008L1691S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L1691S0O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L1691S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP1008L1691S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L1691S1O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L1691S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP1008L1691S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L1691S3O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L1691S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP1008L2091S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L2091S0O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L2091S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP1008L2308S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L2308S3O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L2308S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP1008L2308S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L2308S4O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L2308S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP1008L2308S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L2308S5O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L2308S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP1008L2308S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L2308S6O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L2308S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP1008L2308S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L2308S7O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L2308S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP1008L2308S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1008L2308S8O0.localLedger k = some b → Target1008.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1008L2308S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart1008Block0000
