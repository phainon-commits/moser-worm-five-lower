import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0033
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0033
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,17932,1,0),[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-8378805873838494,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,0)]),((880,17949,0,0),[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-11436867474701343,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,7479166181771014),(-2152720621883098,0)]),((880,17949,1,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-11937401140167001,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]),((880,17949,4,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-11920737100969790,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]),((880,17949,6,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10729409619316668,-8610882487532389),(10878787173485113,16318180760227669),(-8610882487532389,-5300601293138282),(6799241983428195,8159090380113834),(-2152720621883098,0)]),((880,17949,7,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10024016214001180,-8610882487532389),(10878787173485113,16318180760227669),(-8610882487532389,-6291438607444035),(6799241983428195,8159090380113834),(-2152720621883098,0)]),((880,17978,1,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-5055642943358227),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]),((880,17978,2,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-5047546552092125),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]),((880,17978,5,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-8610882487532389,-5100638587379270),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]),((880,17978,6,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-8610882487532389,-4383069610399194),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]),((880,17978,7,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4588071303709278),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]),((880,17978,8,0),[(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-7112542817841569,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-6049843185577730),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]),((880,17978,9,0),[(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-8098565243713708,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-5978443477373368),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L17932S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17932S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17932S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L17949S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17949S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17949S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L17949S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17949S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17949S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L17949S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17949S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17949S2O0.localLedger at h
  simp at h
theorem linksP880L17949S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17949S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17949S3O0.localLedger at h
  simp at h
theorem linksP880L17949S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17949S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17949S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L17949S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17949S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17949S5O0.localLedger at h
  simp at h
theorem linksP880L17949S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17949S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17949S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L17949S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17949S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17949S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L17978S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17978S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17978S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L17978S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17978S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17978S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L17978S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17978S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17978S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L17978S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17978S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17978S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L17978S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17978S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17978S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L17978S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17978S8O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17978S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L17978S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17978S9O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17978S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0033
