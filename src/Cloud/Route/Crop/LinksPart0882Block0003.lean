import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0882Block0003
import Cloud.Route.Crop.Target0882
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0882Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((882,3088,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4382240227491817),(6799241983428195,8159090380113834),(0,2152720621883097)]),((882,3469,0,0),[(71921417145622478,73100456770960552),(350174768725407793,353711887601422013),(9727076909039105,10611356628042660),(17678029156913308,19037877553598947),(-4964985122571289,-4305441243766195),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(6799241983428195,7139204082599604),(0,538180155470774)]),((882,3469,1,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(8842797190035550,10611356628042660),(17678029156913308,19037877553598947),(-5922931748078430,-4305441243766195),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(0,538180155470774)]),((882,3724,0,0),[(71921417145622478,73100456770960552),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6442727129006368,-5623703221348709),(13598483966856391,14958332363542030),(-8610882487532389,-7747584232370006),(6799241983428195,7479166181771014),(0,538180155470774)]),((882,3724,2,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-6458161865649292,-5063294739269114),(6799241983428195,8159090380113834),(0,1076360310941548)]),((882,3724,3,0),[(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-6458161865649292,-4605038705377389),(6799241983428195,8159090380113834),(0,1076360310941548)]),((882,3891,0,0),[(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(14148475504056880,15917034942063990),(14958332363542030,16318180760227669),(-8056039734016284,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6586448882618775),(6799241983428195,8159090380113834),(0,538180155470774)]),((882,3891,1,0),[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(14148475504056880,15917034942063990),(14958332363542030,16318180760227669),(-7572042565806389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-7549648506731281),(6799241983428195,8159090380113834),(0,538180155470774)]),((882,3891,2,0),[(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8298503449890746,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(0,1076360310941548)]),((882,3913,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-8024048323991265,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-6270898590263524),(5439393586742556,8159090380113834),(0,1591177232697406)]),((882,3913,2,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-5799903494321833),(5439393586742556,8159090380113834),(0,1833633742812464)]),((882,3913,3,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(18713481110711630,19037877553598947),(-7622645011219524,-7534522176590841),(13598483966856391,14453026864055196),(-8279489612551958,-7219428729381788),(5439393586742556,8159090380113834),(0,190852464144797)]),((882,3913,4,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-8024048323991265,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-5870018415624498),(5439393586742556,8159090380113834),(0,1591177232697406)]),((882,3913,5,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-8024048323991265,-7534522176590841),(13598483966856391,16318180760227669),(-8610882487532389,-5828531976433101),(5439393586742556,8159090380113834),(0,1412639411373692)]),((882,3974,2,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4025150893901522,-2152720621883098),(10878787173485113,13598483966856391),(-4305441243766195,-3026152336495032),(5439393586742556,8159090380113834),(0,2152720621883097)]),((882,3974,3,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,13598483966856391),(-4305441243766195,-1656642277456803),(5439393586742556,8159090380113834),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0882.rows batchQueries = true := by native_decide
theorem linksP882L3088S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3088S1O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3088S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP882L3469S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3469S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3469S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP882L3469S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3469S1O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3469S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP882L3724S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3724S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3724S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP882L3724S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3724S2O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3724S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP882L3724S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3724S3O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3724S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP882L3891S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3891S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3891S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP882L3891S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3891S1O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3891S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP882L3891S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3891S2O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3891S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP882L3913S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3913S1O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3913S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP882L3913S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3913S2O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3913S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP882L3913S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3913S3O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3913S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP882L3913S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3913S4O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3913S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP882L3913S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3913S5O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3913S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP882L3974S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3974S2O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3974S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP882L3974S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3974S3O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3974S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0882Block0003
