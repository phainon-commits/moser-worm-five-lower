import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0078
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0078
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,26959,4,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-6612765036537367),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-461155631475811)]),((768,26959,5,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6617944536396813),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,26959,6,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8608871360082790,-7484670571307580),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-2719696793371279,-655649165847344),(-2152720621883098,-1436995598734451)]),((768,26959,7,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6617944536396813),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2171436140782568)]),((768,26960,7,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-448603198594404)]),((768,26960,10,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8548502948949695,-6458161865649292),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-269202127294116)]),((768,26963,2,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-994136110960809)]),((768,26963,10,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2244916151726804)]),((768,26963,11,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-743976644043096)]),((768,26963,13,0),[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2168101315330492)]),((768,26973,2,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-6431294471136310,-4305441243766195)]),((768,26973,6,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-142041370519444)]),((768,26973,12,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2407269837429600)]),((768,26973,13,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-513548708100789)]),((768,26973,15,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-413837571198925)]),((768,26973,16,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-448478538956719)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L26959S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26959S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26959S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L26959S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26959S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26959S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L26959S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26959S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26959S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L26959S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26959S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26959S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L26960S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26960S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26960S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L26960S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26960S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26960S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L26963S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26963S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26963S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L26963S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26963S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26963S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L26963S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26963S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26963S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L26963S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26963S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26963S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L26973S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26973S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26973S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L26973S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26973S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26973S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L26973S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26973S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26973S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L26973S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26973S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26973S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L26973S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26973S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26973S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L26973S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26973S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26973S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0078
