import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0080
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0080
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,26978,17,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-5310012735495576)]),((768,26978,18,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-5191092485175081)]),((768,26980,5,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-174388024483070)]),((768,26980,8,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,-43929912205222)]),((768,26982,0,0),[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-285015886881679)]),((768,26982,4,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-7534522176590841,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-25475241796169)]),((768,26982,5,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-7534522176590841,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-154423026902981)]),((768,26989,6,0),[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-17678029156913310,-16318180760227671),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-203310501578013)]),((768,26989,7,0),[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-17678029156913310,-16318180760227671),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-269804528780273)]),((768,26989,14,0),[(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-17678029156913310,-16318180760227671),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-5808249204863305)]),((768,26998,11,0),[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-20397725950284588,-19717801751941769),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2415410904404005)]),((768,26998,13,0),[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19717801751941769),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-485178912752116)]),((768,26998,16,0),[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19717801751941769),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-518180570245547)]),((768,27004,12,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16998104958570491),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1400662718668647)]),((768,27004,13,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16998104958570491),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1236171084150745)]),((768,27004,16,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16998104958570491),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1280067129286770)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L26978S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26978S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26978S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L26978S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26978S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26978S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L26980S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26980S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26980S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L26980S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26980S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26980S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L26982S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26982S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26982S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L26982S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26982S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26982S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L26982S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26982S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26982S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L26989S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26989S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26989S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L26989S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26989S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26989S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L26989S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26989S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26989S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L26998S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26998S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26998S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L26998S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26998S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26998S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L26998S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26998S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26998S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27004S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27004S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27004S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27004S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27004S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27004S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27004S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27004S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27004S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0080
