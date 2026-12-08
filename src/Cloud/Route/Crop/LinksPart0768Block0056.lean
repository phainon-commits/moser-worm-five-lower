import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0056
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0056
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,26161,6,0),[(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-8610882487532389,-6066873997928594),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]),((768,26161,7,0),[(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-8610882487532389,-5316389832567932),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((768,26161,8,0),[(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-5510729884264164),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-5695576347945899)]),((768,26167,4,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-7993768281824647,-4305441243766195)]),((768,26167,5,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8311351318907709,-4305441243766195)]),((768,26167,6,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-7321474532330481,-4305441243766195)]),((768,26167,7,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-7786248175602938,-4305441243766195)]),((768,26167,11,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-237139380250999)]),((768,26167,20,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-5678609666853729)]),((768,26167,21,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6331589098841968)]),((768,26173,0,0),[(68384298269608258,70742377520284405),(346195509989891795,346637649849393573),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-9149062643003164),(-18017991256084720,-17678029156913310),(-10763603109415486,-9020204209312957),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((768,26173,1,0),[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9095964122532553),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((768,26173,3,0),[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9003894693478412),(-2719696793371279,0),(-6437653553810157,-4305441243766195)]),((768,26173,4,0),[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8661740016828417),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,26173,7,0),[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9003863708712976),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,26173,8,0),[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9003863708712976),(-5439393586742557,-2719696793371279),(-2152720621883098,-441608567941143)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L26161S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26161S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26161S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L26161S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26161S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26161S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L26161S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26161S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26161S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L26167S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26167S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26167S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L26167S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26167S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26167S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L26167S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26167S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26167S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L26167S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26167S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26167S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L26167S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26167S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26167S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L26167S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26167S20O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26167S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L26167S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26167S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26167S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L26173S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26173S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26173S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L26173S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26173S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26173S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L26173S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26173S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26173S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L26173S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26173S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26173S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L26173S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26173S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26173S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L26173S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26173S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26173S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0056
