import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0033
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0033
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,11236,0,0),[(70742377520284405,75458536021636699),(22991272694092430,24759832132099540),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11646180373862716,-8610882487532389),(-18017991256084720,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]),((0,11236,6,0),[(70742377520284405,75458536021636699),(21222713256085320,24759832132099540),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10466516134380572,-8610882487532389),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]),((0,11271,0,0),[(66026219018932111,70742377520284405),(19454153818078210,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-18017991256084720,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,-220161890519723)]),((0,11271,1,0),[(66026219018932111,70742377520284405),(17685594380071100,21222713256085320),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10359917732640563),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11271,2,0),[(66026219018932111,70742377520284405),(17685594380071100,21222713256085320),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-9967030186332224),(-2719696793371279,0),(-2152720621883098,0)]),((0,11271,3,0),[(66026219018932111,70742377520284405),(17685594380071100,21222713256085320),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-9967019377693118),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11271,4,0),[(66026219018932111,70742377520284405),(17685594380071100,21222713256085320),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-9967030186332224),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11271,5,0),[(66026219018932111,70742377520284405),(17685594380071100,21222713256085320),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-6394483849222033)]),((0,11276,1,0),[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-7590619013549367,-4305441243766195)]),((0,11276,2,0),[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10064563022166321),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11276,3,0),[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10148927332689987),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,11276,4,0),[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-11570828306625373),(-5439393586742557,-2719696793371279),(-2152720621883098,-597142002368249)]),((0,11276,5,0),[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10495943735209721),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11276,6,0),[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10064563022166321),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L11236S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11236S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11236S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L11236S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11236S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11236S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L11236S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11236S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11236S7O0.localLedger at h
  simp at h
theorem linksP0L11236S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11236S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11236S8O0.localLedger at h
  simp at h
theorem linksP0L11271S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11271S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11271S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L11271S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11271S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11271S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L11271S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11271S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11271S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L11271S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11271S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11271S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L11271S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11271S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11271S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L11271S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11271S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11271S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L11276S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11276S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11276S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L11276S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11276S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11276S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L11276S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11276S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11276S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L11276S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11276S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11276S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L11276S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11276S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11276S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L11276S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11276S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11276S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0033
