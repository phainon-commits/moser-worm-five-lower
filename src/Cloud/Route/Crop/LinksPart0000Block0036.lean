import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0036
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0036
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,11616,2,0),[(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15835581509342111,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11616,4,0),[(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12215980842749213,-10763603109415486),(-19037877553598949,-16318180760227671),(-14472344784440824,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,11616,5,0),[(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15835581509342111,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11616,7,0),[(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12066029710132226,-10763603109415486),(-19037877553598949,-16318180760227671),(-14322188287680828,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((0,11617,0,0),[(66026219018932111,67205258644270184),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-20737688049455998,-20397725950284588),(-12719085523170146,-11839963420357035),(-20397725950284588,-19037877553598949),(-15069044353181680,-14276258056665111),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11617,1,0),[(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15927722995990291,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11617,2,0),[(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15611568140421061,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11617,5,0),[(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15927722995990291,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11617,6,0),[(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15621486868240381,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11619,0,0),[(66026219018932111,67205258644270184),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-20737688049455998,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-13257778728710469),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11619,1,0),[(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-16115565614432123,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,11619,4,0),[(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-16115565614432123,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,11621,2,0),[(66026219018932111,75458536021636699),(37139748198149311,38908307636156421),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15995034156308940,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L11616S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11616S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11616S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L11616S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11616S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11616S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L11616S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11616S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11616S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L11616S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11616S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11616S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L11617S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11617S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11617S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L11617S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11617S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11617S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L11617S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11617S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11617S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L11617S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11617S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11617S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L11617S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11617S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11617S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L11619S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11619S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11619S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L11619S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11619S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11619S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L11619S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11619S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11619S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L11621S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11621S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11621S0O0.localLedger at h
  simp at h
theorem linksP0L11621S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11621S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11621S1O0.localLedger at h
  simp at h
theorem linksP0L11621S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11621S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11621S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L11621S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11621S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11621S5O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0036
