import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0001
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,56,10,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,-255642329248058)]),((113,56,11,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-12896907092009123,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,-1282484661566743)]),((113,56,13,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,-14153552620929)]),((113,59,0,0),[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-12071168137163070,-8610882487532389),(6799241983428195,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-6813682505417382,-4305441243766195)]),((113,59,17,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-12435162749990021,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((113,62,0,0),[(56593902016227524,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,9518938776799473),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-7167101945743327,-4305441243766195)]),((113,62,2,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-12036429891653326,-8610882487532389),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-8057539252548213,-4305441243766195)]),((113,62,4,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(19037877553598947,21757574346970226),(-11855581903864755,-8610882487532389),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-7834327884648805,-4305441243766195)]),((113,66,4,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14688477214301946,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]),((113,66,10,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14857481815934443,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]),((113,88,0,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-8072702332061615),(8159090380113834,10224112946885102),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,88,1,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-43135837518924)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L56S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L56S10O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L56S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L56S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L56S11O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L56S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L56S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L56S13O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L56S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L59S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L59S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L59S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L59S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L59S14O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L59S14O0.localLedger at h
  simp at h
theorem linksP113L59S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L59S17O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L59S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L59S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L59S19O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L59S19O0.localLedger at h
  simp at h
theorem linksP113L59S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L59S24O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L59S24O0.localLedger at h
  simp at h
theorem linksP113L59S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L59S26O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L59S26O0.localLedger at h
  simp at h
theorem linksP113L62S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L62S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L62S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L62S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L62S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L62S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L62S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L62S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L62S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L66S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L66S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L66S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L66S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L66S10O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L66S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L88S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L88S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L88S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L88S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L88S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L88S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0001
