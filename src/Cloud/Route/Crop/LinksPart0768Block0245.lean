import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0245
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0245
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,34186,2,0),[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10417414648651248,-8610882487532389),(-12918559768513574,-12238635570170754),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,34193,1,0),[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2396803471895591)]),((768,34193,3,0),[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2290530770480634)]),((768,34200,3,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-9847645885106126,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,34200,4,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-9847645885106126,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((768,34206,0,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-10147219567711288),(-12130840471937759,-11839963420357035),(-11558711371827934,-10878787173485114),(-12842521622908997,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,34206,1,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-12567276745778860,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,34206,2,0),[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-12672756093083460,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,34206,3,0),[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-12672756093083460,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,34206,4,0),[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-10765667559484672),(-11886346893639249,-11839963420357035),(-11332382522194466,-10878787173485114),(-12331705338774126,-11738093437937794),(-625748146625367,0),(-4305441243766195,-4081615224589642)]),((768,34210,7,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-3336511599775792)]),((768,34210,8,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-10878787173485114,-9569276590698504),(-11281667666934632,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-3611908518429349)]),((768,34212,4,0),[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-3390102994189620)]),((768,34238,5,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9920692109334255,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-2152720621883098,-823882030647695)]),((768,34238,6,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9920692109334255,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-2152720621883098,-796598143241174)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L34186S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34186S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34186S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L34193S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34193S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34193S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L34193S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34193S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34193S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L34200S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34200S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34200S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L34200S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34200S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34200S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L34206S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34206S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34206S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L34206S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34206S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34206S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L34206S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34206S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34206S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L34206S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34206S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34206S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L34206S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34206S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34206S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L34210S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34210S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34210S0O0.localLedger at h
  simp at h
theorem linksP768L34210S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34210S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34210S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L34210S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34210S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34210S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L34212S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34212S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34212S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L34238S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34238S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34238S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L34238S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34238S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34238S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0245
