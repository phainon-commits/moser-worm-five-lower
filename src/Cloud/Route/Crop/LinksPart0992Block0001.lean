import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0992Block0001
import Cloud.Route.Crop.Target0992
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0992Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((992,331,0,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(210458573122846097,212227132560853208),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4480284672243584)]),((992,331,1,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(208690013684838987,212227132560853208),(16318180760227669,19037877553598947),(-11973321850794908,-8610882487532389),(5439393586742556,8159090380113834),(-11829734124307410,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-5981608967479454)]),((992,331,2,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(208690013684838987,212227132560853208),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4709406924581923)]),((992,661,0,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(217532810874874538,219301370312881648),(10878787173485113,16318180760227669),(-11658112390859456,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389)]),((992,1835,0,0),[(66026219018932111,75458536021636699),(353711887601422013,355480447039429123),(205152894808824767,212227132560853208),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-12424818882365877,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-5091125543814383)]),((992,1835,2,0),[(66026219018932111,75458536021636699),(353711887601422013,357249006477436233),(198078657056796327,212227132560853208),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4791724799434912),(-5439393586742557,0),(-8610882487532389,-4818345756976284)]),((992,1941,2,0),[(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(16815360144690,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0992.rows batchQueries = true := by native_decide
theorem linksP992L44S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L44S6O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L44S6O0.localLedger at h
  simp at h
theorem linksP992L44S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L44S13O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L44S13O0.localLedger at h
  simp at h
theorem linksP992L44S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L44S16O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L44S16O0.localLedger at h
  simp at h
theorem linksP992L331S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L331S0O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L331S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP992L331S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L331S1O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L331S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP992L331S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L331S2O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L331S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP992L661S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L661S0O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L661S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP992L1457S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1457S0O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1457S0O0.localLedger at h
  simp at h
theorem linksP992L1457S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1457S4O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1457S4O0.localLedger at h
  simp at h
theorem linksP992L1457S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1457S5O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1457S5O0.localLedger at h
  simp at h
theorem linksP992L1457S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1457S7O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1457S7O0.localLedger at h
  simp at h
theorem linksP992L1457S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1457S8O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1457S8O0.localLedger at h
  simp at h
theorem linksP992L1457S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1457S10O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1457S10O0.localLedger at h
  simp at h
theorem linksP992L1835S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1835S0O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1835S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP992L1835S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1835S2O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1835S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP992L1941S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1941S2O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1941S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0992Block0001
