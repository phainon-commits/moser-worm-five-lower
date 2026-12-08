import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0241Block0000
import Cloud.Route.Crop.Target0241
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0241Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((241,125,1,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17069392707288115,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,125,2,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(2098619059703480,5439393586742556),(-10981036899424933,-8610882487532389),(5439393586742556,9023393478425076),(-17221764975064777,-15069044353181680),(0,5082518984782494),(-8610882487532389,-4305441243766195)]),((241,125,3,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-16717188878573591,-12916323731298583),(0,5439393586742556),(-16963989020457255,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,125,4,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17069392707288115,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,125,5,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(8529682225962928,10878787173485113),(-14539803662827251,-12916323731298583),(5439393586742556,7576569944439792),(-16472004267948256,-15069044353181680),(0,3417102254099692),(-8610882487532389,-4305441243766195)]),((241,144,1,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(13358191706578262,16318180760227669),(-11040739498389118,-8610882487532389),(14222439680830064,16318180760227669),(-16612695999731370,-16145404664123229),(0,1368066024853710),(-12916323731298583,-8610882487532389)]),((241,144,2,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,20684585610853713),(-11823016194815254,-8748573020523822),(15510034666965977,16318180760227669),(-15305543141421683,-15069044353181680),(0,1248050499103839),(-15714295608209352,-12916323731298583)]),((241,144,3,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17167721058960391,-15069044353181680),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((241,144,4,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-16861530327494726,-15069044353181680),(0,5439393586742556),(-17221764975064777,-12916323731298583)]),((241,144,5,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-16861530327494726,-15069044353181680),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((241,147,0,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(15815176239862450,16318180760227669),(-13234483229133948,-12916323731298583),(10878787173485113,11285545086069813),(-16145404664123229,-15754278925989116),(0,1739601464896730),(-7146358005571688,-6119885328710417)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0241.rows batchQueries = true := by native_decide
theorem linksP241L125S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L125S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L125S0O0.localLedger at h
  simp at h
theorem linksP241L125S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L125S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L125S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP241L125S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L125S2O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L125S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP241L125S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L125S3O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L125S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP241L125S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L125S4O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L125S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP241L125S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L125S5O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L125S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP241L125S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L125S7O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L125S7O0.localLedger at h
  simp at h
theorem linksP241L138S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L138S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L138S0O0.localLedger at h
  simp at h
theorem linksP241L138S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L138S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L138S1O0.localLedger at h
  simp at h
theorem linksP241L144S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L144S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L144S0O0.localLedger at h
  simp at h
theorem linksP241L144S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L144S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L144S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP241L144S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L144S2O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L144S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP241L144S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L144S3O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L144S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP241L144S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L144S4O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L144S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP241L144S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L144S5O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L144S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP241L147S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L147S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L147S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0241Block0000
