import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0027
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0027
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,10048,1,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-14595776560724033,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((0,10048,4,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]),((0,10048,5,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]),((0,10048,6,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]),((0,10048,7,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]),((0,10064,0,0),[(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-19037877553598949,-16318180760227671),(-11920961920663189,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((0,10064,1,0),[(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-19037877553598949,-16318180760227671),(-12289443559870881,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((0,10064,2,0),[(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10225422953944712,-9687242798473938),(-19037877553598949,-16318180760227671),(-12653871959413940,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((0,10064,8,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12779461140062645,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((0,10065,1,0),[(60720540704910780,61310060517579817),(14148475504056880,17685594380071100),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9313529777939090),(-19037877553598949,-16318180760227671),(-12471553276131055,-10763603109415486),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]),((0,10093,0,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-10225422953944712),(-19037877553598949,-16318180760227671),(-14840763012965763,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((0,10093,1,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-10225422953944712),(-21757574346970227,-19037877553598949),(-14836376867216674,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((0,10093,2,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-16214332796852089,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((0,10093,5,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8803527744616848),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L10048S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10048S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10048S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L10048S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10048S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10048S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L10048S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10048S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10048S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L10048S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10048S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10048S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L10048S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10048S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10048S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L10064S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10064S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10064S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L10064S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10064S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10064S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L10064S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10064S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10064S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L10064S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10064S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10064S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L10065S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10065S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10065S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L10086S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10086S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10086S0O0.localLedger at h
  simp at h
theorem linksP0L10086S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10086S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10086S1O0.localLedger at h
  simp at h
theorem linksP0L10093S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10093S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10093S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L10093S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10093S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10093S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L10093S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10093S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10093S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L10093S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10093S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10093S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0027
